#!/usr/bin/env python3
"""Check a TSTP proof printed by εpic, step by step, with another prover.

    tools/check-proof.py [options] PROBLEM [PROOF]

PROOF is εpic's output for PROBLEM (a file, or `-` for stdin); without it,
εpic is run on PROBLEM. The derivation must be a list of annotated
formulas from the problem's formulas to `$false`:

- structure: names are unique, parents come first, every formula is used
  on the way to the last one, which is `$false`;
- a leaf `file(F, N)` must be the formula N of F (checked both ways by the
  prover, as far as roles allow; when F has several formulas named N, it
  must follow from them, or for a conjecture imply one of them);
- a step of status `thm` must follow from its parents, and one of status
  `cth` must contradict them (checked by the prover);
- `introduced(tautology)` must be valid (checked by the prover);
- `introduced(theory,[theory(equality)],[])`, an equality axiom εpic added
  or an equality lemma, must be valid in logic with equality (checked by
  the prover, which has it);
- a Skolemization and a definition must introduce a symbol that occurs
  nowhere before them, nor in the problem, in the form the TPTP derivation
  rules give.

The prover is Vampire by default, without its function definition
elimination (`-fde none`), which would inline the term definitions: their
trees can be exponentially larger than the proof.

With --minimal, each parent of a `thm` step is also dropped in turn, to
see whether the step still follows without it (it should not). With
--fallback, a step the prover fails on is tried with a second prover: the
translation of a large formula is one step, which an instantiation-based
prover such as iProver may find easier than a saturation prover. With
--structure, only the structure and the new symbols are checked.
"""

import argparse
import concurrent.futures
import os
import re
import subprocess
import sys
import tempfile

OK = {"Theorem", "ContradictoryAxioms", "Unsatisfiable"}
FALLBACK_OK = {s + "(fallback)" for s in OK}


def split_top(s):
    """Split at the commas outside brackets and quotes."""
    parts, depth, cur, q, i = [], 0, [], None, 0
    while i < len(s):
        c = s[i]
        if q:
            cur.append(c)
            if c == "\\" and i + 1 < len(s):
                cur.append(s[i + 1])
                i += 1
            elif c == q:
                q = None
        elif c in "'\"":
            q = c
            cur.append(c)
        elif c in "([":
            depth += 1
            cur.append(c)
        elif c in ")]":
            depth -= 1
            cur.append(c)
        elif c == "," and depth == 0:
            parts.append("".join(cur).strip())
            cur = []
        else:
            cur.append(c)
        i += 1
    parts.append("".join(cur).strip())
    return parts


def statements(text):
    """The annotated formulas and includes of a TPTP text, as strings."""
    out, cur, depth, q, i = [], [], 0, None, 0
    n = len(text)
    while i < n:
        c = text[i]
        if q:
            cur.append(c)
            if c == "\\" and i + 1 < n:
                cur.append(text[i + 1])
                i += 1
            elif c == q:
                q = None
        elif c == "%" :
            while i < n and text[i] != "\n":
                i += 1
            continue
        elif c == "/" and text.startswith("/*", i):
            j = text.find("*/", i + 2)
            i = n if j < 0 else j + 2
            continue
        elif c in "'\"":
            q = c
            cur.append(c)
        else:
            if c in "([":
                depth += 1
            elif c in ")]":
                depth -= 1
            cur.append(c)
            if c == "." and depth == 0:
                s = "".join(cur).strip()
                if s != ".":
                    out.append(s)
                cur = []
        i += 1
    return out


def parse_record(s):
    """(lang, name, role, formula, source) of `lang(name,role,formula,source).`"""
    m = re.match(r"\s*(fof|cnf|tff|thf)\((.*)\)\s*\.\s*$", s, re.S)
    if not m:
        return None
    parts = split_top(m.group(2))
    if len(parts) < 3:
        return None
    return m.group(1), parts[0], parts[1], parts[2], parts[3] if len(parts) > 3 else ""


def unquote(s):
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        return re.sub(r"\\(.)", r"\1", s[1:-1])
    return s


def load_problem(path):
    """name -> [(lang, role, formula, file)] of the formulas of the problem,
    following includes (a name may have several), and the text of every
    file read."""
    forms, texts, seen = {}, [], set()

    def resolve(frm, inc):
        if os.path.isabs(inc):
            return inc
        d = os.path.dirname(os.path.abspath(frm))
        while True:
            c = os.path.join(d, inc)
            if os.path.isfile(c):
                return c
            up = os.path.dirname(d)
            if up == d:
                tptp = os.environ.get("TPTP")
                return os.path.join(tptp, inc) if tptp else c
            d = up

    def load(p, select=None):
        key = (os.path.realpath(p), tuple(sorted(select)) if select else None)
        if key in seen:
            return
        seen.add(key)
        text = open(p).read()
        texts.append(text)
        for s in statements(text):
            m = re.match(r"include\((.*)\)\s*\.$", s, re.S)
            if m:
                a = split_top(m.group(1))
                sel = None
                if len(a) > 1 and a[1].startswith("["):
                    sel = set(x.strip() for x in a[1][1:-1].split(","))
                load(resolve(p, unquote(a[0])), sel)
                continue
            r = parse_record(s)
            if r and (select is None or r[1] in select):
                forms.setdefault(r[1], []).append((r[0], r[2], r[3], p))

    load(path)
    return forms, texts


def free_vars(formula):
    """Variables of a clause, in order (for its universal closure)."""
    body = re.sub(r"'(?:[^'\\]|\\.)*'|\"(?:[^\"\\]|\\.)*\"", "", formula)
    out = []
    for v in re.findall(r"\b[A-Z][A-Za-z0-9_]*\b", body):
        if v not in out:
            out.append(v)
    return out


def closed(lang, formula):
    if lang == "cnf":
        vs = free_vars(formula)
        return f"! [{','.join(vs)}] : ({formula})" if vs else f"({formula})"
    return formula


class Prover:
    def __init__(self, cmd, timeout, tmp, fallback=None):
        self.cmd, self.timeout, self.tmp, self.n = cmd, timeout, tmp, 0
        self.fallback = fallback

    def run(self, cmd, path, t):
        cmd = [c.replace("%t", str(t)).replace("%f", path) for c in cmd]
        try:
            out = subprocess.run(cmd, capture_output=True, text=True, timeout=t + 5).stdout
        except subprocess.TimeoutExpired:
            return "Timeout"
        m = re.search(r"SZS status (\w+)", out)
        return m.group(1) if m else "Unknown"

    def prove(self, axioms, goal, timeout=None):
        """Does `goal` follow from `axioms` [(lang, formula)]? The SZS
        status the prover reports (the fallback prover's, if the first one
        fails and there is one)."""
        self.n += 1
        path = os.path.join(self.tmp, f"step{self.n}.p")
        with open(path, "w") as f:
            for i, (lang, form) in enumerate(axioms):
                f.write(f"{lang}(a{i},axiom,{form}).\n")
            f.write(f"fof(goal,conjecture,{goal}).\n")
        t = timeout or self.timeout
        st = self.run(self.cmd, path, t)
        if st not in OK and self.fallback and not timeout:
            st2 = self.run(self.fallback, path, t)
            if st2 in OK:
                return st2 + "(fallback)"
        return st


def check(proof_text, problem, prover, jobs, minimal, verbose, structure=False):
    lines, inside = [], False
    for l in proof_text.splitlines():
        if l.startswith("% SZS output start"):
            inside = True
            continue
        if l.startswith("% SZS output end"):
            break
        if inside and not l.startswith("%") and l.strip():
            lines.append(l)
    if not inside:
        return ["no proof between SZS output lines"], {}
    recs = []
    for s in statements("\n".join(lines)):
        r = parse_record(s)
        if not r:
            return [f"cannot parse: {s[:100]}"], {}
        recs.append(r)
    errors = []
    forms, texts = load_problem(problem)
    problem_text = "\n".join(texts)
    index = {}
    for i, (lang, name, role, form, src) in enumerate(recs):
        if name in index:
            errors.append(f"{name}: name used twice")
        index[name] = i
    if not recs or recs[-1][3].strip() != "$false":
        errors.append("the last formula is not $false")

    # sources
    info = []
    for i, (lang, name, role, form, src) in enumerate(recs):
        m = re.match(r"(inference|introduced)\((.*)\)$", src, re.S)
        if m:
            a = split_top(m.group(2))
            parents = [p for p in split_top(a[2][1:-1])] if len(a) > 2 and a[2] != "[]" else []
            uinfo = a[1][1:-1] if len(a) > 1 and a[1].startswith("[") else (a[1] if len(a) > 1 else "")
            info.append((m.group(1), a[0], uinfo, parents))
        elif src.startswith("file("):
            info.append(("file", None, None, []))
        else:
            info.append((None, None, None, []))
            errors.append(f"{name}: unknown source {src[:60]}")
        for p in info[-1][3]:
            if p not in index:
                errors.append(f"{name}: unknown parent {p}")
            elif index[p] >= i:
                errors.append(f"{name}: parent {p} comes later")
    # relevance
    used = set()
    todo = [len(recs) - 1] if recs else []
    while todo:
        i = todo.pop()
        if i in used:
            continue
        used.add(i)
        todo.extend(index[p] for p in info[i][3] if p in index)
    for i, r in enumerate(recs):
        if i not in used:
            errors.append(f"{r[1]}: not used on the way to $false")

    def words(text):
        """The lower-case words of a text: functors, among others."""
        return set(re.findall(r"(?<![A-Za-z0-9_$])[a-z][A-Za-z0-9_]*", text))

    def occurs(sym, text):
        return re.search(r"(?<![A-Za-z0-9_$])" + re.escape(sym) + r"(?![A-Za-z0-9_])", text) is not None

    problem_words = words(problem_text)
    seen = set()  # the words of the formulas so far

    # jobs for the prover: (description, axioms, goal, expected)
    tasks = []
    for i, (lang, name, role, form, src) in enumerate(recs):
        kind, rule, uinfo, parents = info[i]
        before = seen.copy() if kind != "file" and rule in ("definition", "skolemize") else None
        seen |= words(form)
        if kind == "file":
            a = split_top(src[5:-1])
            fname = unquote(a[0]) if a else ""
            oname = a[1] if len(a) > 1 else name
            if oname not in forms:
                errors.append(f"{name}: no formula {oname} in the problem")
                continue
            # the formulas of that name with the role, file and language of
            # the leaf; their first one in the messages when there is none
            cands = [
                c
                for c in forms[oname]
                if c[1] == role and os.path.basename(c[3]) == os.path.basename(fname) and c[0] == lang
            ]
            olang, orole, oform, ofile = (cands or forms[oname])[0]
            if orole != role:
                errors.append(f"{name}: role {role}, but {orole} in the problem")
            if os.path.basename(fname) != os.path.basename(ofile):
                errors.append(f"{name}: cites {fname}, but the formula is in {ofile}")
            if olang != lang:
                errors.append(f"{name}: {lang}, but {olang} in the problem")
            if role == "conjecture":
                goal = " | ".join(f"({c[2]})" for c in cands) if len(cands) > 1 else oform
                tasks.append((f"{name}: leaf implies the problem's conjecture", [(lang, form)], goal))
            else:
                axioms = [(c[0], c[2]) for c in cands] or [(olang, oform)]
                tasks.append((f"{name}: leaf follows from the problem's formula", axioms, closed(lang, form)))
            continue
        if kind == "introduced" and rule == "tautology":
            tasks.append((f"{name}: tautology", [], form))
            continue
        if kind == "introduced" and rule == "theory" and uinfo == "theory(equality)":
            # an equality axiom εpic added: valid in logic with equality
            tasks.append((f"{name}: equality axiom", [], form))
            continue
        if kind == "introduced" and rule == "definition":
            m = re.search(r"new_symbols\(definition,\[([^\]]*)\]\)", uinfo)
            if not m:
                errors.append(f"{name}: definition without new_symbols")
                continue
            sym = m.group(1).strip()
            dm = re.match(r"(?:!\s*\[([^\]]*)\]\s*:\s*)?" + re.escape(sym) + r"(?:\(([^)]*)\))?\s*=\s*(.*)$", form, re.S)
            if role != "definition" or not dm:
                errors.append(f"{name}: not a definition of {sym}")
            elif (dm.group(1) or "").replace(" ", "") != (dm.group(2) or "").replace(" ", ""):
                errors.append(f"{name}: the variables of {sym} are not its quantified ones")
            elif occurs(sym, dm.group(3)):
                errors.append(f"{name}: {sym} is defined by itself")
            if sym in before or sym in problem_words:
                errors.append(f"{name}: {sym} is not new")
            continue
        if kind != "inference":
            errors.append(f"{name}: unexpected source")
            continue
        status = re.search(r"status\((\w+)\)", uinfo)
        status = status.group(1) if status else None
        pforms = [(recs[index[p]][0], recs[index[p]][3]) for p in parents if p in index]
        if status == "esa" and rule == "skolemize":
            m = re.search(r"new_symbols\(skolem,\[([^\]]*)\]\)", uinfo)
            sk = re.search(r"skolemize\((\w+),(.*)\)\s*$", uinfo)
            if not m or not sk or len(parents) != 1:
                errors.append(f"{name}: malformed Skolemization")
                continue
            sym, var, term = m.group(1).strip(), sk.group(1), sk.group(2)
            if sym in before or sym in problem_words:
                errors.append(f"{name}: {sym} is not new")
            p = pforms[0][1]
            q = re.sub(r"\?\s*\[" + var + r"\]\s*:\s*", "", p, count=1)
            q = re.sub(r"(?<![A-Za-z0-9_])" + var + r"(?![A-Za-z0-9_])", term, q)
            if q.replace(" ", "") != form.replace(" ", ""):
                errors.append(f"{name}: not the Skolemization of {parents[0]} by {term}")
            # the Skolem term's arguments are the universal variables in scope
            un = re.match(r"!\s*\[([^\]]*)\]\s*:\s*\?\s*\[" + var + r"\]", p)
            want = sym + (f"({un.group(1).replace(' ', '')})" if un else "")
            if term.replace(" ", "") != want:
                errors.append(f"{name}: Skolem term {term}, expected {want}")
            continue
        if status == "cth":
            tasks.append((f"{name}: negation of {','.join(parents)}", pforms, f"~ ({form})"))
            continue
        if status == "thm":
            tasks.append((f"{name}: {rule} from {len(parents)} parents", pforms, closed(lang, form)))
            if minimal and len(parents) > 1:
                for j in range(len(pforms)):
                    rest = pforms[:j] + pforms[j + 1:]
                    tasks.append((f"{name}: {rule} without {parents[j]}", rest, closed(lang, form), "minimal"))
            continue
        errors.append(f"{name}: unchecked status {status} of {rule}")

    counts = {}
    if structure:
        tasks = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
        def without(axioms, goal):
            st = prover.prove(axioms, goal, 2)
            if st in OK and prover.prove(axioms, "$false", 2) in OK:
                # the other parents are inconsistent by themselves, as a
                # negated valid conjecture is: anything follows
                return "ContradictoryAxioms"
            return st

        futs = {}
        for t in tasks:
            if len(t) > 3:
                futs[ex.submit(without, t[1], t[2])] = t
            else:
                futs[ex.submit(prover.prove, t[1], t[2])] = t
        for f in concurrent.futures.as_completed(futs):
            t = futs[f]
            st = f.result()
            minimal_task = len(t) > 3
            key = "parent needed" if minimal_task else t[0].split(": ")[1].split(" ")[0]
            if st in FALLBACK_OK:
                counts["by the fallback prover"] = counts.get("by the fallback prover", [0, 0])
                counts["by the fallback prover"][0] += 1
                st = st[: -len("(fallback)")]
            good = (st not in OK) if minimal_task else (st in OK)
            if minimal_task and st == "ContradictoryAxioms":
                key, good = "parent needed (vacuous)", True
            c = counts.setdefault(key, [0, 0])
            c[0 if good else 1] += 1
            if not good:
                errors.append(f"{t[0]}: {'still ' + st if minimal_task else st}")
            elif verbose:
                print(f"ok  {t[0]}: {st}")
    return errors, counts


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("problem")
    ap.add_argument("proof", nargs="?")
    ap.add_argument("--epic", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "target", "release", "epic"))
    ap.add_argument("--epic-args", default="", help="extra arguments for epic")
    ap.add_argument("--prover", default="vampire --proof off -fde none -t %t %f", help="command; %%t is the time limit, %%f the file")
    ap.add_argument("--fallback", default=None, help="command tried when the prover fails on a step, as for --prover")
    ap.add_argument("-t", "--timeout", type=int, default=20, help="seconds per step")
    ap.add_argument("-j", "--jobs", type=int, default=os.cpu_count() or 4)
    ap.add_argument("--minimal", action="store_true", help="also check that every parent of a thm step is needed")
    ap.add_argument("--structure", action="store_true", help="check only the structure and the new symbols, without a prover")
    ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args()
    if a.proof == "-":
        text = sys.stdin.read()
    elif a.proof:
        text = open(a.proof).read()
    else:
        text = subprocess.run([a.epic] + a.epic_args.split() + [a.problem], capture_output=True, text=True).stdout
    with tempfile.TemporaryDirectory() as tmp:
        prover = Prover(a.prover.split(), a.timeout, tmp, a.fallback.split() if a.fallback else None)
        errors, counts = check(text, a.problem, prover, a.jobs, a.minimal, a.verbose, a.structure)
    summary = ", ".join(f"{k} {v[0]}/{v[0] + v[1]}" for k, v in sorted(counts.items())) or "structure only"
    name = os.path.basename(a.problem)
    if errors:
        print(f"{name}: {len(errors)} problem(s); checked {summary}")
        for e in errors[:50]:
            print("  " + e)
        sys.exit(1)
    print(f"{name}: proof checked; {summary}")


if __name__ == "__main__":
    main()
