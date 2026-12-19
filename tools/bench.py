#!/usr/bin/env python3
"""Benchmark εpic on the TPTP library: the problems that are theorems or
unsatisfiable, in first-order logic (FOF and CNF) or in higher-order logic
(THF without type variables), or those that are satisfiable, where a model
is the answer. Ctrl-C any time: the same command resumes.

  tools/bench.py                         first-order, 10 s each
  tools/bench.py --equality no           only the problems without equality
  tools/bench.py --logic thf             the higher-order problems
  tools/bench.py --max-rating 0.3        only the easier ones
  tools/bench.py -t 30 --limit 100       30 s each, 100 problems evenly spread
  tools/bench.py --strategies eres,unit  these strategies, not epic's choice
  tools/bench.py --status sat --strategies models
                                         the satisfiable problems (SAT, CSA)
  tools/bench.py --list                  count the problems, run nothing

The TPTP library is at --tptp, or $TPTP. Each problem runs in its own systemd
scope capped at --mem. Results go to bench-results/<settings>/: results.csv,
and one output file per problem.
"""
import argparse, csv, os, re, shutil, subprocess, sys, threading, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
PROOF = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}
MODEL = {"CounterSatisfiable", "Satisfiable"}
# the statuses of the SPC (its second part) in each selection
KINDS = {"thm": "(THM|UNS|CAX)", "sat": "(SAT|CSA)", "any": "(THM|UNS|CAX|SAT|CSA)"}
FIELDS = ["problem", "spc", "rating", "status", "wall", "strategy", "checked"]


def header(path):
    """The SPC and current rating of a problem (None if it has none)."""
    rating = None
    with open(path, errors="replace") as f:
        for line in f:
            if line.startswith("% Rating"):
                m = re.match(r"% Rating\s*: ([\d.]+)", line)
                rating = float(m.group(1)) if m else None
            elif line.startswith("% SPC"):
                return line.split(":", 1)[1].strip(), rating
            elif line.startswith(("fof(", "cnf(", "thf(", "include(")):
                break
    return None, None


def good(spc):
    """The statuses that answer a problem of this SPC: a model for a
    satisfiable one, a proof for the others."""
    return MODEL if spc.split("_")[1] in ("SAT", "CSA") else PROOF


def bad(spc):
    """The statuses that contradict the SPC."""
    return PROOF if good(spc) is MODEL else MODEL


def spc_class(row):
    """The class of a result row: the form, status and fragment of its SPC."""
    return "_".join(row["spc"].split("_")[:3])


def problems(a):
    """The problems selected, as (path, SPC, rating), by rating then name."""
    if a.logic == "thf":
        form = r"\d\^\d"  # the file names of THF problems
        eq = {"any": "(EQU|NEQ)", "yes": "EQU", "no": "NEQ"}[a.equality]
        spc_re = rf"TH0_{KINDS[a.status]}_{eq}"
    else:
        form = r"\d[-+_]\d"  # CNF (-), FOF (+), a few FOF named with _; the SPC decides
        # SEQ, PEQ: some equality, only equality
        eq = {"any": "(NEQ|SEQ|PEQ)", "yes": "(SEQ|PEQ)", "no": "NEQ"}[a.equality]
        spc_re = rf"(FOF|CNF)_{KINDS[a.status]}_(RFO|EPR)_{eq}"
    out = []
    for p in sorted((a.tptp / "Problems").glob("*/*.p")):
        if not re.search(form, p.name):
            continue
        spc, r = header(p)
        if spc and r is not None and re.match(spc_re, spc) and a.min_rating <= r <= a.max_rating:
            out.append((p, spc, r))
    out.sort(key=lambda x: (x[2], x[0].name))
    if a.limit and a.limit < len(out):
        out = [out[i * len(out) // a.limit] for i in range(a.limit)]
    return out


def run(a, epic, out, p, spc):
    """Run one problem; its exit code, status, time, winning strategy and the
    check of its proof or model."""
    cmd = ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={a.mem}", "-p", "MemorySwapMax=0"]
    cmd += [str(epic), "-t", str(a.time), "-v", "--tptp-root", str(a.tptp)]
    if not a.proofs:
        cmd.append("--no-proof")
    if a.strategies:
        cmd += ["--strategies", a.strategies]
    cmd.append(str(p))
    log = out / "out" / (p.stem + ".out")
    t = time.time()
    with open(log, "w") as f:
        try:
            rc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, timeout=a.time + 10).returncode
        except subprocess.TimeoutExpired:
            rc = None
    wall = time.time() - t
    s = log.read_text(errors="replace")
    m = re.search(r"SZS status (\w+)", s)
    # -9 / 137: killed, by the memory cap
    status = m.group(1) if m else "MemoryOut" if rc in (-9, 137) else "Timeout" if rc is None else f"Error({rc})"
    w = re.search(r"% strategy: ([\w:]+)", s)
    c = re.search(r"^% stats: .*checked (\w+)", s, re.M)
    checked = c.group(1) if c else ""
    if status in MODEL:
        checked = "yes" if "checked by evaluation" in s else "no"
    ok = status in good(spc)
    return rc, status, wall, w.group(1) if ok and w else "", checked if ok else ""


def summary(rows, out):
    """Print the counts by rating and class, and what needs a look."""
    rows = list(rows)
    if not rows:
        return
    n = len(rows)
    good_rows = [r for r in rows if r["status"] in good(r["spc"])]
    print(f"\n{len(good_rows)} of {n} solved ({100 * len(good_rows) / n:.1f}%)\n")

    def table(title, key):
        tot, ok = Counter(map(key, rows)), Counter(map(key, good_rows))
        print(f"{title:<20}{'solved':>8}{'of':>7}{'%':>8}")
        for k in sorted(tot):
            print(f"{k:<20}{ok[k]:>8}{tot[k]:>7}{100 * ok[k] / tot[k]:>8.1f}")
        print()

    def bucket(r):
        x = round(float(r["rating"]) * 100)
        if x in (0, 100):
            return f"{x / 100:.2f}"
        lo = (x - 1) // 10 * 10
        return f"{(lo + 1) / 100:.2f}-{min(lo + 10, 99) / 100:.2f}"

    table("rating", bucket)
    table("class", spc_class)
    print("status:  ", ", ".join(f"{k} {v}" for k, v in Counter(r["status"] for r in rows).most_common()))
    print("first:   ", ", ".join(f"{k} {v}" for k, v in Counter(r["strategy"] for r in good_rows).most_common()))
    print("within:  ", ", ".join(f"{t} s {sum(float(r['wall']) <= t for r in good_rows)}" for t in (0.1, 1, 2, 5, 10)))
    wrong = [r["problem"] for r in rows if r["status"] in bad(r["spc"])]
    if wrong:
        print("WRONG? (the answer contradicts the SPC):", " ".join(wrong))
    unchecked = [r["problem"] for r in good_rows if r["checked"] != "yes"]
    if unchecked:
        print("solved but not checked:", " ".join(unchecked))
    print(f"\n{out}/results.csv")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-t", "--time", type=int, default=10, help="seconds per problem (10)")
    ap.add_argument("-j", "--jobs", type=int, default=1,
                    help="problems at a time (1: epic already runs its strategies on several threads)")
    ap.add_argument("--mem", default="4G", help="memory cap per problem (4G)")
    ap.add_argument("--strategies", help="as for epic (default: those epic chooses for each problem)")
    ap.add_argument("--logic", choices=["fof", "thf"], default="fof",
                    help="first-order (FOF and CNF) or higher-order problems (fof)")
    ap.add_argument("--equality", choices=["any", "yes", "no"], default="any",
                    help="only the problems with equality, or without (any)")
    ap.add_argument("--status", choices=["thm", "sat", "any"], default="thm",
                    help="the theorems and unsatisfiable problems (THM, UNS, CAX), the satisfiable ones, "
                         "whose answer is a model (SAT, CSA), or both (thm)")
    ap.add_argument("--min-rating", type=float, default=0.0, help="lowest TPTP rating (0)")
    ap.add_argument("--max-rating", type=float, default=1.0, help="highest TPTP rating (1)")
    ap.add_argument("--limit", type=int, help="only this many, evenly spread over the ratings")
    ap.add_argument("--out", type=Path, help="results folder")
    ap.add_argument("--tptp", type=Path, default=os.environ.get("TPTP"), help="the TPTP library (default $TPTP)")
    ap.add_argument("--proofs", action="store_true", help="print the proofs to the output files")
    ap.add_argument("--list", action="store_true", help="count the problems and stop")
    a = ap.parse_args()

    if not a.tptp or not (a.tptp / "Problems").is_dir():
        ap.error("no TPTP library: give --tptp DIR, or set TPTP")
    ps = problems(a)
    if a.list:
        for k, v in sorted(Counter(spc_class({"spc": s}) for _, s, _ in ps).items()):
            print(f"{k:<14}{v:>6}")
        print(f"{'total':<14}{len(ps):>6}   (at most {len(ps) * a.time / a.jobs / 3600:.1f} h)")
        return

    def git(*x):
        return subprocess.run(["git", "-C", str(REPO), *x], capture_output=True, text=True).stdout.strip()

    # the folder is named after everything that decides the results, so that
    # the same command finds its results again
    commit = git("rev-parse", "--short", "HEAD") + ("-dirty" if git("status", "--porcelain", "src") else "")
    selection = a.logic + {"any": "", "yes": "-eq", "no": "-noeq"}[a.equality]
    if a.status != "thm":
        selection += f"-{a.status}"
    if (a.min_rating, a.max_rating) != (0.0, 1.0):
        selection += f"-r{a.min_rating:g}-{a.max_rating:g}"
    if a.limit:
        selection += f"-n{a.limit}"
    strategies = a.strategies.replace(",", "_").replace(":", "-") if a.strategies else "default"
    name = f"{commit}-{selection}-{strategies}-{a.time}s-{a.mem}-j{a.jobs}{'-proofs' if a.proofs else ''}"
    out = (a.out or REPO / "bench-results" / name).resolve()
    (out / "out").mkdir(parents=True, exist_ok=True)
    epic = out / "epic"  # a copy: rebuilding meanwhile changes nothing
    if not epic.exists():
        subprocess.run(["cargo", "build", "--release", "--quiet"], cwd=REPO, check=True)
        shutil.copy2(REPO / "target/release/epic", epic)

    path, done = out / "results.csv", {}
    if path.exists():
        with open(path) as f:
            done = {r["problem"]: r for r in csv.DictReader(f)}
    todo = [x for x in ps if x[0].stem not in done]
    print(f"{len(ps)} problems, {len(ps) - len(todo)} done already, at most "
          f"{len(todo) * a.time / a.jobs / 3600:.1f} h\n{out}", flush=True)
    lock, stop = threading.Lock(), threading.Event()
    f = open(path, "a", newline="")
    w = csv.DictWriter(f, FIELDS)
    if f.tell() == 0:
        w.writeheader()

    def one(x):
        p, spc, rating = x
        if stop.is_set():
            return
        rc, status, wall, strat, checked = run(a, epic, out, p, spc)
        with lock:
            if stop.is_set() or rc in (-2, 130):  # interrupted: not a result
                return
            row = dict(zip(FIELDS, (p.stem, spc, f"{rating:.2f}", status, f"{wall:.2f}", strat, checked)))
            done[p.stem] = row
            w.writerow(row)
            f.flush()
            k = sum(q.stem in done for q, _, _ in ps)
            g = sum(done[q.stem]["status"] in good(s) for q, s, _ in ps if q.stem in done)
            print(f"[{k}/{len(ps)}] {g} solved  {p.stem:<16} {rating:.2f}  {status:<14} {wall:5.1f} s  {strat}",
                  flush=True)

    with ThreadPoolExecutor(a.jobs) as ex:
        fs = [ex.submit(one, x) for x in todo]
        try:
            for r in fs:
                r.result()
        except KeyboardInterrupt:
            stop.set()
            print("\nstopped; the same command resumes")
    summary([done[p.stem] for p, _, _ in ps if p.stem in done], out)


if __name__ == "__main__":
    main()
