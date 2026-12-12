#!/usr/bin/env python3
"""Build a schedule for `epic --schedule FILE` from benchmark results.

  tools/schedule.py RESULTS.csv ...                 the strategy column says
                                                    which strategy proved it
  tools/schedule.py eres=A.csv unit:r16=B.csv ...   every proof of A.csv is
                                                    eres's, of B.csv unit:r16's
  tools/schedule.py --budget 10 --letters 4 ...     10 s per problem, classes
                                                    by their first 4 letters

The results are those of tools/bench.py (columns problem, spc, rating,
status, wall, strategy, checked), best from runs with one strategy each
(--strategies X). A problem counts as proved by a strategy in `wall`
seconds when its status is Theorem, Unsatisfiable or ContradictoryAxioms
and its proof was checked. The strategy column of bench.py keeps only the
letters, digits and colons of a name: give STRATEGY=FILE for the others
(unit:q=4w/1age). Results of a run of several strategies side by side
name only the first to prove each problem: a poorer guide.

The class of a problem is the one epic prints with -v (`% features:
class ...`), read from the output file next to the results (out/NAME.out);
for results of an older epic, which has no such line, a pattern is made
from the SPC of the problem instead (letters 1, 4 and 5, and 2 and 3 for
unit equality: CNF_UNS_RFO_PEQ_UEQ gives FUUPF*).

For each class, the schedule is built greedily: it takes in turn the
strategy and time, STRATEGY@SECONDS, that prove the most problems not yet
proved per second, until the budget is used or nothing more is proved. A
strategy taken again gets a longer slice in its place (from 0.2 s to 1 s
costs 0.8 s): each strategy runs once. The times add up to at most the
budget; with several threads epic runs several slices at once. The table goes to stdout, most specific patterns first (the first
match wins in epic); a summary goes to stderr.
"""
import argparse, csv, math, re, sys
from collections import defaultdict
from pathlib import Path

GOOD = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}


def spc_pattern(spc):
    """A pattern of epic classes from a TPTP SPC (None if it has none)."""
    parts = spc.split("_") if spc else []
    if len(parts) < 3:
        return None
    first = "H" if parts[0].startswith("TH") else "F"
    eq = {"NEQ": "N", "SEQ": "S", "PEQ": "P"}.get(parts[3] if len(parts) > 3 else "", "?")
    epr = {"EPR": "E", "RFO": "F"}.get(parts[2], "?")
    unit = "UU" if parts[-1] == "UEQ" else "??"
    return f"{first}{unit}{eq}{epr}*"


def class_of(results, problem):
    """The class epic printed for the problem, next to the results."""
    out = results.parent / "out" / f"{problem}.out"
    try:
        with open(out, errors="replace") as f:
            for line, _ in zip(f, range(20)):
                m = re.match(r"% features: class (\w+)", line)
                if m:
                    return m.group(1)
    except OSError:
        pass
    return None


def read(args):
    """The problems, by name: (pattern of its class); and the proofs, by
    strategy: {problem: seconds}."""
    pattern, proofs = {}, defaultdict(dict)
    for arg in args.results:
        strategy, _, path = arg.rpartition("=")
        if not strategy or not Path(path).is_file():
            strategy, path = None, arg
        path = Path(path)
        with open(path, newline="") as f:
            for row in csv.DictReader(f):
                p = row["problem"]
                if p not in pattern:
                    c = class_of(path, p) or spc_pattern(row.get("spc"))
                    if c and args.letters < len(c.rstrip("*")):
                        c = c[: args.letters] + "*"
                    pattern[p] = c
                checked = row.get("checked", "yes") or "yes"
                if row["status"] not in GOOD or not checked.startswith("yes"):
                    continue
                s = strategy or row.get("strategy")
                if s:
                    wall = float(row["wall"])
                    proofs[s][p] = min(wall, proofs[s].get(p, math.inf))
    return pattern, proofs


def seconds(wall, grain):
    """The time of a slice that proves a problem in `wall` seconds."""
    return max(grain, math.ceil(wall / grain - 1e-9) * grain)


def greedy(problems, proofs, budget, grain):
    """The slices (strategy, seconds) for these problems; the problems they
    prove. A strategy has one slice, which may grow: from t to t' it costs
    t' - t."""
    left, used, slices, proved = set(problems), 0.0, {}, set()
    while True:
        best = None
        for s in sorted(proofs):
            have = slices.get(s, 0.0)
            # those it proves within `have` are no longer left
            times = sorted(seconds(w, grain) for p, w in proofs[s].items() if p in left)
            for i, t in enumerate(times):
                if used + t - have > budget + 1e-9:
                    break
                if i + 1 < len(times) and times[i + 1] == t:
                    continue
                # it proves those up to i
                score = ((i + 1) / (t - have), i + 1, -t)
                if best is None or score > best[0]:
                    best = (score, s, t)
        if best is None:
            return list(slices.items()), proved
        _, s, t = best
        got = {p for p, w in proofs[s].items() if p in left and seconds(w, grain) <= t}
        used += t - slices.get(s, 0.0)
        slices[s] = t
        left -= got
        proved |= got


def text(t):
    """Seconds as epic reads them: digits and a point."""
    return f"{t:.3f}".rstrip("0").rstrip(".")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("results", nargs="+", help="results.csv files, each as FILE or STRATEGY=FILE")
    ap.add_argument("--budget", type=float, default=5.0, help="seconds per problem (5)")
    ap.add_argument("--grain", type=float, default=0.1, help="times are multiples of it (0.1 s)")
    ap.add_argument("--letters", type=int, default=7, help="classes by their first letters (all 7)")
    a = ap.parse_args()

    pattern, proofs = read(a)
    by_class = defaultdict(list)
    for p, c in pattern.items():
        if c:
            by_class[c].append(p)
    by_class_set = {c: set(ps) for c, ps in by_class.items()}
    print(f"# epic --schedule table from {' '.join(a.results)}")
    print(f"# budget {text(a.budget)} s per problem; built by tools/schedule.py")
    total = covered = anyone = 0
    # the first match wins: patterns with fewer wildcards first
    for c in sorted(by_class, key=lambda c: (c.count("?") + c.count("*"), c)):
        problems = by_class[c]
        mine = {s: {p: w for p, w in ws.items() if p in by_class_set[c]} for s, ws in proofs.items()}
        mine = {s: ws for s, ws in mine.items() if ws}
        some = set().union(*mine.values()) if mine else set()
        slices, proved = greedy(problems, mine, a.budget, a.grain)
        total, covered, anyone = total + len(problems), covered + len(proved), anyone + len(some)
        if not slices:
            continue
        print(f"# {c}: {len(problems)} problems, {len(some)} proved by some strategy, {len(proved)} by these")
        print(f"{c}: " + ",".join(f"{s}@{text(t)}" for s, t in slices))
    best = max(proofs, key=lambda s: sum(w <= a.budget for w in proofs[s].values()), default=None)
    alone = sum(w <= a.budget for w in proofs[best].values()) if best else 0
    print(f"{total} problems in {len(by_class)} classes; the schedule proves {covered}, "
          f"some strategy {anyone}, the best alone ({best}) {alone} in {text(a.budget)} s", file=sys.stderr)


if __name__ == "__main__":
    main()
