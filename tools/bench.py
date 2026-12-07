#!/usr/bin/env python3
"""Benchmark epic on the equality-free FOF and CNF theorems of TPTP whose
rating is above 0 (by default). Ctrl-C any time: the same command resumes.

  tools/bench.py                         all of them, 10 s each, epsilon preset
  tools/bench.py --max-rating 0.3        only the easier ones
  tools/bench.py -t 30 --limit 100       30 s each, 100 problems evenly spread
  tools/bench.py --equality              the problems with equality instead
  tools/bench.py --list                  count the problems, run nothing

The TPTP library is at --tptp, or $TPTP. Each problem runs in its own systemd scope capped at --mem. Results go to
bench-results/<settings>/: results.csv, and one output file per problem.
"""
import argparse, csv, os, re, shutil, subprocess, sys, threading, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
GOOD = {"Theorem", "Unsatisfiable", "ContradictoryAxioms"}
BAD = {"CounterSatisfiable", "Satisfiable"}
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
            elif line.startswith(("fof(", "cnf(", "include(")):
                break
    return None, None


def problems(a):
    out = []
    eq = "[SP]EQ" if a.equality else "NEQ"  # SEQ, PEQ: some, only equality
    for p in sorted((a.tptp / "Problems").glob("*/*.p")):
        if not re.search(r"\d[-+]\d", p.name):  # CNF (-) or FOF (+)
            continue
        spc, r = header(p)
        if spc and r is not None and re.match(rf"(FOF|CNF)_(THM|UNS|CAX)_(RFO|EPR)_{eq}", spc) \
                and a.min_rating <= r <= a.max_rating:
            out.append((p, spc, r))
    out.sort(key=lambda x: (x[2], x[0].name))
    if a.limit and a.limit < len(out):
        out = [out[i * len(out) // a.limit] for i in range(a.limit)]
    return out


def run(a, epic, out, p):
    cmd = ["systemd-run", "--user", "--scope", "--quiet", "-p", f"MemoryMax={a.mem}", "-p", "MemorySwapMax=0",
           str(epic), "-t", str(a.time), *([] if a.proofs else ["--no-proof"]), "-v", "--strategies", a.strategies,
           "--tptp-root", str(a.tptp), str(p)]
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
    ok = status in GOOD
    return rc, status, wall, w.group(1) if ok and w else "", c.group(1) if ok and c else ""


def summary(rows, out):
    rows = list(rows)
    if not rows:
        return
    n = len(rows)
    good = [r for r in rows if r["status"] in GOOD]
    print(f"\n{len(good)} of {n} proved ({100 * len(good) / n:.1f}%)\n")

    def table(title, key):
        tot, ok = Counter(map(key, rows)), Counter(map(key, good))
        print(f"{title:<20}{'proved':>8}{'of':>7}{'%':>8}")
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
    table("class", lambda r: "_".join(r["spc"].split("_")[:3]))
    print("status:  ", ", ".join(f"{k} {v}" for k, v in Counter(r["status"] for r in rows).most_common()))
    print("first:   ", ", ".join(f"{k} {v}" for k, v in Counter(r["strategy"] for r in good).most_common()))
    print("within:  ", ", ".join(f"{t} s {sum(float(r['wall']) <= t for r in good)}" for t in (0.1, 1, 2, 5, 10)))
    wrong = [r["problem"] for r in rows if r["status"] in BAD]
    if wrong:
        print("WRONG? (called satisfiable):", " ".join(wrong))
    unchecked = [r["problem"] for r in good if r["checked"] != "yes"]
    if unchecked:
        print("proved but not checked:", " ".join(unchecked))
    print(f"\n{out}/results.csv")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("-t", "--time", type=int, default=10, help="seconds per problem (10)")
    ap.add_argument("-j", "--jobs", type=int, default=1, help="problems at a time (1: the preset already uses 8 threads)")
    ap.add_argument("--mem", default="4G", help="memory cap per problem (4G)")
    ap.add_argument("--strategies", default="epsilon", help="as for epic (epsilon)")
    ap.add_argument("--min-rating", type=float, default=0.01)
    ap.add_argument("--max-rating", type=float, default=1.0)
    ap.add_argument("--equality", action="store_true", help="the problems with equality instead")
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
        for k, v in sorted(Counter("_".join(s.split("_")[:3]) for _, s, _ in ps).items()):
            print(f"{k:<14}{v:>6}")
        print(f"{'total':<14}{len(ps):>6}   (at most {len(ps) * a.time / a.jobs / 3600:.1f} h)")
        return

    git = lambda *x: subprocess.run(["git", "-C", str(REPO), *x], capture_output=True, text=True).stdout.strip()
    commit = git("rev-parse", "--short", "HEAD") + ("-dirty" if git("status", "--porcelain", "src") else "")
    name = f"{commit}-{a.strategies.replace(',', '_').replace(':', '-')}-{a.time}s-{a.mem}-j{a.jobs}{'-eq' if a.equality else ''}{'-proofs' if a.proofs else ''}"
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
        rc, status, wall, strat, checked = run(a, epic, out, p)
        with lock:
            if stop.is_set() or rc in (-2, 130):  # interrupted: not a result
                return
            row = dict(zip(FIELDS, (p.stem, spc, f"{rating:.2f}", status, f"{wall:.2f}", strat, checked)))
            done[p.stem] = row
            w.writerow(row)
            f.flush()
            k = sum(q.stem in done for q, _, _ in ps)
            g = sum(done[q.stem]["status"] in GOOD for q, _, _ in ps if q.stem in done)
            print(f"[{k}/{len(ps)}] {g} proved  {p.stem:<16} {rating:.2f}  {status:<14} {wall:5.1f} s  {strat}", flush=True)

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
