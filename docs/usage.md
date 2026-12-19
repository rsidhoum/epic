# Running εpic

<!-- src/documented.rs reads the first cell of every table row: a code
span that starts with - is an option, with a placeholder exactly when
it takes a value. -->

```
epic [options] FILE...
```

`epic --help` prints the options that most runs need. This page has
every option, what εpic prints and its exit codes. The strategies that
`-s` takes, the schedule and every setting are in
[strategies.md](strategies.md).

## Problems

FILE is a TPTP problem: FOF or CNF, which may have epsilon terms
`@+[X] : F` ([epsilon-terms.md](epsilon-terms.md)), or THF without type
variables, which εpic first encodes in first-order logic. In what εpic
prints, the name of the problem is the name of its file without the
extension.

An `include()` file is looked up beside the file that includes it, then
in the directory of `--tptp-root`, then in `$TPTP`, then in each
directory above the including file.

With several problems, on the command line or in a file of `--list`,
each runs in a process of its own: see
[Several problems](#several-problems).

## What εpic prints

```
$ epic --no-proof examples/drinker.p
% SZS status Theorem for drinker
```

The status comes first; with `-v`, after the features of the problem
and the rule of the schedule that matched. Without `--no-proof`, the
proof or the model that the status claims follows
([proofs.md](proofs.md)). For a model, a line also says its size, even
with `--no-proof`.

| Status | |
|---|---|
| `Theorem` | a proof that the conjecture follows from the axioms |
| `Unsatisfiable` | a proof that the problem, which has no conjecture, is unsatisfiable |
| `ContradictoryAxioms` | with `--cax`: a proof that does not use the conjecture, so that the axioms alone are contradictory |
| `CounterSatisfiable` | a model of the axioms where the conjecture is false |
| `Satisfiable` | a model of the problem, which has no conjecture |
| `GaveUp` | every strategy stopped without an answer, as the line `% Every strategy stopped without an answer.` says (with `-v`, why each one stopped); or no strategy applies to the problem (`% no strategy for this problem`) |
| `Timeout` | the time limit came first (with several problems, also a child killed 5 s after it) |
| `MemoryOut` | the memory went over `--memory-limit`, as a line says |
| `SyntaxError`, `Inappropriate` | the problem cannot be read, or εpic does not take it: a line says why |
| `Error` | with several problems: a child that could not start, or that failed without a status ([Several problems](#several-problems)) |

The built-in schedule looks for proofs only. For a model, add the
searches for models, as in `-s default,models`
([strategies.md](strategies.md#default-and-models)).

A proof is checked by reverse unit propagation, unless `--no-certify`
is given; a refutation found just before the time limit may not be
checked in time, and the proof then says so
([search.md](search.md#limits)). A model is always checked by
evaluation before εpic answers.

## Exit codes

| Code | |
|---|---|
| 0 | a proof or a model; also `--help`, `--version`, what the `--print-` options print, and any run of several problems |
| 1 | no answer: `GaveUp`, `Timeout`, `MemoryOut`; also `--print-clauses` on a problem it refuses |
| 2 | a bad command line, which prints what is wrong (see [A bad command line](#a-bad-command-line)); also a file of `--hints` that cannot be read, and a run of children (several problems, `--processes`) when εpic cannot find its own program |
| 3 | a problem that cannot be read or is not taken: `SyntaxError`, `Inappropriate` |
| 101 | an internal error |

## Several problems

With several problems, each runs in a process of its own with the same
options, one after the other; the time limit is that of each problem.
Their outputs follow each other, and a last line counts their statuses
and gives the time. With a file `problems.txt` of two lines,
`examples/epr.p` and `examples/drinker.p`:

```
$ epic -t 60 --memory-limit 4000 --no-proof --list problems.txt
% SZS status Unsatisfiable for epr
% SZS status Theorem for drinker
% problems: 2, Unsatisfiable 1, Theorem 1, 0.0 s
```

A child that prints no status gets one, which εpic prints for it:
`Timeout` if it was still running 5 s after its time limit and was
killed, `Error` if it failed. One that ended well without a status,
asked to print something else (as `--print-tptp`), gets none. The exit
code is 0.

## Options

### Input

| Option | |
|---|---|
| `--list FILE` | also run the problems of FILE, one path per line; empty lines and lines that start with `#` are left out |
| `--tptp-root DIR` | where `include()` files are looked up (also `$TPTP`; see [Problems](#problems)) |
| `--shuffle SEED` | put the formulas, and the operands of `&`, `\|` and `<=>` in them, in an order drawn from SEED |

### Time

| Option | |
|---|---|
| `-t SECONDS`, `--time SECONDS` | the time limit of each problem (default 300; 0: none); not negative |
| `--soft-time SECONDS` | the searches stop then (default: at 95% of the time limit), so that the check and the printing of a proof found late end before the limit; the check itself stops at 95% of it; not negative |

### What is printed

| Option | |
|---|---|
| `--no-proof` | do not print the proof or the model (a proof is still checked) |
| `--no-certify` | do not check the proof |
| `--proof-graph` | after the proof, print it also as a graph in the DOT language: a node for each formula, an edge from each of its parents |
| `--answers` | print the values of the variables of an existential conjecture that a proof gives, checked by reverse unit propagation; also read a statement of role `question` as such a conjecture (else it is not supported) |
| `--cax` | say `ContradictoryAxioms`, not `Theorem`, when the checked proof does not use the conjecture: the axioms alone are contradictory (looked for first, for at most a second) |
| `-v`, `--verbose` | print statistics, and first the features of the problem and its class; if every strategy stops without an answer, why each one stopped |
| `--trace` | print every critical formula as it is added (on stderr) |

### Printing instead of proving

| Option | |
|---|---|
| `--print-tptp` | print the problem, includes expanded, and stop |
| `--print-translation` | print the epsilon translation of the problem, as a proof would (the formulas, the choice axioms, the translation of each), and stop |
| `--print-clauses` | print the clauses that `eres` starts from, with epsilon terms as Skolem terms, and stop; it refuses some problems, as a higher-order one, with a line that says why (exit code 1) |
| `--print-strategies` | print the strategies that a run would use on the problem, one per line, their settings in a fixed order (as `-s` reads them), and stop |

### Hints

| Option | |
|---|---|
| `--hints FILE` | formulas (`fof` or `cnf`) that the search may aim at, never inputs: see the class `hint` of `eres:q=` ([search.md](search.md#hints)) |
| `--save-hints FILE` | with a proof by `eres` or `unit`, write the clauses it derived (without epsilon terms) to FILE, as hints for a later run |

### Strategies, threads and memory

| Option | |
|---|---|
| `-s LIST`, `--strategies LIST` | run these strategies side by side, names separated by commas, each with its settings and maybe a time ([strategies.md](strategies.md)); without `-s`, the list `default`: the strategies that the schedule gives the class of the problem |
| `--schedule FILE` | the rules of FILE before the built-in ones ([strategies.md](strategies.md#the-schedule)) |
| `--cores N` | threads; strategy k runs on thread k mod N (default: one per strategy, at most the cores available) |
| `--shares LIST` | relative time of each strategy on a shared thread, numbers separated by commas; not used when the list has times ([strategies.md](strategies.md#times)) |
| `--repeat` | once every strategy of a schedule has stopped, run again those that used all their time, with twice the time of the round before |
| `--time-scale F` | multiply the time of every `NAME@SECONDS`, of `-s` and of `--schedule`, by F (positive); a schedule made for N threads takes as long on C threads with F = C/N |
| `--processes` | run each strategy in a child process of its own (`epic` with `-s` and `-t`), at most `--cores` at a time, in turn as a schedule: a child that runs out of memory does not end the others |
| `--memory-limit MB` | once the resident memory of the process is over MB megabytes (read after the steps of the searches), end with `MemoryOut` (`-v`: with the statistics of the strategy that read it); with `--processes`, each child has the limit, and one still over it a little later is killed ([search.md](search.md#limits)) |

### Instance generation

These are the defaults of `fifo` and `cost`.

| Option | |
|---|---|
| `--batch N` | most instances added per round (2048; 0 reads as 1), unless the strategy sets it (`fifo:batchN`) |
| `--max-weight N` | heaviest witness (400), unless the strategy sets it (`fifo:wN`) |
| `--age-ratio N` | cheapest conflicts taken per oldest one (1), unless the strategy sets it (`fifo:rN`) |

### Help

| Option | |
|---|---|
| `-h`, `--help` | print the options that most runs need, and where this page is |
| `-V`, `--version` | print the version |

## A bad command line

An unknown option, a missing or bad value, an unknown strategy, no
problem, a file of `--list` that cannot be read, or a file of
`--schedule` that cannot be read or has a bad line: εpic prints what is
wrong and where the help is, on stderr, and ends with exit code 2.

```
$ epic --bogus examples/drinker.p
epic: unknown option --bogus
try epic --help
```
