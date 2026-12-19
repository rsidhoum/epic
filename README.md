# εpic

εpic is an automated theorem prover for first-order logic based on Hilbert's epsilon calculus.
It reads TPTP problems and prints TSTP proofs.

It replaces quantifiers with epsilon terms, then looks for **critical formulas** `A(t) => A(eps x. A)` that make the problem propositionally unsatisfiable.
A proof is a list of critical formulas and a propositional refutation: see [docs/proofs.md](docs/proofs.md).
A problem may have epsilon terms of its own, `@+[X] : F`: see [docs/epsilon-terms.md](docs/epsilon-terms.md).

## Building

εpic needs a recent stable Rust and a C++ compiler, for the
[CaDiCaL](https://github.com/arminbiere/cadical) SAT solver.

```
cargo build --release
cargo test --release
```

## Usage

```
target/release/epic [options] FILE...
```

| Option | |
|---|---|
| `-t SECONDS` | time limit (default 300) |
| `-s LIST` | the strategies to run side by side |
| `--tptp-root DIR` | where `include` files are looked up (also `$TPTP`) |
| `--no-proof` | do not print the proof |
| `-h`, `--help` | the options that most runs need |

## Documentation

- [docs/usage.md](docs/usage.md): every option, what εpic prints, the exit codes
- [docs/strategies.md](docs/strategies.md): the searches, the schedule, every setting
- [docs/proofs.md](docs/proofs.md): the proofs that εpic prints
- [docs/epsilon-terms.md](docs/epsilon-terms.md): problems with epsilon terms
- [docs/search.md](docs/search.md): how `eres` and `unit` choose what to give
- [docs/sat.md](docs/sat.md): the SAT solver during the search of `eres`
- [docs/equality.md](docs/equality.md): equality beyond superposition and rewriting

## Licence

[CeCILL 2.1](LICENSE), a free software licence compatible with the GNU GPL.
