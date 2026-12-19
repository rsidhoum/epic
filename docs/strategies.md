# Strategies and their settings

<!-- src/documented.rs reads the first cell of every table row: a code
span with a colon is a setting, and must be one that the parser reads. -->

A strategy is the name of a search, then its settings, each after a
colon, and maybe a time after `@`: `unit:neg:w48`, `eres:nosel`,
`eres:sos@0.5`. `-s` takes a list of strategies separated by commas,
which run side by side: `epic -s eres:nosel,unit:neg FILE`. This page
lists every search and every setting; [search.md](search.md),
[sat.md](sat.md) and [equality.md](equality.md) explain groups of them,
with examples. The options of the command line are in
[usage.md](usage.md).

In the tables, N is a number, and a word in capitals after `=` is a
value that the row describes. `NAME:` stands for any search, as in
`eres:sine` or `fifo:sine`. A setting that is not given is off, or at
the default in parentheses. A setting said to be incomplete, or not
complete, may lose what a proof needs: the strategy then gives up
sooner, and never claims anything else.

## The searches

| Search | |
|---|---|
| `fifo` | instance generation, literals expanded in order |
| `cost` | instance generation, cheapest literals expanded first |
| `unit` | unit-resulting epsilon resolution |
| `eres` | epsilon resolution |
| `herbrand` | function-free problems: every critical formula over the constants; a model if none refutes |
| `fmb` | finite models, size by size |

## `default` and `models`

In a list, `default` stands for the strategies of the schedule for the
class of the problem (below), and `models` for the searches for finite
models: `fmb,herbrand` (with equality: `fmb`; none for higher-order
problems). Without `-s`, the list is `default`. The built-in rules look
for proofs only: `-s default,models` also looks for models.
`--print-strategies` prints the strategies that a run would use
([usage.md](usage.md#printing-instead-of-proving)).

## The schedule

The first rule whose pattern matches the class of the problem gives the
strategies that `default` stands for. The built-in rules, in order:

| Pattern | Problems | Strategies |
|---|---|---|
| `H*` | higher-order | `cost,fifo:lam,fifo:noext,eres,eres:lam:pattern,eres:lam:noext,unit:w32:r8,unit:neg` |
| `???S*` | some equality | `fifo,cost,eres,eres:nosel,eres:head:depth:a7,unit:r16,cost:axioms,unit:neg:axioms` |
| `???P*` | pure equality | `fifo,cost,eres,eres:nosel,eres:head:depth:a7,unit:r16,cost:axioms,unit:neg:axioms` |
| `*` | the others | `fifo,cost,eres,eres:nosel,unit:w32:r8,unit:neg,unit:r16,unit:v5` |

`--schedule FILE` puts the rules of FILE before these, one per line:

```
CLASS-PATTERN: STRATEGY,STRATEGY,...
```

As in this file, where the problems of two classes get strategies of
their own, and the others those of the built-in rules:

```
# unit axioms, pure equality: the order of E first, for 10 s
FU?P*: eres:ord=auto@10,unit
# no equality, no function
???NE*: herbrand,eres
```

In a pattern `?` stands for any letter, `*` for any letters; a pattern
has no other characters than capital letters, `?` and `*`. Empty lines
and lines that start with `#` or `%` are comments. A line without `:`,
a bad pattern or an unknown strategy is an error of the command line,
which names the file and the line; a rule cannot use `default` or
`models`.

The class of a problem has seven letters; `-v` prints it, and the rule
that matched.

| Letter | |
|---|---|
| 1 | `F` first-order, `H` higher-order |
| 2 | the axiom clauses: `U` unit, `H` Horn, `G` general |
| 3 | the goal clauses: `U`, `H`, `G`, or `N` for none |
| 4 | equality: `N` none, `S` some, `P` pure |
| 5 | `E` no function but constants after Skolemization, `F` functions |
| 6 | the goal clauses: `G` ground, `N` not |
| 7 | the size by atoms: `S` under 100, `M` under 1000, `L` more |

## Times

`NAME@SECONDS` in a list, as `eres:sos@0.5`: the strategy stops after
that time, a positive number such as `2` or `0.25`. A list with times
is a schedule: each thread runs one strategy at a time and takes the
next one of the list when its own stops (one without a time runs until
the end); `--shares` is then not used. `--repeat` runs again the
strategies that used all their time, `--time-scale` multiplies the
times, `--cores` sets the threads and `--processes` runs each strategy
in a process of its own
([usage.md](usage.md#strategies-threads-and-memory)).

## Settings of `fifo` and `cost`

| Setting | |
|---|---|
| `fifo:wN`, `cost:wN` | heaviest witness (400, or `--max-weight`) |
| `fifo:rN`, `cost:rN` | cheapest conflicts taken per oldest one (1, or `--age-ratio`); for `cost`, also cheapest literals expanded per oldest |
| `fifo:axioms`, `cost:axioms` | equality by its axioms |
| `fifo:nofacts`, `cost:nofacts` | no unit superposition among the selected literals: congruence closure alone refutes the models (enough on ground problems; [equality.md](equality.md#models-refuted-by-congruence-closure-alone)) |
| `fifo:dism`, `cost:dism` | dismatching constraints: an instance made from another blocks the instances of itself that a later conflict of the other one asks for |
| `fifo:actN`, `cost:actN` | literal activity: a selected literal that made N instances is given up for another one true in the model |
| `fifo:sel=L`, `cost:sel=L` | where the model leaves a choice, take the literals best by the list L of `+c` or `-c`, in turn (more, or fewer, is better), c among `sign` (positive), `ground`, `prop`, `num_var`, `num_symb`, `depth` and `conj_symb` (a conjecture symbol), as iProver's --inst_lit_sel; as in `sel=+prop-num_var` |
| `fifo:q=PLAN`, `cost:q=PLAN` | the conflicts wait in the queues of PLAN, written as for `eres:q=` ([Queue plans](#queue-plans)), in place of the cheapest and the oldest in turn (`1w/1age`). Criteria of the two literals in conflict: `w` (the cost), `sym`, `vars`, `maxlit`, `far`; of the instance asked for: `depth` (conflicts from the most general one), `lits` (atoms of its block); also `age` and `rnd`; the classes `unit` and `goal` (a block of a conjecture) |
| `fifo:learnN`, `cost:learnN` | learning restarts: after N instances, start again from the most general ones, keeping the SAT problem, as iProver's --inst_learning_loop_flag |
| `fifo:lfN`, `cost:lfN` | the instances between two restarts grow by the factor N (2) |
| `fifo:batchN`, `cost:batchN` | call the SAT solver once per N instances, as `--batch N` does for all strategies (2048), or iProver's --inst_solver_per_active |
| `fifo:soft`, `cost:soft` | soft assumptions: the SAT solver keeps the selected literals true where it can, as iProver's --soft_assumptions |
| `fifo:subs`, `cost:subs` | an instance that is a tautology, or that an instance with fewer literals subsumes, is not added, as iProver's --inst_subs_new |
| `fifo:gt=G`, `cost:gt=G` | ground the instances with G: `first` (the first constant, the default), `new` (a new constant), `cmax`, `cmin` (the constant most, or least, frequent in the conjecture), `max`, `min` (in the problem), as E's --satcheck |
| `fifo:gts`, `cost:gts` | infer sorts, and ground the variables of each sort with its own term, taken by `gt=G` among the constants of the sort, as iProver's --sub_typing; not with equality; with `model`, a term of another sort than its place reads as that term |
| `fifo:model`, `cost:model` | once no conflict is left, without function symbols: the last SAT model, then the one of the selected literals, as a structure on the closed terms, is a model of the problem if it passes the check by evaluation |
| `fifo:resN`, `cost:resN` | `eres` in turn with the search, on its SAT problem, as iProver's --comb_mode with --res_to_prop_solver active: a turn of `eres` gives N clauses and adds them, with their variables at one constant, to the SAT problem; then the search makes a round. The proofs certify the critical formulas of both searches. Not with a `gt=` other than `gt=first`; a higher-order problem gets the search alone ([sat.md](sat.md#eres-in-the-sat-problem-of-fifo-and-cost)) |

## Settings of `unit`

| Setting | |
|---|---|
| `unit:wN` | heaviest fact kept (64) |
| `unit:vN` | most distinct variables in a fact (no limit) |
| `unit:rN` | lightest facts taken per oldest one (4) |
| `unit:q=PLAN` | queues of facts, as `eres:q=` ([Queue plans](#queue-plans)), in place of `rN`, which cannot go with it (`4w/1age`); `@neg`: only negative facts; no class `hint` nor `core` |
| `unit:fwN`, `unit:vwN`, `unit:ewN`, `unit:pmN`, `unit:mlN`, `unit:cmN`, `unit:nwcN` | the weight `w` of the queues, as the settings of `eres` of the same names |
| `unit:seedN` | the seed of `rnd` and `rq`, as `eres:seedN` |
| `unit:rq` | the queue of each pick is drawn, as `eres:rq` |
| `unit:actN` | stop (give up) when N facts have been given, after the input facts |
| `unit:lrs`, `unit:lrsN` | limited resource strategy, as `eres:lrs` and `eres:lrsN`, for the unit-resulting steps |
| `unit:deepen` | when the search runs out of facts after `wN`, `vN`, `actN` or `lrs` dropped some, start again from the input with those limits doubled |
| `unit:neg` | derive negative facts too |
| `unit:lvage` | input facts and rules are as deep as their level, as `eres:lvage` |
| `unit:sos` | set of support, as `eres:sos`, for the unit-resulting steps (not superposition); for `unit:neg`, else the goal is unused |
| `unit:axioms` | equality by its axioms |
| `unit:pure` | as `eres:pure`, on the facts and rules |

## Settings of `eres`

### Limits

| Setting | |
|---|---|
| `eres:wN` | heaviest clause kept (1000) |
| `eres:actN` | stop (give up) when N clauses have been given, after the input clauses |
| `eres:lrs` | limited resource strategy: new clauses that the search cannot give before the time limit (or `actN`), from the rate of the picks so far, are dropped (incomplete) |
| `eres:lrsN` | `lrs`, with N/10 times that estimate (`lrs` is `lrs10`; `lrs5` drops more, `lrs20` less) |
| `eres:keepN` | when more than N clauses wait, the derived ones that the next N/2 picks would not take are deleted (incomplete) |
| `eres:deepen` | when the search runs out of clauses after `wN`, `actN`, `lrs` or `keepN` dropped some, start again from the input with those limits doubled |

More in [search.md](search.md#limits).

### Queues and weights

| Setting | |
|---|---|
| `eres:aN` | oldest clauses given, of every nine (1; N above 9 counts as 9) |
| `eres:depth` | the age picks take the shallowest clause, the lightest of them |
| `eres:q=PLAN` | queues of given clauses, in place of `aN` and `depth`, which cannot go with it (`1age/4w@neg/4w@-neg`): see [Queue plans](#queue-plans) |
| `eres:seedN` | the seed of `rnd` and `rq` (0) |
| `eres:rq` | the queue of each pick is drawn at random, with the odds of its picks |
| `eres:wait` | the input clauses wait in the queues as derived ones do, instead of being given first |
| `eres:lvage` | an input clause is as deep as its level: `depth` puts first what is near the goal |
| `eres:fwN` | in the weight `w` of the queues, function and predicate symbols weigh N (1) |
| `eres:vwN` | variables weigh N in `w` (1) |
| `eres:ewN` | epsilon symbols weigh N in `w` (as `fw`) |
| `eres:pmN` | positive literals weigh N/10 in `w` (10) |
| `eres:mlN` | the heaviest literal weighs N/10 in `w` (10); `wN` still limits the symbols |
| `eres:cmN` | symbols that no goal clause has weigh N/10 in `w` (10) |
| `eres:nwcN` | clauses that do not descend from the goal weigh N/10 in `w` (10) |

More in search.md, on [queues](search.md#queues) and
[weights](search.md#weights).

### Literal selection

A clause infers on its selected literals, else on its maximal ones.

| Setting | |
|---|---|
| `eres:nosel` | no literal selection (as `s20`) |
| `eres:sN` | literal selection N, numbered as in Vampire (22; see the table below) |
| `eres:s-N` | as `sN`, positive literals in place of negative ones (not equations); complete without equality if `sN` is |
| `eres:smaxN` | no selection in clauses of more than N literals: they infer on maximal ones (no limit) |
| `eres:sposN` | selection only in clauses with at least N positive literals (0) |
| `eres:head` | a positive literal greater than the others is the only one resolved on |
| `eres:after` | no resolution or factoring on a maximal literal that is no longer maximal once the unifier is applied |
| `eres:lcm=M` | how literals compare, as Vampire's literal_comparison_mode: `standard` (the default: by their atoms), `predicate` (by the precedence of their predicates first, equations lowest), `reverse` (as `predicate`, and of one predicate the negative literals below the positive ones and in reverse order; not complete) |

| N | The literals selected |
|---|---|
| `22` | the heaviest negative literal (the default) |
| `21` | the same if several literals are maximal |
| `20` | none (as `nosel`) |
| `1` | a negative literal maximal among the negative ones |
| `0` | every literal |
| `2` | the best negative literal, or the maximal ones if all are better than it; better is heavier |
| `3` | as `2`; better is, until one differs: not a positive equation, fewer variables as arguments, fewer distinct variables |
| `4` | as `2`; better is, until one differs: not a positive equation, fewer variables as arguments, fewer variable occurrences, heavier |
| `10` | as `2`; better is, until one differs: a negative equation, heavier, negative |
| `1002`, `1003`, `1004`, `1010` | the best literal alone, as `2`, `3`, `4`, `10` rank them; not complete |
| `11` | the negative literal that resolves with the fewest active literals when the clause is given (or the maximal one, if alone and positive), ties as `3` |
| `1011` | the same among all literals; not complete |

### Set of support

| Setting | |
|---|---|
| `eres:sos` | set of support: every inference has a premise that descends from the goal (incomplete; gives up without a goal) |
| `eres:sost` | `sos`, where the input clauses outside the support infer on all their literals |

More in [search.md](search.md#the-goal).

### Equality

| Setting | |
|---|---|
| `eres:axioms` | equality by its axioms |
| `eres:ac` | with native equality, delete a new clause with an equation whose sides are equal modulo the commutative and the associative symbols of the input (unit clauses state their laws, which stay), as E's AC handling |
| `eres:etr` | with native equality, delete a new clause that is valid in logic with equality, as congruence closure shows, as Vampire's equational tautology removal |
| `eres:irw` | with native equality, inner rewriting: an inequation `s != t` of a clause, `s` greater than `t`, rewrites `s` to `t` in the other literals, as Vampire's inner rewriting |
| `eres:fsd` | with native equality, subsumption demodulation: an active clause `l = r \| C` whose `C` lies in a new or given clause at some values rewrites `l` to `r`, at those values, in another literal of it, as Vampire's forward subsumption demodulation (not in higher-order problems) |
| `eres:tgt` | name the closed subterms of the goal clauses (not constants) by epsilon terms: the name `e` of `t` is `eps x. x = t`, a constant; its critical formula at `t` gives `t = e`, which rewrites `t` to `e`, as Vampire's tgt=ground (with native equality, not in higher-order problems) |
| `eres:ins`, `eres:insN` | name alike the closed sides of at least N symbols (10 without N; not constants) of the inequations of the input clauses: `s != t \| C` becomes `s != e \| C`, and `t` is rewritten apart, in `t = e`, as with Vampire's inequality splitting |

More in [equality.md](equality.md) and [search.md](search.md#names-for-closed-terms).

### Simplification

| Setting | |
|---|---|
| `eres:fsr` | subsumption resolution: a literal of a new clause goes when an active clause resolves it away |
| `eres:cond` | condensation: a new clause becomes an instance of it with fewer literals |
| `eres:bs` | backward subsumption: a clause that becomes active deletes the active clauses it subsumes |
| `eres:bsr` | backward subsumption resolution: a clause that becomes active cuts a literal from active clauses, as `fsr` does from new ones |
| `eres:orphans` | when `bs`, `bsr` or rewriting deletes an active clause, the waiting clauses inferred from it go too |
| `eres:idx=fv` | a new clause of more than six literals looks for the active clauses that subsume it in a trie of feature vectors (literal counts by predicate and sign, symbol counts), not in a tree by one literal. The same search: faster with many predicates, slower with few (default `idx=trees`) |
| `eres:udel` | unit deletion of the given clause: the literals that active unit clauses delete go when it is picked (always so with equality) |
| `eres:kdel` | unit deletion by the unit clauses that wait too, each made when first used |
| `eres:contractN` | every N given clauses, the unit clauses among them simplify the waiting clauses: those they subsume go, those with a literal they delete are derived again without it |

More in search.md, on [subsumption](search.md#subsumption) and
[waiting clauses](search.md#waiting-clauses).

### The input clauses

| Setting | |
|---|---|
| `eres:nmN` | name the subformulas of more than N clauses in every input (else only in inputs of more than 256 clauses, N 16); equal subformulas share their name |
| `eres:pure` | leave out the input clauses with a predicate of one sign only in the clauses left (not equality) |
| `eres:bce` | leave out the blocked input clauses, those with a literal whose resolvents are all tautologies (not with native equality) |
| `eres:semf` | semantic filter: read as false every predicate that no kept input clause needs true, and leave out the input clauses that this makes true |
| `eres:pe`, `eres:peN` | predicate elimination: the input clauses with a predicate that each has once are replaced by their resolvents on it, when these are no more than they (`peN`: at most N more); not with native equality |
| `eres:prep` | simplify the input clauses by each other before the search: subsumption, unit deletion, subsumption resolution and condensation |
| `eres:split` | split the input clauses whose literals with variables fall into parts that share no variable: each part gets a new atom without arguments, which stands for it in the clause (iProver's ground splitting); not with native equality |

### Other inferences

| Setting | |
|---|---|
| `eres:urr` | unit-resulting resolution: a clause and unit clauses that resolve away all its literals but one give that one, at once (not in higher-order problems) |
| `eres:flr` | forward literal rewriting: active clauses `L \| M` and `~L \| ~M` rewrite an instance of `~L` in a new clause to `M` (`L` to `~M`), if smaller; not complete, not on equations nor in higher-order problems |
| `eres:nores` | no binary resolution: superposition (and `urr`, if set) alone; may give up where predicates must be resolved |
| `eres:pattern` | in higher-order problems, make lambda terms that unify |

### The SAT solver

| Setting | |
|---|---|
| `eres:satcheck`, `eres:satcheckN` | SAT check: every N given clauses (500 without N), the SAT problem gets the given clauses so far with every variable set to one constant, and is solved (at most 10000 conflicts): unsatisfiable, it is a refutation |
| `eres:gs` | global subsumption: a new clause loses the literals that unit propagation over the input and given clauses, their variables read as constants, shows unnecessary (not in higher-order problems) |
| `eres:gsi` | the same on the input clauses, before the search |
| `eres:probe` | the unit clauses that the input clauses imply by unit propagation, their variables read as constants, literal by literal, join them before the search |
| `eres:avatar` | a given clause that falls into parts without common variables is split: a second SAT solver chooses the parts that hold, and clauses carry the parts they depend on (first order without native equality) |
| `eres:avsoft` | with `avatar`: the solver keeps the parts it chose before when it can |

More in [sat.md](sat.md).

## Settings of `herbrand`

| Setting | |
|---|---|
| `herbrand:iN` | at most N thousand critical formulas (200) |
| `herbrand:sorts` | infer sorts (a variable has the sort of the places it fills); a quantifier takes only the closed terms of its sort |

## Settings of `fmb`

| Setting | |
|---|---|
| `fmb:mN` | largest domain tried (16) |
| `fmb:iN` | at most N thousand ground clauses per size (4000) |
| `fmb:sorts` | infer sorts; a sort where no function of arity > 0 takes its values and no positive equation has a variable side has at most as many elements as it has constants; symmetries are broken in each sort |

## Settings of every search

`herbrand` and `fmb` take every input as it is: of these settings, they
take only `nodw` and those of the order on terms.

### Axiom selection and the goal

| Setting | |
|---|---|
| `NAME:sine` | keep only the axioms reached from the conjecture through rare symbols (SInE) |
| `NAME:sineN` | the same; a symbol at most N/10 times as common as the rarest of an axiom reaches it (N at least 10, as `sine15`; `sine` is `sine10`) |
| `NAME:sdN` | the same, in at most N rounds |
| `NAME:sgN` | the same; a symbol in at most N axioms reaches all of them |
| `NAME:gtg` | without a conjecture, take for the goal the last formula and those with a function symbol found in no other formula (`gtg` is `gtgp:gtgs`) |
| `NAME:gtgp`, `NAME:gtgpN` | the same, the last N formulas (without N, the last one) |
| `NAME:gtgs`, `NAME:gtgsN` | the same, those with a function symbol in at most N formulas (without N, in no other one) |
| `NAME:updr` | leave out the definitions of predicates used nowhere else |

The levels that the selection gives the formulas are in
[search.md](search.md#levels-of-the-axiom-selection).

### Rewriting the input formulas

| Setting | |
|---|---|
| `NAME:simp` | drop `$true`, `$false` and double negations, merge nested `&` and `\|`, outside the operands of `<=>`, before the search |
| `NAME:ms` | move quantifiers inward (miniscoping) before the search |
| `NAME:defimp` | keep `p => F` or `F => p` of a definition `p <=> F` where `p` is used in one polarity only |

### The order on terms

| Setting | |
|---|---|
| `NAME:nodw` | every symbol weighs 1 in the order on terms, also one that an input equation defines, which then is not rewritten away |
| `NAME:kw=arity2`, `NAME:kw=rare`, `NAME:kw=common` | in the order on terms, with `kw=arity2` a symbol weighs 1 + its arity squared; with `kw=rare` rare symbols weigh more, 1 + log2 of the most occurrences of a symbol in the inputs - log2 of its own; with `kw=common` frequent ones weigh more, 1 + log2 of its own |
| `NAME:kwcN` | constants weigh N in the order (1 <= N <= 65536) |
| `NAME:kweN` | epsilon symbols weigh N in the order (1 <= N <= 65536) |
| `NAME:prec=BASE` | the precedence of the order on terms: `arity` (the default: by arity, then in order of occurrence), `revarity`, `rare` (the rarer the greater, by occurrences in the inputs), `common`, `occ` (in order of occurrence), `revocc`; then `+CLASS` puts a class above the others, `-CLASS` below, each class once at most, the first move first: `goal` (the symbols of the goal), `eps` (epsilon symbols), `const` (constants), as in `prec=rare+goal-eps` |
| `NAME:lpo` | the lexicographic path order on terms, with the precedence of `prec=`, instead of the Knuth-Bendix order: the weights then play no part |
| `NAME:ord=auto` | the weights and the precedence that `kw=` and `prec=` do not set are chosen from the class of the problem (`-v` prints them), as E's automatic orders: for unit equality (class `FU?P` with a unit goal or none) `kw=rare` and `prec=rare`; for the other first-order problems with equality and functions (`F??[SP]F`) `kw=rare`; else the default |

### Higher-order problems

| Setting | |
|---|---|
| `NAME:lam` | try lambda terms of common shapes |
| `NAME:noext` | no extensionality |

`eres` also has `eres:pattern` ([Other inferences](#other-inferences)).

## Queue plans

`q=PLAN` sets the queues that clauses wait in (facts in `unit`,
conflicts in `fifo` and `cost`): queues joined by `/`, at most six, each
with its picks per round, its order (one to three criteria joined by
`.`; `-` before one: largest first), and maybe `@C` or `@-C`: only the
clauses of class C, or only the others. At least one queue makes picks.
As in `eres:q=1age/4w@neg/4w@-neg`, the default of `eres`. How the
queues take turns, with examples: [search.md](search.md#queues).

| Criterion | | `eres` | `unit` | `fifo`, `cost` |
|---|---|---|---|---|
| `age` | the order in which they were kept | yes | yes | yes |
| `w` | the weight, by `fwN` to `nwcN` (in `fifo` and `cost`, the cost) | yes | yes | yes |
| `sym` | symbols, whatever `fwN` to `nwcN` | yes | yes | yes |
| `depth` | inference steps from the input (in `fifo` and `cost`, of the instance asked for: conflicts from the most general one) | yes | yes | yes |
| `lits` | literals (in `fifo` and `cost`, of the instance asked for: the atoms of its block) | yes | yes | yes |
| `plits` | positive literals | yes | yes | no |
| `vars` | distinct variables | yes | yes | yes |
| `maxlit` | the weight of the heaviest literal | yes | yes | yes |
| `far` | symbols that no goal clause has | yes | yes | yes |
| `rnd` | random, by `seedN` (seed 0 in `fifo` and `cost`) | yes | yes | yes |
| `level` | the round of the axiom selection (`NAME:sine`...) that reaches its input, even if nothing is left out: 0 for the goal, one more than the last if none does; of a derived clause, the least of its premises | yes | yes | no |
| a class | 0 in it, 1 out | | | |

| Class | | `eres` | `unit` | `fifo`, `cost` |
|---|---|---|---|---|
| `neg`, `pos` | no positive, no negative literal | yes | yes | no |
| `unit` | one literal | yes | yes | yes |
| `ground`, `horn` | no variable, at most one positive literal | yes | yes | no |
| `goal` | descends from the negated conjecture | yes | yes | yes |
| `hint` | subsumes a clause of `--hints` that no given clause subsumes yet | yes | no | no |
| `lvK` | of level K at most | yes | yes | no |
| `core` | depends on a part that `avsoft` last failed to keep | yes | no | no |
