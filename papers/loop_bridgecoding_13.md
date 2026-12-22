# Loop bridgecoding_13: list-equality strengthening REFUTED (count vs list separation) + Stage2Vanish sufficient conditions

DECIDES: (1) whether loop_11/12 count-form characterization
strengthens to list form (coded trace list = traceC exactly)
for arbitrary oracle-independent codings; (2) when
Stage2Vanish (loop_11) does follow: sufficient conditions in
compositional classes, and failure inside precSelGen.
HOURS: one separation + one vanish-boundary pass.
PRIOR CASE: loop_bridgecoding_12 (9826698e: coded-trace
characterization count form, flip obstruction), loop_11
(evalT, Stage2Vanish + counterexample), loop_10 (twoStage
rfCode iff), loop_09 (choiceCode), loop_06 (precSelGen).
ANALOGUE: trace-length vs trace-list (fuel-independence of
evalT traces); zero-query invariance.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): structural (trace equality stratum)
=> ZOOM list-trace stratum, not dial (this loop). STOC: not
re-attempted (main-session cycle 7 failed).

QUESTION (effect terms): loop_12 characterization says exact
codings have trace LENGTH = lazy count. Does exactness force
the trace LIST itself (`traceC`)? And loop_11's vanish failed
for arbitrary stage 2 — under which compositional hypotheses
does it hold, and does it fail inside named classes?

DOMAIN CENSUS (actors: `evalT` traces + fuel-independence;
`ListExactAt`; zero-query-at-stop stage-2 codes;
`choiceCode X Y` with zero-query subcodes; precSelGen stage 2
`.prec byc cg` with base-returning step; currency: trace
lists, query counts, oracle agreement):

- List level: `l = traceC O (assign acode) c` as lists
  (indices and order), vs count level: `l.length = lazy count`.
- Vanish classes: zero-query at stops (`h1/h0` ∀ oracle/fuel);
  choiceCode of zero-query-at-0 subcodes (extraction lemmas).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42: list equality failing while
count equality holds is not an obstruction to exactness —
the list-level shape was simply the wrong sought term
(per-point coincidence family), count level is the invariant
the mechanisms actually meet. Fig 5 :65-66: `ListExactAt`
bound as an ordinary term is refuted by a concrete coding,
which is the discipline working. Fig 6 :32: `evalT_mono_ge`
improves the loop_11 traced instrument to fuel-independent
lists, making the separation well-posed.

## TASK 1 RESULT: separation (kernel)

Section 31 (new):

- `evalT_mono_ge` + `evalT_unique`: traced evaluations persist
  upward in fuel with the same list; lists are fuel-independent
  at fixed result.
- `ListExactAt` (definition) + `listExactAt_imp_exactAt`:
  list-level ⇒ count-level exactness.
- `exactAt_not_imp_listExactAt` (COUNTEREXAMPLE): coding
  `.comp .query (.comp .query (constNat 1))` at the all-true
  oracle on `.iteC (.oracleLeaf 0) (.oracleLeaf 1)
  (.oracleLeaf 2))` is exact (value 1, count 2 = lazy count)
  with trace list `[1, 1] ≠ [0, 1] = traceC` at every fuel
  (fuel-independence makes "every fuel" kernel). Hence
  exactness does NOT imply list equality; count-level
  exactness (`ExactAt`) is strictly weaker than list-level
  (`ListExactAt`) for arbitrary codings. Classes characterized:
  CountExact = ExactAt (loop_11/12 iff), ListExact ⊊ CountExact
  (strict), remaining shape between them = equal-length traces
  with different indices/orderings.

## TASK 2 RESULT: Stage2Vanish boundary (kernel)

Section 32 (new):

- `OEvalnQ_success_guard`: successful eval at fuel `F` has
  input `≤ F - 1`.
- `stage2Vanish_of_zero_at_stops` (SUFFICIENT): any `S`
  spending 0 queries at both stop inputs (all oracles/fuels)
  vanishes on the unchosen branch (queries_zero_independent).
- `choiceCode_vanish_of_zero_subcodes` (SUFFICIENT,
  compositional dispatch class): `choiceCode X Y` with `X, Y`
  spending 0 queries at input 0 vanishes; via extractions
  `choiceCode_at_one_factors` / `_at_zero_factors` (factorize
  a choice eval through comp/pair/prec inv lemmas; yChoice
  half contributes (0,0) at input 1 by
  `yChoiceCode_at_one_eq`) reducing choice queries to the
  selected subcode's count.
- `precSelGenStage2_not_vanish` (FAILURE in precSelGen):
  `S = .prec (.comp .query (constNat 2)) (.comp .right
  .right)` at all-true oracle: `S@1 = (1,2)`; flip index 2
  (agreement on `traceC x = [1]`) gives `(0,2)` — vanish
  fails. The arbitrary step returning the base value
  transmits else-branch dependence. (Steps ignoring the base
  value, `.comp xc .zero` precSelProgL shape, are the
  contrasting class; vanish there is the zero-query/base-count
  invariance question, not claimed here beyond the
  zero-query sufficient condition.)

## VERDICT

- Task 1: list form REFUTED in general; separation proved
  (count ⊋ list, kernel counterexample + fuel-independence).
  Loop_11/12 count characterization stands as the correct
  per-input invariant for arbitrary codings.
- Task 2: vanish holds in zero-query classes (both general
  stage-2 zero-query and choiceCode of zero-query subcodes);
  vanish FAILS inside precSelGen with base-returning step
  (kernel counterexample). Remaining shape: faithful-but-
  querying subcodes (dependence transported semantically
  without zero counts) — extraction lemmas are the tools
  proved here for that closure.
- No P=NP/P!=NP claim; no circuit lower bound. STOC not
  re-attempted (cycle 7 main session; provenance unchanged).

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 31-32):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: evalT fuel-persistence (all constructors;
prec m.casesOn, rfind search recursion); list uniqueness at
max fuel; concrete counterexample evals by comp/query/constNat
assembly (no decide on OEvalnQ); traceC computation on leaves;
guard helper (top-guard extraction per constructor); zero-query
vanish both stops; choice extraction at both stops (yChoice
(0,0) at 1 via notProg mono-uniqueness; pick base/step arms;
Y extraction through prec-one step); precSelGen counterexample
concrete prec_one evals at both oracles (right/right step
extraction via unpair_pair). Not closed: vanish for
choiceCode of merely faithful (querying but trace-agreeing)
subcodes (extraction lemmas proved; reassembly at same fuel
with faithfulness transport remains); vanish for
precSelProgL-shaped steps `.comp xc .zero` beyond zero-query
base counts; syntactic list-membership form of vanish vs
semantic agreement form.
