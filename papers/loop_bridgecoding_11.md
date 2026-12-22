# Loop bridgecoding_11: traced queries of arbitrary coding evaluations (evalT), index-selective exotic coding, stage-2 vanish

DECIDES: (1) non-compositional invariant: for arbitrary
oracle-independent coding functions (whole-Circ inspection
allowed), a per-input traced-prefix characterization of lazy
exactness at iteC nodes via a traced evaluator, plus an exotic
index-selective coding beyond the routed class with exactness
characterized. (2) twoStageFull for arbitrary stage 2:
stop-exactness plus traced-query vanishing on the unchosen
branch, with the remaining shape named.
HOURS: one traced-evaluator + one exotic-coding pass.
PRIOR CASE: loop_bridgecoding_10 (c94b749b: twoStageRfSel_rfCode_iff,
choice stage 2, routedGen2 count-routing), loop_09
(HasLazyTrace_exactAt_iteC, choiceCode/lazySelCode),
loop_08 (twoStageFull progL prec, condRoute_counterexample),
loop_07 (condExec), loop_05 (traceC, factorization inv lemmas).
ANALOGUE: OEvalnQ factorization tree (loop_05 §14 inv lemmas
generalized to a full traced evaluator).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): remaining classes structural => ZOOM
traced-prefix stratum (this loop). STOC retry skipped per task
(cycle 6 failed in loop_10 record; no new source URL in-tree).

QUESTION (effect terms): loop_10 left: (a) what exactly do
arbitrary (non-compositional) codings trace when they are lazy
exact at iteC — is there a per-input characterization in terms
of the coding's own traced queries, and can a coding select
its selector mechanism by a whole-circuit index query-freely?
(b) For arbitrary stage 2 `S`, is stop-exactness the whole
story, or does exactness also force `S`'s traced queries on
the unchosen branch to vanish at the stop inputs?

DOMAIN CENSUS (actors: `evalT` traced evaluator and its trace
lists; arbitrary coding functions `code : Nat → Circ → OCode`;
`indexSelCode cc X Y idx` with `idx = encode (.iteC cond x y)`;
`Stage2Vanish S O acode x y`; currency: traced query lists,
counts at sufficient fuel, pointwise ExactAt):

- Traced queries of a coding evaluation: `evalT O F P n`
  mirrors `OEvalnQ` accumulating queried indices in
  factorization order (comp/pair/prec/rfind subevaluations;
  query node appends its index). For a coding function, the
  trace at `(O, acode, c)` is the list from `evalT` of
  `code acode c` at input 0 at any successful fuel.
- Vanish (stage 2): semantic agreement form — `S` at stop
  input 1 (resp. 0) is invariant under oracle changes agreeing
  on `traceC` of the then (resp. else) branch.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: `evalT` trace lists and
`Stage2Vanish` are the sought shapes bound as ordinary terms;
exactness and vanishing become refusable per input. Fig 8
:40-42: vanish failing by per-oracle coincidence is neither
underivable nor a leak of the mechanism — it is the named
remaining shape (stop-exactness at one oracle does not see
which indices were queried). Fig 6 :32: `indexSelCode`
improves the one-query routing counterexample instrument into
a full selector-choice coding.

## TASK 1 RESULT: traced characterization + index-exotic (kernel)

Section 26 (new):

- `evalT`: traced evaluator mirroring `OEvalnQ` (fuel/code
  recursion incl. prec `m.casesOn` and rfind search), returning
  `(value, queries, trace list)`.
- `evalT_spec`: traced eval projects to `OEvalnQ`, trace length
  = query count. `evalT_of_some`: every successful eval has a
  trace (read off the factorization tree).
- `evalT_agree`: traced evals invariant under oracle changes
  agreeing on traced indices — per-index traced-prefix
  invariance for arbitrary codes, no shape hypothesis.
- `exactAt_iff_codeTrace` (per-input characterization, arbitrary
  coding functions): exactness at `(O, acode, c)` iff traced
  eval returns the value bit with trace length the lazy count.
- `exactAt_of_agree_codeTrace`: exactness transfers to `O'`
  agreeing on `traceC` of the iteC circuit (evalC fixed) and on
  the coding's own traced indices (evalT fixed); no
  `HasLazyTrace` hypothesis — the loop_09 invariance with the
  coding's actual trace instead of an assumed property.

Section 27 (new, exotic beyond routed class):

- `precSelCode_exact_of`: prec selector assembly (cond false
  or else-count zero), the missing backward direction for the
  prec class at arbitrary subcodes.
- `indexSelCode cc X Y idx`: parity of a query-free
  whole-circuit index selects `lazySelCode` (even) vs prec
  selector (odd) — a non-compositional coding (index from
  `encode` of the whole node; cf. loop_07 routeP seed).
- `indexSelCode_exact_iff` / `indexSel_encode_exact_iff`:
  exact (given exact subcodes) iff index even, or cond false,
  or else-branch lazy count zero. The prec leak condition
  appears exactly on odd indices; on even indices the exotic
  arm is exact unconditionally.

## TASK 2 RESULT: stage-2 vanish (kernel)

Section 28 (new):

- `Stage2Vanish` (semantic agreement form, both stop inputs).
- `twoStageRfSel_exact_of_stage2`: stop-exactness + vanish ⇒
  whole exact over concrete rfCode (loop_10 backward; vanish
  unused in this direction, stated to fix the shape).
- `twoStageRfSel_exact_imp_stage2exact`: whole exact ⇒
  stop-exactness (loop_10 forward).
- `stage2Vanish_not_imp_from_exact` (COUNTEREXAMPLE): vanish
  does NOT follow from exactness for arbitrary `S`. At the
  all-true oracle with `cond/x/y` leaves, `S = .comp .query
  (constNat 2)` is stop-exact for `x` at input 1 (queries the
  unchosen index 2; count/value coincide at this oracle), the
  whole selector is exact, yet vanish fails (flip index 2
  alone). Remaining shape named: per-oracle coincidence at
  the stop input — stop-exactness at one oracle cannot see
  which indices `S` queried.
- `twoStageFull_rfCode_precSelProgL`: loop_08 assembly over
  concrete rfCode: prec-headed progL stage 2 exact iff
  `leakZeroAt` of the whole node.

## VERDICT

- Task 1: invariant theorem for arbitrary codings in traced
  form (`exactAt_iff_codeTrace`, `exactAt_of_agree_codeTrace`
  via `evalT`); exotic index-selective coding beyond routed
  class characterized (`indexSelCode_exact_iff`). Hypotheses
  exactly as stated in sections 26–27 (subcode ExactAt for the
  exotic; none beyond successful traced eval for the
  characterization).
- Task 2: arbitrary-stage2 iff in loop_10 form plus vanish as
  the named strengthening; vanish NOT implied by exactness
  (kernel counterexample); prec-headed full assembly over
  concrete rfCode (loop_08 form). Remaining shape: per-oracle
  coincidence at stop inputs, and stage-2 codes whose trace
  must be checked across oracles (agreement form), not at one.
- No P=NP/P!=NP claim; no circuit lower bound. STOC retry
  skipped this run per task instruction (cycle 6 failed,
  loop_10 record); provenance unchanged.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 26-28):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: traced evaluator mirroring incl prec/rfind
recursion (spec/of_some/agree by fuel+code induction); per-input
characterization both directions; agreement transfer combining
traceC and code trace; prec selector backward assembly (false
and zero-count arms); index-parity characterization both
directions + encode instantiation; vanish backward/forward via
loop_10; vanish counterexample (concrete query code, flip-one-
index oracle, constNat/query evals at fixed fuel); rfCode full
assembly wrapper. Not closed: global iteration of
lazySel/indexSel dispatch over the full circuit recursion into
one coding function exact on all circuits; syntactic (list-
membership) form of vanish vs semantic agreement form
equivalence for arbitrary S (semantic form proved sufficient
for backward, refuted as consequence); rfind index stages with
nonzero index-stage queries.
