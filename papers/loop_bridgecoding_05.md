# Loop bridgecoding_05: traced-prefix obstruction for named selector classes; prec-family leak decidable characterization

DECIDES: (1) the traced-prefix invariant attempt left open in
loop_03/04, for explicitly stated coding classes (prec-selector
and eager-pair), proved by query-count factorization through
subevaluations; (2) the prec-family leak generalized from the
loop_03 `leakCirc` witness to a pointwise node characterization
and an exact decidable syntactic test (`leakPossibleDec`).
HOURS: one characterization pass.
PRIOR CASE: loop_bridgecoding_04 (banked at 67b44a6b on top of
0af589f3 line: `lazyQ_eq_evalC_add_leak`, `leakQ_eq_zero_iff`,
`progL_exact_iff_leakZeroAt`, `leakQ_zero_not_imp_iteElseFree`,
section 12 prog image), loop_03 `progL_correct` /
`progL_leak_at_leakCirc`.
ANALOGUE: prec semantics of OEvalnQ (SlotIIAtom: base cf evaluated
in both arms, recursion at fuel-1 in the succ arm).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
All-codings obstruction NOT claimed; see class statement below.

QUESTION (effect terms): loop_04 characterized lazy exactness
for the one prec coding `progL` (`leakQ`/`leakZeroAt`) and left
open: does any oracle-independent coding of lazy `iteC` face the
same obstruction, and exactly which circuits leak under the prec
route? Formalize a traced-prefix invariant and a structural leak
condition, or refute/narrow them.

DOMAIN CENSUS (actors: lazy traced evaluator `traceC`, relevant
index lists `oracleIdx`/`inputIdx`, selector codings
`precSelCode`/`eagerSelCode` with arbitrary subcodes, `ExactAt`
pointwise exactness, decomposition lemmas `OEvalnQ_*_inv`,
decidable test `leakPossibleDec` over `allFuncs`; currency:
queries only, at sufficient fuel, pointwise in (O, acode)):

- `evalC` iteC is lazy; its traced indices are
  `traceC cond ++ traceC chosen-branch` (section 13).
- OCode is eager: pair/comp evaluate subcodes as written; prec
  evaluates its base code in both arms.

## TASK 1 RESULT: traced-prefix invariant, for two named coding classes (kernel)

Section 13 (infrastructure):

- `traceC O a c`: oracle indices queried by lazy evaluation, in
  order. `HasLazyTrace code`: successful evaluations unchanged
  under oracle changes agreeing on `traceC`.
- `evalC_trace_eq_of_agreeTrace`: the lazy evaluator itself has
  the traced-prefix property: agreement on the trace (and on
  `inputIdx`) fixes value and trace.
- `oracleIdx`/`inputIdx`: finite relevant-index lists;
  `evalC_eq_of_agreeIdx`, `lazyQ_eq_of_agreeIdx`,
  `leakQ_eq_of_agreeIdx`: all three accounts depend only on
  restrictions to these lists.

Section 14 (obstruction). Coding classes, stated explicitly:

- prec-selector class `precSelCode cc xc yc =
  .comp (.prec yc (.comp xc .zero)) (.pair .zero cc)`: the
  `progL` selector shape with ARBITRARY subcodes `cc xc yc`.
  Restrictions: prec base = else subcode (paid on both arms),
  prec step = then subcode at input 0 ignoring the base result.
- eager-pair class `eagerSelCode F cc xc yc =
  .comp F (.pair (.pair xc yc) cc)`: the `prog` selector shape
  with arbitrary subcodes and arbitrary combiner `F`.

`ExactAt code O acode c`: at sufficient fuel, code at input 0
returns the evalC value bit and lazy evalC query count of `c`.

Theorems (kernel, by the factorization lemmas
`OEvalnQ_comp_inv`, `OEvalnQ_pair_inv`, `OEvalnQ_zero_inv`,
`OEvalnQ_prec_zero_inv`, `OEvalnQ_prec_one_inv` — a successful
eager/prec evaluation's query count is the sum of its traced
subevaluations, the prec base present on both arms):

- `precSel_exact_imp`: if `cc`, `xc`, `yc` are each exact at
  `(O, acode)` for `cond`, `x`, `y`, and `precSelCode cc xc yc`
  is exact at `iteC cond x y`, then `(evalC cond).1 = false` or
  `(evalC y).2.1 = 0`. On the then path the total factors as
  `qcond + 2*qElse + qThen` against lazy `qcond + qThen`, so the
  unchosen else-branch's traced queries must vanish: the
  `leakZeroAt`-type node condition, for every coding in the
  class, not only `progL`.
- `eagerSel_exact_imp`: eager-pair exactness (arbitrary
  combiner) forces the unchosen branch's lazy queries to vanish
  on either path.
- `progL_iteC_eq_precSel` (rfl) + `precSel_not_exactAt_leakCirc`:
  the class obstruction at `leakCirc` (general-class form of
  loop_03's `progL_leak_at_leakCirc`).

NOT covered / not claimed: arbitrary-step prec selectors (step
reusing the base result can offset the base count in special
cases, so the counting obstruction fails there as stated);
`rfind'`-headed selectors; non-compositional codings;
codings exact only in value (not queries) or at frozen fuel.
The traced-prefix invariant for ALL oracle-independent codings
remains open; what is proved is the invariant in factorization
form for the two selector mechanisms (pair-eager, prec-base)
used by the prog/progL codings. The status is therefore:
obstruction PROVED for the named classes, OPEN in general —
not a refutation of clever unrelated codings.

## TASK 2 RESULT: prec-family leak generalization + decidable characterization (kernel)

Section 15:

- `leakQ_pos_iteC_iff` (pointwise node characterization):
  `0 < leakQ (iteC cond x y)` iff cond leaks, or cond true and
  (then leaks or `lazyQ y > 0`), or cond false and else leaks.
- `leakQ_pos_of_then_branch_query` /
  `exists_leakQ_pos_iteC_of_then`: cond true with
  `(evalC y).2.1 > 0` under the same `(O, a)` forces positive
  leak at the node, for arbitrary `cond x y` (prec-headed cf in
  the else branch is the loop_03 case).
- `precLeakFamily k := iteC (oracleLeaf 0) (oracleLeaf 1)
  (oracleLeaf k)`: `leakQ = 2` under the true oracle for every
  `k` (`precLeakFamily_leakQ`), passes the decidable test
  (`precLeakFamily_leakPossibleDec`).
- Decidable syntactic condition, exact: `leakPossibleDec c`
  finite-searches all oracle/assignment functions on
  `oracleIdx c`/`inputIdx c` (via `allFuncs`,
  `exists_mem_allFuncs_agree`); `leakPossibleDec_eq_true_iff`:
  it fires iff `∃ O a, 0 < leakQ O a c`, the dependence step
  being `leakQ_eq_of_agreeIdx`. The naive syntactic guesses
  fail: `unreachableElseCirc =
  iteC (andC (oracleLeaf 0) (notC (oracleLeaf 0))) constF
  (oracleLeaf 1)` has a queried else-branch and a queried cond
  but `leakQ = 0` everywhere, `leakPossibleDec = false`,
  `¬CanLeak` (cond never true); conversely constant-false cond
  needs no else-freeness (loop_04). Reachability couples cond
  value and branch queries through the same `(O, a)`, which is
  exactly what finite search over the relevant indices decides.
- `CanLeak` + `exists_leakQ_pos_iff_canLeak` +
  `leakPossibleDec_eq_true_iff_canLeak`: the structural
  recursive form (existentials kept inside each iteC clause).
- `canLeak_iteC_of_then_query`: packaged prec-headed criterion.

## VERDICT

- Task 1: traced-prefix invariant formalized (`traceC`,
  `HasLazyTrace`, agreement lemma for `evalC`) and proved in
  factorization form for the prec-selector and eager-pair
  coding classes (`precSel_exact_imp`, `eagerSel_exact_imp`):
  lazy exactness in either class forces the unchosen branch's
  traced queries to vanish at the node. Arbitrary codings
  (arbitrary-step prec, rfind-headed, non-compositional) are
  explicitly outside the proved class; the all-codings
  obstruction remains OPEN, narrowed to those remaining shapes.
- Task 2: prec-family leak generalized (`precLeakFamily`,
  `leakQ_pos_of_then_branch_query`), characterized pointwise
  (`leakQ_pos_iteC_iff`, `CanLeak`) and by an exact decidable
  finite-search test (`leakPossibleDec`, iff `∃ O a, leakQ > 0`);
  naive syntactic sufficient conditions refuted by
  `unreachableElseCirc`.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(HEAD 0af589f3 line): EXIT=0; #print axioms appended for all
new theorems (sections 13-15): standard trio
[propext, Classical.choice, Quot.sound] or subsets; 0 sorryAx.
Sister files read-only; only `lean/BridgeCodingShadow.lean`
(append) and this record changed by this loop.

Closures searched: traced lazy evaluator + agreement;
index-dependence for evalC/lazyQ/leakQ; subevaluation
factorization (comp/pair/prec) from successful evaluations;
prec-selector and eager-pair obstruction counting (with fuel
alignment by monotonicity); pointwise ite leak iff; finite
function enumeration on relevant indices + completeness;
unreachable-cond counterexample. Not closed: traced-prefix
obstruction for arbitrary-step prec / rfind-headed /
non-compositional codings (the remaining all-codings gap);
symmetric then-oracle-free prec coding (not formalized);
computable OCode-valued B0 coding (loop_04 closures stand).
