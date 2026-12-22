# Loop bridgecoding_08: routed-coding characterization and full rfind assembly (leakZeroAt iff)

DECIDES: (1) routed codings (program choice by cond value via
index routing, generalizing loop_07 `routeP`): exact
characterization of lazy exactness per oracle, and the route
function traced-prefix condition; (2) rfind two-stage selectors
with arbitrary branch circuits: full assembly theorem reducing
exactness to the pointwise leak condition.
HOURS: one characterization pass.
PRIOR CASE: loop_bridgecoding_07 (d6399146: precSelGen arbitrary-step
obstruction, twoStageRfSel_exact_iff_at, precStage2 obstructions,
condExec, condRoute_counterexample), loop_06 (rfindSelLeaf exact
for leaf branches, OEvalnQ_rfind_first), loop_05 (factorization
inv lemmas), loop_04 (leakQ/leakZeroAt pointwise iff).
ANALOGUE: prec/rfind semantics of OEvalnQ (SlotIIAtom).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
All-codings obstruction NOT claimed; classes stated exactly.

QUESTION (effect terms): loop_07 left two gaps: (a) routed
codings (choice by cond value via a query-free route into prec
arms) had only the one-query counterexample `routeP`, no general
characterization; (b) two-stage rfind selectors with arbitrary
branch circuits reduced exactness to stage-2 exactness at the
stop index, but stage-2 exactness itself was not characterized
for progL-built stage 2. Close both with kernel iff theorems.

DOMAIN CENSUS (actors: routedSelCode cc route B0 B1 with route
functions A m' : Nat -> Nat, RoutedArmExact per-arm conditions,
twoStageRfSel cc rf S with S = precSelProgL (progL prec selector
on the stop index), leakZeroAt/leakQ from loop_04; currency:
queries at sufficient fuel, pointwise ExactAt/ExactAtInput):

- Routed selector shape: `.comp (.prec B0 B1) (.comp route
  (.pair .zero cc))`: cond evaluated once by cc, route maps
  `pair 0 cv` to `pair (A cv) (m' cv)` query-freely (hypothesis
  form), prec arms B0 (base, always paid) and B1 (step).
  Hypothesis `hm'`: route flag `m' k <= 1` for `k <= 1`
  (routing to higher prec levels is a different class, not
  covered).
- Two-stage shape: loop_07 `twoStageRfSel cc rf S` with
  `S = precSelProgL acode x y` (prec-headed progL selector on
  the stop index, step `.comp (progL acode x) .zero`).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: `RoutedArmExact` and `leakZeroAt`
are the sought shapes bound as ordinary terms before the runs;
exactness becomes kernel-refusable per arm. Fig 8 :40-42:
routed exactness failing when the route sends the then-path to
the prec step arm with a costly base is underivable for that
routing (factorization proves the base paid twice); when the
route sends each path to its own arm with exact arm counts it
was merely unreachable-at-budget in the progL search space.
Fig 6 :32: precSelProgL is the improved two-stage instrument
over the leaf-only remap stage.

## TASK 1 RESULT: routed characterization (kernel)

Section 20 (new):

- `routedSel_exact_iff_at` (per oracle): with cc cond-exact and
  a query-free route evaluation
  `route (pair 0 cv) = some (pair (A cv) (m' cv), 0)` at
  sufficient fuel, and `m' k <= 1` for `k <= 1`:
  routedSelCode is lazy-exact at the iteC node iff
  `RoutedArmExact A m' B0 B1 O acode cond x y`, i.e. per cond
  value: either the route flag selects the base arm exactly
  (`m' cv = 0` on the false path with B0 exact for y at `A 0`;
  `m' 1 = 0` with B0 exact for x at `A 1` on the true path), or
  the step arm with the counting equation
  `2*qb + qz = qChosen` (base paid twice, step pays the rest).
  Both directions by factorization (comp/pair/prec inv lemmas +
  monotonicity).
- `routedSel_route_independent`: traced-prefix condition on the
  route function in kernel form: equal cond values give equal
  route results (same `pair (A cv) (m' cv)`, zero queries),
  whatever unchosen-branch answers are — the route output
  depends only on the cond value already queried by cc, never
  on unchosen-branch oracle answers.
- Avoidance reading: unchosen-branch queries are avoided
  entirely exactly on the base-arm routes (`m' cv = 0` with B0
  exact for the chosen branch): the step arm is not evaluated.
  On step-arm routes the base B0 is paid twice (direct +
  recursion), so exactness needs the step to absorb exactly
  `qChosen - 2*qb` queries (the same counting boundary as
  loop_07 precSelGen, now with routing freedom in `A`).

## TASK 2 RESULT: full rfind assembly iff leakZeroAt (kernel)

Section 21 (new):

- `precSelProgL_eval00`: stage-2 exact at input 0 for y iff
  `leakZeroAt y` (prec zero arm = progL y at 0; loop_04 iff).
- `precSelProgL_eval11`: exact at input 1 for x iff
  `leakZeroAt x ∧ lazyQ y = 0` (prec one arm: progL y paid
  twice, progL x once via zero-reset step; counting + loop_04
  characterization `lazyQ = evalC + leakQ`).
- `twoStageFull_exact_iff_leakZeroAt`: with cond code
  `progL acode cond` (exact at the oracle), an index-stage rfind
  returning `(condbit, 0)`, and stage 2 `precSelProgL`, the full
  two-stage selector is lazy-exact at the iteC node iff
  `leakZeroAt` of the whole iteC circuit. I.e. the progL
  pointwise characterization transports through the rfind index
  stage with no additional leak beyond progL's own; the rfind
  stage itself (loop_06 rfCode shape, hypothesis form here)
  contributes zero queries and no branch evaluation.

## WORLD: STOC 2026 retry (one cycle, loop_08)

- ACM DOI PDF `https://dl.acm.org/doi/pdf/10.1145/3798129.3800802`:
  fetch failed again ("Unable to fetch").
- ECCC `https://eccc.weizmann.ac.il/report/2026/039/`: opened,
  again only the maintenance page: "Our website is temporarily
  unavailable" / "We are in the process of updating our web
  servers. This can take several hours."
Provenance unchanged: USER-SUPPLIED-VERBATIM (loops 02/06) +
Semantic Scholar abstract corroboration (loop_06, opened);
primary theorem text still not opened in-room. No upgrade.

## VERDICT

- Task 1: routed codings characterized (kernel iff per oracle):
  exact iff per-arm routed conditions hold (base-arm exactness
  or step-arm counting equation), route independence traced
  (result determined by cond value alone, zero queries).
  Routing to prec levels `m' >= 2` is outside the stated class
  hypothesis (`m' k <= 1`); no all-codings obstruction claimed.
- Task 2: full assembly iff leakZeroAt (kernel): two-stage
  rfind with progL prec stage-2 is lazy-exact exactly on the
  progL leakZeroAt fragment; no additional leak from the rfind
  index stage.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 20-21):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: routed factorization both directions (base/step
arms, m' cases, fuel alignment); route independence; progL stage-2
eval at both stop indices (zero/one arms, counting + dependence
via lazyQ characterization); full assembly reduction to leakZeroAt;
STOC fetch cycle (ACM pdf, ECCC page). Not closed: routing to prec
levels >= 2 (level-dependent step equations); arbitrary stage-2
conditionals beyond prec-headed (loop_07 boundary stands);
computable OCode-valued B0 coding (loop_04 closures stand).
