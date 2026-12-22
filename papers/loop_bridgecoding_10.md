# Loop bridgecoding_10: general-branch rfind (arbitrary stage 2 over concrete rfCode) + routing by (cond value, cond query count)

DECIDES: (1) rfind-headed selectors with non-leaf branches:
exactness characterization for arbitrary stage-2 codings over
the concrete rfCode index stage, generalizing loop_06
rfindSelLeaf and loop_08 twoStageFull; prec-headed stage 2 as
corollary. (2) Routed codings where the route function sees
(cond value, cond query count), not value alone: exactness
condition and count-leak form.
HOURS: one stage-2 + one routing pass.
PRIOR CASE: loop_bridgecoding_09 (078a948f: choiceCode/
lazySelCode exact no-leak, PrecChain/routedGen arbitrary m',
HasLazyTrace_exactAt_iteC), loop_08 (twoStageFull progL prec
stage 2), loop_07 (twoStageRfSel_exact_iff_at arbitrary S
hypothesis-form, precStage2 obstructions), loop_06
(rfindSelLeaf, rfind_rfCode_eval, fIdxCode).
ANALOGUE: rfind stop-index semantics; prec-chain counting
(loop_09).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): remaining classes structural => ZOOM
traced-prefix/routing stratum (this loop).

QUESTION (effect terms): loop_08's full assembly used progL
prec stage 2 only, and loop_09 routing saw only the cond
value. (a) What is exactness for rfind two-stage selectors
with arbitrary stage-2 codings and general (non-leaf) branches
over the concrete index stage? (b) If routing may inspect the
cond query count as well as its value, what is the exactness
condition, and can count-routing leak where value-routing
does not?

DOMAIN CENSUS (actors: twoStageRfSel cc rfCode S with arbitrary
S; choiceCode X Y as stage 2; routedSelCode2 ct route B0 B1
with count-tracking ct and route functions A m' : Nat → Nat →
Nat on (cv, qc); PrecChain from loop_09; currency: queries at
sufficient fuel, pointwise ExactAt/ExactAtInput):

- Index stage: concrete `rfCode` (loop_06): from round 0 at
  `pair cv 0` returns `cv` with 0 queries (kernel
  `rfind_rfCode_eval`, no hypothesis left).
- Stage 2: arbitrary `S` (characterization), `choiceCode X Y`
  (exact dispatch for general branches, loop_09), or
  `.prec byc bcg` (obstruction corollaries).
- Count-routing: `ct` outputs `pair cv qc` spending exactly
  `qc` queries (hypothesis `hct`; inside one `comp` the count
  component is summed not passed, so a count-tracking code is
  the honest interface; existence of such `ct` for given cond
  codes is not claimed here). Route then maps
  `pair cv qc → pair (A cv qc) (m' cv qc)` query-freely
  (hypothesis `hroute`).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42: prec-headed stage-2 exactness
failure is underivable for that shape (counting), while
general-branch rfind exactness was unreachable-at-budget in
the progL-only search space and is reached by changing
stage 2, not the index stage. Fig 5 :65-66: `RoutedArmExactGen2`
with its `(cv, qc)` indexing is the sought shape bound before
the run; the count-leak inequality refutes routings per level.
Fig 6 :32: `choiceCode` as stage 2 improves the leaf-only
fIdx remap into dispatch over arbitrary branch codes.

## TASK 1 RESULT: arbitrary stage 2 over concrete rfCode (kernel)

Section 24 (new):

- `twoStageRfSel_rfCode_iff`: for arbitrary `S`, with `cc`
  cond-exact: the two-stage selector over the concrete
  `rfCode` index stage is lazy-exact at the `iteC` node iff
  `S` is exact at the stop index (`condbit`) for the chosen
  branch. Counts split as index-stage (0, beyond cond) +
  stage-2 at stop, on the nose in `ExactAt`.
- `twoStageRfSel_choice_exact`: stage 2 = `choiceCode X Y`:
  exact for general branches whenever `cc`, `X`, `Y` are
  exact at the point — rfindSelLeaf generalized from leaves
  (fIdx query-remap replaced by stop-index dispatch).
- `twoStageRfSel_rfCode_prec_imp` /
  `twoStageRfSel_rfCode_prec_imp_strong`: prec-headed stage 2
  corollaries over the concrete index stage (`2*qElse ≤ qThen`
  pointwise; `2*qElse + 1 ≤ qThen` two-oracle), i.e. loop_07
  precStage2 (loop_06 precSelGen at stage 2) restated with no
  rfind hypothesis remaining.

## TASK 2 RESULT: routing by (value, count) (kernel)

Section 25 (new):

- `routedGen2_exact_iff_at`: with count-tracking `ct`
  (hypothesis `hct`) and query-free route evaluation
  (hypothesis `hroute`), the count-routed selector is
  lazy-exact iff `RoutedArmExactGen2`: per cond value, the
  prec-chain at routed level `m' cv qc` with base input
  `A cv qc` returns the chosen branch bit and lazy count.
  No level hypothesis; both directions by factorization.
- `routedGen2_exact_imp_count` + `routedGen2_not_exact_of_count`:
  the count-leak form. Exactness on the then path forces
  `(m' 1 qc + 1) * qb ≤ qx` (`qb` = base count at `A 1 qc`,
  via `precChain_count`); if routing by count sends
  `(1, qc)` to a level whose base copies already exceed the
  lazy count (e.g. `qb = 1`, `qx = 1`, `m' 1 qc = 1` forces
  `2 ≤ 1`), the selector is NOT exact. So count-aware routing
  can leak where value-only routing at level 0 would not:
  the leak is exactly the `(m' + 1) * qb` multiplication,
  now indexed by the cond's own query count. Note the
  interface hypothesis is essential and stated: a route
  seeing `qc` requires a count-tracking subcode outputting
  `pair cv qc` at cost `qc`; no such `ct` is constructed
  here, and value-only routing (loop_09) needs none.

## WORLD: STOC 2026 retry (one cycle, loop_10)

- ACM DOI PDF `https://dl.acm.org/doi/pdf/10.1145/3798129.3800802`:
  fetch failed again (verbatim error: "Unable to fetch
  https://dl.acm.org/doi/pdf/10.1145/3798129.3800802").
- ECCC `https://eccc.weizmann.ac.il/report/2026/039/`: opened,
  again only the maintenance page: "Our website is temporarily
  unavailable" / "We are in the process of updating our web
  servers. This can take several hours."
Provenance unchanged: USER-SUPPLIED-VERBATIM (loops 02/06) +
Semantic Scholar abstract corroboration (loop_06, opened);
primary theorem text still not opened in-room. No upgrade.

## VERDICT

- Task 1: general-branch rfind characterized over the concrete
  index stage for arbitrary stage 2 (`twoStageRfSel_rfCode_iff`);
  unconditional exactness for choiceCode stage 2
  (`twoStageRfSel_choice_exact`); prec-headed stage 2
  obstruction restated hypothesis-free as corollaries.
- Task 2: count-routing characterized (`routedGen2_exact_iff_at`,
  hypotheses `hct`/`hroute` stated exactly) with leak form
  (`routedGen2_exact_imp_count`, `routedGen2_not_exact_of_count`):
  routing by query count leaks through `(m' cv qc + 1) * qb`.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 24-25):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: concrete rfCode instantiation of the
loop_07 iff (fuel-5 witness, cv ≤ 1); choice stage-2 dispatch
at stop index both arms; prec-headed corollaries pointwise +
strong; count-routed iff both directions (ct factorization,
count identification, qc-indexed route/prec alignment in
Fbig); count-leak inequality via precChain_count + base-count
uniqueness; STOC fetch cycle (ACM pdf, ECCC page). Not closed:
construction of an actual count-tracking `ct` code for a
given cond code (interface hypothesis stands); iterating
choice/lazySel dispatch over the full circuit recursion into
a global coding function (one-node statements only);
rfind index stages beyond rfCode stop-at-cv (searching
predicates with nonzero index-stage queries).
