# WATSON loop tm2slot_01 - evalB2 projection lemma + TM2-grade slot structure

QUESTION: (a) What is the exact relation between the class-4
consumed-step evaluator `evalB2` (CandidateAttainShadow) and
SlotIIAtom's `tmCost`/`OEvalnQ`: does the projection hold exactly,
or does allotment-versus-consumed accounting diverge it?
(b) At TM2 grade, with cost = (steps-to-halt under clocked `runQ`
execution, queries by `stepAuxQ`), is a barrier slot over all
`BoolOracleFinTM2` machines and inputs empty by the class-3 pump,
once non-halting cost is defined for every machine?
Effect terms: (a) closes the coverage hole named in item1_11
(the projection lemma was explicitly not proved there): if the
queries projection is exact, class-4 spectra and `tmCost` spectra
share one coordinate and differ only in the bits coordinate, which
is exactly what a consumed clock changes. (b) is the TM2-grade
slot the item1_10 record named as the missing next step: TM2
attainability was derived there for the scoped cost model, but no
TM2 slot structure existed to state impossibility against.

DOMAIN CENSUS (per object, never averaged):
- D1 projection: actors `evalB2` (budget/fuel structural replica
  counting consumed steps), `evalB`, `OEvalnQ`; currency
  (value, queries) against consumed steps; anchor
  `evalB2_proj_evalB`, `evalB2_proj_OEvalnQ` in
  `lean/TM2SlotShadow.lean` (this loop, kernel).
- D2 bits divergence: actors `costB2` (this loop) and the class-4
  `costFun`/`clockFun`; currency allotted fuel `F` against consumed
  count `cons`; anchor `evalB2_some_projection`,
  `evalB2_none_projection`, `costFun_eq_tmCost_snd`,
  `consumed_gt_fuel_witness`, `loopPair_divergence`.
- D3 TM2 cost conventions: actors scoped `runQ` (replayed from
  CandidateAttainShadow class 3), `tm2Cost` cap sentinel (this
  loop), `tm2CostH` halt-only sentinel (this loop, via
  `tm2CostH_exists` choice spec); currency steps-to-halt against
  queries, both total on all machines; anchor `tm2Cost_steps_pos`,
  `tm2Cost_zero_cap`, `runQ_halt_stable`,
  `runQ_halts_unique_data`.
- D4 pump at TM2 grade: actors `popChainTM` pop loop and
  `chainStmt` query chain (replayed), plus `loopTM` goto-self
  (this loop); currency empty-oracle attainability of any
  `(t, q)` with `t >= 1`, and of `(0, 0)`; anchor
  `tm2_attainable_pos` (replay), `loopTM_not_halting`,
  `no_tm2BarrierSlot2`, `no_tm2BarrierSlot2H`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else."
Triangulation: Fig 5 :65-66 (the sought shape, TM2 slot plus
non-halting convention, written as an ordinary bound structure
before the verdict) with Fig 6 :32 (the class-3 pump instrument
improved, not rebuilt: replayed with attribution, extended by
halt-stability) and Fig 8 :40-42 (the two conventions tested
separately: cap sentinel and halt-only sentinel are different
facts and issued different sub-proofs). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` sections 10-14 and 35 (read this loop):
  `tmCost`/`OEvalnQ` definitions (section 11), `TMBarrierSlot`
  fields (section 12), `TM2ClockedIn` and the FormalPapers TM2
  bridge (section 13), `stepAuxQ`/`tmStepQ` with projections
  (section 14), `fin2EquivBool` (section 16 area), and
  `no_tmBarrierSlot` with its scoped header (section 35).
  Prediction: `tmCost` bits is the allotted fuel by definition, so
  any consumed evaluator diverges there and only there.
  Corroborated by D1/D2 (kernel).
- `lean/CandidateAttainShadow.lean` class 3 and class 4 (read
  this loop): the scoped `runQ` model over `stepAuxQ`, the
  pop/chain padding machines (`tm2_attainable_pos`), `evalB2`
  with `fuelOf`/`budgetOf`/`clockFun`/`costFun`, and the named
  unproved projection lemma. Prediction: replaying those
  definitions verbatim in the new shadow file keeps every
  replayed lemma at the standard trio and lets the projection
  and slot theorems reuse them without editing the sister file.
  Corroborated (this file compiles standalone against
  SlotIIAtom, EXIT=0).
- FormalPapers TM2 API (opened this loop only through
  SlotIIAtom's bridge and one `#print` of
  `Turing.BoolOracleFinTM2.initList` via a scratch file, deleted
  after use): `BoolOracleFinTM2` machines with `initList` input
  stacks, `stepAux` statement execution, and the `stepAuxQ`
  instrumented mirror in SlotIIAtom `tmStepQ_fst`. No other
  FormalPapers results were relied on.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped to the stated evaluators and cost conventions):
- Task A, projection HOLDS on (value, queries), DIVERGES on bits,
  with exact correction term: `evalB2_proj_evalB` (kernel,
  induction on budget, clause by clause) says the
  (value, queries) projection of `evalB2` equals `evalB`, hence
  under matched budget `F + codeSize c <= B` equals `OEvalnQ O F c x`
  (`evalB2_proj_OEvalnQ`). Consequences, all kernel standard trio:
  `(costB2 O F c x).2 = (tmCost O F c x).2` for every oracle
  including the empty one (`costB2_snd_eq_tmCost_snd`,
  `costFun_empty_projection`); in the some case
  `tmCost O F c x = (F, q)` while `costB2 = (cons, q)`, equal iff
  `cons = F` (`evalB2_some_projection`); in the none case
  `(F, 0)` against full budget (`evalB2_none_projection`).
  The class-4 cost is exactly the `tmCost` actions coordinate
  with the bits coordinate replaced by the empty-oracle consumed
  clock: `costFun O p = (clockFun p, (tmCost O (fuelOf p) p.1 p.2).2)`
  (`costFun_eq_tmCost_snd`). The naive consumed-bounded-by-fuel
  form is FALSE in general: `.pair .query .query` at allotment 1
  consumes 3 (`consumed_gt_fuel_witness`, kernel decide).
  At the class-4 loop pair the divergence is 4 consumed against
  256 allotted with identical empty-oracle queries
  (`loopPair_divergence`, kernel). The item1_11 coverage hole is
  closed at exactly this seam: schema `tmU`/`tmB` identify bits
  with allotted fuel, so consumed clocks are the schema with the
  bits coordinate corrected, nothing more.
- Task B, TM2 slot EMPTY under both tested conventions (the
  structure is INVENTED, R2 repair; theorems kernel-checked):
  `TM2BarrierSlot2` mirrors `TMBarrierSlot` over
  `Alg2 = (machine, input stack)` with `tm_consistent` to the
  cap-sentinel `tm2Cost` (non-halting within cap costs
  `(fuel, queries-so-far)`, total and computable), ONE `Qb`,
  universal proof at the empty oracle over ALL machines and
  inputs, cheap `f`, `cost_nonconstant` at empty, `breakRel`,
  `breakAlg`, `boundedViolators`. `costA_bool` is dropped with
  note: the TM2 Boolean oracle is `List Bool -> Bool`, not
  `Alg2 -> Bool`, so the `TMBarrierSlot` field has no literal
  analogue; `algCost` remains a stipulated behavior function as
  in `TMCodeSlot`. `no_tm2BarrierSlot2`: fuel 0 contradicts
  `cost_nonconstant`; fuel `k+1` collides universal with break
  at the breaking pair, attained at the empty oracle by the
  replayed pump (`tm2_attainable_pos`, `t >= 1` by
  `tm2Cost_steps_pos`, `t <= fuel` by `tm2Cost_steps_le`, lifted
  across the cap by `runQ_halt_stable`).
  `TM2BarrierSlot2H` repeats the mirror with the halt-only
  sentinel `(0, 0)` for never-halting machines (total via the
  `tm2CostH_exists` choice spec, pinned by
  `runQ_halts_unique_data`): a halting break is pump-attained
  (`TM2HaltsAt_pos`), a non-halting break costs `(0, 0)`,
  attained at the empty oracle by `loopTM`
  (`loopTM_not_halting`). `no_tm2BarrierSlot2H`. No spectrum
  gap opens at either convention; the non-halting choice point
  that looked load-bearing is discharged in both forms.
- Scope limits, named: cost is the scoped `runQ`/`stepAuxQ`
  model (whole-statement steps) replayed from class 3; other
  TM2 cost conventions (for example per-transition-step clocks
  in the FormalPapers `OOracleTM2` iteration, or exhaustion
  sentinels distinguishing `(0, q-so-far)`) are not claimed.
  The impossibility is about these two invented structures,
  not slot (ii) in general, and no filler existence is claimed.
  Task A budgets are the stated replay budgets
  (`F + codeSize c + 1` and class-4 `budgetOf`).
Shadow: `lake env lean TM2SlotShadow.lean` EXIT=0, 0 sorryAx;
every headline theorem standard trio (propext, Classical.choice,
Quot.sound), per-theorem `#print axioms` in file. Sister files
(`CandidateAttainShadow.lean`, `FiniteTableCheckerShadow.lean`,
`SlotIIAtom.lean`) untouched; machinery replayed with
attribution. Design/shadow only: structure INVENTED (R2 repair),
theorems kernel-checked, no filler/existence claim, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: evalB2-to-evalB-to-OEvalnQ projection by
budget induction; both TM2 non-halting conventions by pump
transfer plus loop machine. Not searched this loop: Algebraic
`stepAux` variant for a literal TM2 `costA_bool`; TM2-grade
consumed-step clocks (steps taken as bits without cap, the
convention-1 limit); simulation between `OEvalnQ` and TM2 `runQ`.
