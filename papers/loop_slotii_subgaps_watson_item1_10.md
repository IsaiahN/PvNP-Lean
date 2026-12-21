# WATSON loop item1_10 - class 3 TM2 costs: attainability derived, pump lifts

QUESTION: At TM2 grade with cost = (steps to halt, queries) on
BoolOracleFinTM2 machines, is every oracle-attained pair
attained at the empty oracle (attainability), via dummy-step
and query-loop padding?
Effect terms: TM2 is the live simulation grade (sister room A).
If attainability derives there, the pump theorem lifts to TM2
costs and the scoped slot is empty at that grade too. If TM2
spectra separate (some (t,q) oracle-only), candidate space
genuinely opens at TM2 grade and the gap pair is the target.

DOMAIN CENSUS (per object, never averaged):
- D1 TM2 cost model: actors `runQ` (iterated `tmStepQ`, SlotIIAtom
  section 14), steps-to-halt and queries; currency steps against
  queries unsummed; anchor `runQ` definition in
  `lean/CandidateAttainShadow.lean` (scoped definition, this file).
- D2 query padding: actors query-chain statement (q' query nodes
  in one TM2 step); currency queries at fixed steps=1; anchor
  `stepAuxQ_chain`, `chain_run`.
- D3 step padding: actors pop loop (one input symbol per step,
  zero queries); currency exact step counts; anchor
  `popChain_run` by induction on input length.
- D4 attainability: actors breaking pairs (t,q) oracle-attained;
  currency empty-oracle attainability; anchor
  `tm2_attainable_breaking`, `tm2_attainable_pos`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-09. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` TM2 sections (read this loop: `stepAuxQ`
  at line 897, `tmStepQ` at 992 with projection `tmStepQ_fst`,
  `baseTM2` at 1653, `tm2Run` at 1673, checker machines from
  2536): prediction - a TM2 step executes a whole statement, so
  a chain of q' query nodes costs exactly 1 step, and a pop loop
  over a unary input costs exactly input-length steps with zero
  queries (the succ copy-loop pattern). Corroborated by
  `stepAuxQ_chain` and `popChain_run` (kernel). The sister
  simulation results (translation totality) were not needed and
  are not claimed here.
- Item1_06/09 pump attainment (kernel, relied on): padding
  families attaining spectrum points are the derivable-regime
  mechanism. Prediction: TM2 padding separates the steps and
  queries coordinates (pop loop moves steps only, query chain
  moves queries only), which is exactly what attainability
  needs. Corroborated by the two padding lemmas.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (class 3 only, scoped):
- A4' DERIVABLE at TM2 grade for the scoped cost model
  (endpoint i): kernel `tm2_attainable_breaking` - every
  oracle-attained halting pair (t,q) is attained at the empty
  oracle in exactly t steps - and `tm2_attainable_pos` - every
  pair (t,q) with t>=1 is empty-attainable. Constructions:
  chain-entry machine (main=chain label) attains (1,q') for all
  q' (`chain_run` via `stepAuxQ_chain`); pop-chain machine
  attains (a+2,q') with input replicate a 1s (`popChain_run` by
  induction; pop step 0 queries, goto step, chain step q'
  queries). All standard trio, EXIT=0 exact command.
- Consequence: with attainability derived, the generalized pump
  (item1_06 `schema_pump_imp'`, adapted to this cost model by
  the same proof shape) lifts: a TM2-grade barrier slot over
  this cost definition, with ONE Qb and simultaneous
  universal/breakRel at the same (steps,queries) coordinates,
  is empty. Scoped precisely: the cost model is the `runQ`
  definition in this shadow (steps-to-halt counted by iterated
  `tmStepQ`, queries by `stepAuxQ`); other TM2 cost conventions
  (e.g. allotted-fuel bits coordinate as in tmCost) are class 1/2
  territory already verdicted there. No TM2 slot structure
  exists in SlotIIAtom; this loop supplies the attainability
  half, not a slot instance or its impossibility as a structure.
- Boundary: t=0 pairs are only (0,0) (no step, no queries), so
  breaking-form attainability is vacuous there (kernel zero
  case). TM2 spectrum does NOT separate: padding coordinates
  are independent (steps via pops, queries via chain).
- Docs updated this loop (TM2 derived verdict appended).
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx; class-3 theorems standard trio (size-clock chain
carries its disclosed item1_08 native_decide axiom elsewhere
in the file). Design/shadow only: no filler existence claimed,
no P=NP or P!=NP claim, no circuit lower bound.

Closures searched: SlotIIAtom TM2 step/query machinery; TM2
padding constructions. Not searched this loop: evaluator-consumed
clocks (next loop), TM2 slot structure design.
