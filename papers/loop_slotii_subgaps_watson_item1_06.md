# WATSON loop item1_06 - coverage schema + weakest attainability axiom (conditional pump)

QUESTION: Is there one abstract cost-model schema covering all
clock regimes (per-code clocks, staged fuels, subclass
restriction) in which a generalized pump theorem proves the slot
empty, and what is the weakest attainability hypothesis it needs?
Effect terms: if attainability were derivable from
machine-grounding alone, the root endpoint (constraints valid +
coverage proved implies necessarily unfilled) would close here.
If it is an extra axiom, the endpoint is conditional and the
evasion instance of item1_07 is the deciding experiment.

DOMAIN CENSUS (per object, never averaged):
- D1 schema: actors clockU/clockB, predU/predB, one Qb; currency
  clock assignment generality; anchor `SchemaSlot` in
  `lean/CandidateCoverageShadow.lean`.
- D2 conditional pump: actors the breaking witness and the
  attainability witness; currency spectrum richness at one clock
  value; anchor `schema_pump_imp`, `schema_no_attainable`.
- D3 derivable regimes: actors input-only clocks and constant
  clocks; currency pump richness; anchor
  `attainable_of_input_clock`, `attainable_of_const_clock`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-05. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/SlotIIAtom.lean` TM clauses (built and read in item1_03-05):
  `tmCost` at per-pair fuel is the evaluator every regime shares.
  Prediction: one schema with two clock fields covers V1 (equal
  clocks), V2 (constant unequal clocks), V3 (predicates proper).
  Corroborated by construction in the shadow file.
- RUN 1607/1610/1617 lines (read item1_03): ONE Q and simultaneity
  are spec; staging/class restriction/clock splitting are
  SPEC-CHANGE. Prediction: the schema must keep ONE Qb in every
  instance and label simultaneity (A3) separately from
  attainability (A4). Corroborated by the schema field split.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- Schema kernel-checked: `lean/CandidateCoverageShadow.lean`
  EXIT=0, 0 sorryAx, standard trio only (exact command this loop).
- Conditional endpoint kernel-checked: `schema_pump_imp` and
  `schema_no_attainable` - every SchemaBarrier instance with
  Attainable (A4) is contradictory. A3 simultaneity is not needed
  for the contradiction proof (attainability already asserts the
  cross-clock spectrum richness); A3 remains the spec label that
  separates slot (ii) itself from its phase variants.
- Attainability DERIVES in two regimes (kernel):
  `attainable_of_input_clock` (one input-only clock, pump codes
  in U class at the same input, clock exceeds input) and
  `attainable_of_const_clock` (one constant clock >= 1, pump
  codes at input 0 in U class; this recovers the original
  simultaneous single-fuel impossibility as a corollary regime).
  Both derivations carry explicit pump-closure hypotheses on the
  U predicate; neither is free.
- Axiom ledger: A1 machine-grounding (tmU/tmB) MODELLING; A2 ONE
  Qb SPEC; A3 simultaneity SPEC constraint (phase forms drop it);
  A4 attainability EXTRA (status pending item1_07 evasion);
  A5 cheap f/bounded/nonconstant SPEC parts. Coverage claim: any
  tmCost-based model with per-pair clocks, staged clocks, or
  subclass predicates instantiates the schema by setting the
  fields accordingly (V1/V2/V3 of item1_03-05 are the witnesses
  argued on paper; formal embeddings are not in this file).
- Open for item1_07: evasion attack. Deciding experiment for A4:
  a machine-grounded SchemaBarrier instance with not Attainable.
Design/shadow only: no existence claimed, no P=NP or P!=NP claim,
no circuit lower bound.

Closures searched: schema field design, pump attainment at
general input (kernel `pump_tmCost_any_input`). Not searched this
loop: evasion instance (next loop), TM2-grade evaluators.
