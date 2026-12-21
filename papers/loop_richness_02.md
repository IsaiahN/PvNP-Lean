# WATSON loop richness_02 - sharpness: R independent of spec axioms A1+A2+A3+A5

QUESTION: Is RichPad/RichSchema implied by the spec axioms
(field-level A1 machine-grounding tmU/tmB, A2 ONE Qb, A3
simultaneity, A5 cheap f / bounded violators / nonconstant
cost, as carried by any SchemaBarrier)? If a separating model
exists, R is an extra axiom and the endpoint of richness_01
is conditional exactly on R. If R follows, the endpoint is
unconditional and the evasion of item1_07 must fail R's
weaker padded form (it was only known to fail full
attainability).
Effect terms: independence prices R honestly (derived for the
classes of richness_01, extra in general); derivability would
kill every evasion clock at once.

DOMAIN CENSUS (per object, never averaged):
- D1 separating clock: actors clockSing (7 at branchPair, 8
  elsewhere) vs the padded-pump family; currency clock-value
  coverage; anchor `clockSing`, `padPair_pump3_ne_branch`,
  `evasion_not_richPad`.
- D2 separating schema: actors evasionBarrier, simultaneous
  with ¬RichSchema and ¬Attainable; currency spec-axiom
  independence; anchor `evasionBarrier` (replayed),
  `evasion_not_richSchema`, `rich_independent_of_spec`.
- D3 endpoint pairing: actors `schema_barrier_empty_of_rich`
  (spec + R empty) read against D2 (spec without R inhabited);
  currency the exact conditional status of the endpoint;
  anchor both theorems together.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_06. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/CandidateCoverageShadow.lean` evasion block (read in
  full): `clockSing`, `branch_empty_cost` (7,1),
  `branch_oracle_cost` (7,3), `evasionBarrier`,
  `evasion_not_attainable`. Prediction: since every padded
  pump for q' = 3 is pair-headed and branchCode is
  rfind'-headed, no padding k reaches clock value 7 through
  the pump family, so the evasion violates even the padded
  (weakest pump-form) R. Corroborated by construction:
  `padPair_pump3_ne_branch` (kernel decide on k = 0, constructor
  discrimination on k+1) and `evasion_not_richPad`.
- `papers/loop_slotii_subgaps_watson_item1_07.md` (read in
  full): A4 EXTRA verdict for full attainability; the same
  separating instance is the candidate for R-independence.
- `lean/SaturationShadow.lean` combined-clock gaps (read in
  full; cited, not reproved): independent corroboration that
  natural clocks satisfying every regularity one might add
  (monotonicity, polynomial bounds, combined dependence) still
  fail clock-grade attainability, hence fail the pump-form
  condition that would derive it. No gap named: the kernel
  separating model below is complete at schema grade.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- SHARPNESS PROVED (kernel): `rich_independent_of_spec`:
  there exists a SchemaBarrier S with Simultaneous S (A3),
  S a machine-grounded one-Qb instance with all A5 fields and
  the three barrier witness fields (A1 tmU/tmB, A2, A5 by
  construction of `evasionBarrier`, replayed from
  CandidateCoverageShadow with attribution), such that
  ¬RichSchema S and ¬Attainable S. Hence R is NOT implied by
  A1+A2+A3+A5. Clock-grade form: `evasion_not_richPad` says
  the same singling clock violates RichPad directly.
- Endpoint, final form: spec axioms + R implies the schema
  barrier empty (`schema_barrier_empty_of_rich`, richness_01);
  spec axioms alone do not (this record). R is independent of
  the spec axioms, with a kernel separating model, no
  weakening or gap needed. The evasion was extended from
  item1_07 exactly as tasked: the separating property is now
  stated against the padded-pump family (pair-headed vs
  rfind'-headed), not only against full attainability.
- Per-class R status, consolidated: DERIVED (R holds, kernel)
  for constant clocks >= 1 and witness input clocks
  (including x+2), via `richPad_const`, `richPad_inputPlus2`,
  `richPad_of_input_witness`, and schema-grade iff
  `richSchema_iff_richPad` for predU/predB = True classes.
  EXTRA/FALSE for the singling clock, size clock, natural
  clock and 2^size clock (kernel, this file), and for the
  remaining combined clocks of SaturationShadow (cited gaps).
  For predU-restricted classes outside the named ones, R's
  predU clause is an explicit extra hypothesis, exactly the
  residue of the old pump-closure assumptions, now isolated
  in one named condition.
- Build: `lake env lean RichnessShadow.lean` EXIT=0, 0
  sorryAx, standard trio, no native_decide. Design/shadow
  only: no filler existence claimed, no P=NP or P!=NP claim,
  no circuit lower bound.

REMAINING (named, not evaded): TM2-grade richness form
(popChainTM padding is the analogue; integration with the
TM2 attainability of CandidateAttainShadow class 3 is open);
consumed-clock (evalB2) richness form (sister
ConsumedCandidateShadow territory, untouched); whether any
independently motivated spec-adjacent regularity short of R
itself forces R for natural clocks (the item1_07 open
question, narrowed here to: any such regularity must imply
pump-form coverage or admit a singling-style evasion).

Closures searched: singling-clock separation against the
padded family, schema-grade independence package.
Not searched: TM2-grade and consumed-clock richness forms.
