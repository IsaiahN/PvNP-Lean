# WATSON loop item1_03 - scoping amendment + V1 per-code clock retest (after 4914e1c2, shadow EXIT=0)

QUESTION: With simultaneity scoped as RUN 1607 spec and the single
global fuel scoped as our modelling choice, what survives under the
V1 per-code clock form, and what exactly does the pump need there?
Effect terms: if V1 natural clock admits a spectrum gap, effort goes
to the completeness lemma and checker. If prec pumping closes the
gaps, every per-code-clock candidate must be re-priced against two
pump mechanisms (pair trees and prec recursion), not one.

DOMAIN CENSUS (per variant, never averaged):
- D1 scoping: actors the RUN 1607/1610/1617 lines and the fuel
  field; currency spec versus modelling; anchor
  `record/TETHER_VPVNP_TRANSFER_RECORD.md:24457,24460,24467`
  (read this loop by line search and excerpt).
- D2 V1 conditional pump: actors clock values on pump family and
  breaking code; currency clock constancy; anchor `v1_pump_imp`.
- D3 V1 natural-clock spectra: actors generated code tables,
  replica evaluator `evalB`; currency query counts at fixed clock;
  anchor `spec_clock2_C5`, `spec_clock3_C1`, `spec_clock4_C2`,
  `spec_clock5_prec_pump`.
- D4 V1 engineered clock toy: actors `branchCode`, singled-out
  clock 7; currency stipulation versus computation; anchor
  `engineeredClockBarrierV1`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline, loop 7 record
via `papers/watson_shape_exhibit_nature.md`) with Fig 6 :32 and
Fig 8 :40-42, as in item1_01/02. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `record/TETHER_VPVNP_TRANSFER_RECORD.md` lines 24457/24460/24467
  (located and read this loop): RUN 1607 conjunction, RUN 1610 ONE Q,
  RUN 1617 SLOT-II-NOT-FILLED-BY-STAGING. Prediction: phase forms
  must be labelled SPEC-CHANGE. Corroborates the scoping amendment;
  the lines decide, this record corroborates.
- `lean/SlotIIAtom.lean` at HEAD (simultaneous form unchanged in
  the relevant definitions; built this loop): `tmCost` and
  `OEvalnQ` clauses used by `evalB_eq_OEvalnQ`. Prediction from the
  clauses: prec recursion executes small codes repeatedly, so a
  prec pump should exist inside small clock classes. Corroborated
  by `spec_clock5_prec_pump`.
- Kernel `decide` limits observed this loop: `decide` over `tmCost`
  (well-founded `OEvalnQ`) gets stuck; the replica `evalB` decides
  at clocks 2-5 but clock 6 failed to reduce. Compiled `#eval`
  evidence at clock 6 is recorded as compiled only, never kernel.

VERDICT (scoped, per variant):
- SIMULTANEOUS single-fuel: unchanged. `no_tmBarrierSlot` stands;
  C1-C5 kills stand. The fuel pinning is now explicitly labelled
  our modelling choice.
- V1 conditional pump: kernel `v1_pump_imp`. Impossibility needs
  clock constancy on pump family + breaking code at a value >= 1;
  `v1_zero_imp` covers clock 0. Both hypotheses are exactly what
  the engineered clock violates.
- V1 natural clock (size+input+1): C1 (3,2) UNKNOWN (kernel gap
  over generated table, completeness lemma named); C2 FAIL kernel
  ((4,2) empty-attainable); C3 UNKNOWN (q* unfixed; FAIL if q*=3);
  C4 UNKNOWN (clock-6 kernel decide stuck, compiled evidence only);
  C5 FAIL kernel (unattainable all masks); T1 FAIL kernel; T4 FAIL
  on paper (zero code attains (clock,0)); T3 UNKNOWN (pair pump
  blocked, prec pump active at clock 5).
- C6 branching: FAIL at natural clock ((5,3) empty via prec pump;
  branchCode itself exhausts fuel at m=2 level). PASS as engineered
  clock toy at clock 7 point (7,3): machine-computed costs,
  stipulated clock and Qb, labelled TOY, SPEC-CHANGE.
- Docs amendment needed: `docs/slot_ii_atom.html` gap list should
  scope `TMBarrierSlot` emptiness to the single-fuel modelling
  choice and label phase variants SPEC-CHANGE per RUN 1617. Not
  edited here (sister room owns docs); recorded in
  `papers/candidates_item1/candidates.md` scoping section.
Shadow: `lake env lean CandidatePhaseShadow.lean` EXIT=0, 0 sorryAx
(this loop; during development the sim room's live SlotIIAtom edits
twice removed the olean, and checks ran against a HEAD-built olean
in temp; final exact-command check EXIT=0 recorded in ledger).
Design/shadow only: no existence claimed, no P=NP or P!=NP claim,
no circuit lower bound. Phase forms are SPEC-CHANGE relative to
RUN 1607/1617 where they split simultaneity.

Closures searched: RUN lines 24457/24460/24467; SlotIIAtom TM
clauses; generated spectra clocks 2-6. Not searched this loop:
V2, V3, TM2-grade spectra (sister room A territory, named only).
