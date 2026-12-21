# WATSON loop item1_04 - V2 staged fuels retest (after item1_03, shadow EXIT=0)

QUESTION: Under staged fuels (universal at fuelU, breakRel at
fuelB, ONE Qb), which candidates pass all fields with
machine-computed costs, and what does the conditional pump say the
price of the pass is?
Effect terms: staging passes are cheap by construction (distinct
bits coordinates), so the real question is whether anyone mistakes
them for slot (ii). RUN 1617 already priced that mistake: staging
is a SPEC-CHANGE, SLOT-II-NOT-FILLED-BY-STAGING. This loop banks
the passes as toys and keeps the label load-bearing.

DOMAIN CENSUS (per variant, never averaged):
- D1 V2 conditional pump: actors fuelU, fuelB; currency their
  equality; anchor `v2_pump_imp`, `v2_zero_imp`.
- D2 V2 toy inhabitant: actors pumpCode 3 at fuelB 5; currency
  bits-coordinate separation 3 versus 5; anchor
  `engineeredStagedV2`.
- D3 candidate retest: actors each candidate false point; currency
  fresh fuelU against false bits values; anchor per-candidate
  pump attainment at fuelB.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline, loop 7 record
via `papers/watson_shape_exhibit_nature.md`) with Fig 6 :32 and
Fig 8 :40-42, as in item1_01/03. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `record/TETHER_VPVNP_TRANSFER_RECORD.md:24467` (RUN 1617 segment,
  read in item1_03 and relied on here): SLOT-II-NOT-FILLED-BY-STAGING.
  Prediction: every V2 pass is staging, not filling. Corroborates
  the SPEC-CHANGE label on all PASS-TOY verdicts below.
- `lean/CandidatePhaseShadow.lean` pump lemmas (kernel-checked
  this loop): pump attainment at any fuelB >= 1 under any oracle.
  Prediction: breakRel is free at fuelB once fuelU avoids the
  false bits values. Corroborated by `engineeredStagedV2`.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped, per variant):
- SIMULTANEOUS: unchanged (kernel fact stands).
- V1 natural clock: unchanged from item1_03.
- V2 staged: conditional pump kernel (`v2_pump_imp` needs
  fuelU=fuelB>=1; `v2_zero_imp` needs fuelU=0 for its kill).
  Toy inhabitant kernel-checked with machine-computed costs.
  C1 PASS-TOY, C2 PASS-TOY (bounded band only; unbounded still
  FAIL bounded violators), C3 PASS-TOY conditional on a numeral,
  C4 PASS-TOY, C5 PASS-TOY, C6 PASS-TOY, T3 PASS-TOY, T4 PASS-TOY;
  T1 FAIL. Every PASS is SPEC-CHANGE staging under RUN 1617 and
  fills nothing. Checker finite-table UNKNOWN unchanged; breakAlg
  uses the stipulated value-2 override, labelled toy.
Shadow: `lake env lean CandidatePhaseShadow.lean` EXIT=0, 0 sorryAx
(exact command, this loop). Design/shadow only: no existence
claimed, no P=NP or P!=NP claim, no circuit lower bound.

Closures searched: V2 form and pump attainment. Not searched this
loop: V3 subclass spectra, coverage schema (next loops).
