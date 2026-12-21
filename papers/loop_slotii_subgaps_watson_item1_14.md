# WATSON loop item1_14 - clock-3 completeness: C1 gap genuine at natural clock

QUESTION: Was the item1_03 clock-3 gap (3,2) an artifact of the
generated table, or does every code/input at natural clock
size+input+1=3 enumerate into the table, making the gap genuine
over all codes?
Effect terms: completeness converts C1 at V1-natural from UNKNOWN
(table artifact possible) to a verdict: either attainability
holds at clock 3 (pump kills C1 there) or the gap point (3,2)
is a genuine separation and C1 becomes a kernel evasion
candidate at the natural clock.

DOMAIN CENSUS (per object, never averaged):
- D1 completeness: actors codesUpTo monotonicity size<=2 into
  size<=2 table; currency enumeration coverage; anchor
  `mem_codesUpTo_self` (item1_08) + `mem_codesUpTo2_of_size_le`.
- D2 clock-3 spectrum: actors codes size<=2 at determined input
  2-size; currency attainable costs at clock 3; anchor
  `clock3Costs`, `clock3_complete`, `clock3_gap` (kernel decide,
  small table).
- D3 C1 evasion: actors witness rfind'(query) at input 0, mask
  oracle; currency (3,2) oracle-only; anchor
  `clock3_witness_oracle`, `clock3EvasionBarrier`,
  `clock3_not_attainable`.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Triangulation: Fig 5 :65-66 (ordinary term discipline) with
Fig 6 :32 and Fig 8 :40-42, as in item1_03-13. TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `papers/loop_slotii_subgaps_watson_item1_03.md` (read item1_03
  record this loop): C1 UNKNOWN pending size<=2 completeness
  lemma, named deciding lemma. Prediction: item1_08 completeness
  (`mem_codesUpTo_self`, proved for the size-clock evasion)
  discharges it after a monotonicity step. Corroborated by
  `mem_codesUpTo2_of_size_le` + `clock3_complete` (kernel).
- `lean/CandidateAttainShadow.lean` loop item1_08 completeness
  section (relied on): generation completeness for exact sizes.
  Prediction: clock-3 table (10 codes, determined inputs) is
  kernel-decidable, unlike size-4 tables. Corroborated:
  `clock3_gap` by kernel decide, standard trio.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (clock-3 natural spectrum only, scoped):
- Completeness PROVED (kernel trio): every code/input with
  size+input+1=3 has its empty-oracle tmCost in the generated
  clock-3 table (`clock3_complete` via `mem_codesUpTo_self`
  plus size<=2 monotonicity `mem_codesUpTo2_of_size_le`).
- Gap GENUINE: (3,2) is oracle-attained (witness
  rfind'(query), mask testBit 1, kernel decide) and
  empty-unattainable over ALL codes at clock 3 (kernel decide
  over the now-complete table). Attainability A4 fails at
  (3,2) under the natural clock size+input+1.
- C1 re-verdict at V1-natural-clock-3: PASS-TOY fields,
  kernel-checked evasion instance `clock3EvasionBarrier`
  (machine-computed costs tmCost at natural clock, ONE Qb false
  at (1,0),(3,2), simultaneous clocks/preds) with
  `clock3_not_attainable`. This upgrades item1_03 UNKNOWN to a
  genuine gap point (3,2) - evasion candidate, toy-labelled
  (Qb/algCost override stipulated; clock is the natural
  size+input+1, not engineered). It does not fill slot (ii):
  V1 natural clock is still a SPEC-CHANGE from simultaneous
  single-fuel, and C1 at SIM/V2/V3 verdicts are unchanged.
- Docs and ledger updated this loop (C1 V1 cell upgraded).
Shadow: `lake env lean CandidateAttainShadow.lean` EXIT=0,
0 sorryAx; clock-3 theorems standard trio (item1_08/13 native
chunks elsewhere in file carry their disclosed axiom).
Design/shadow only: no filler existence claimed, no P=NP or
P!=NP claim, no circuit lower bound.

Closures searched: clock-3 completeness and spectrum.
Not searched this loop: clock>=4 natural spectra (prec pump at
clock 5 already kernel in item1_03), checker for qB3.
