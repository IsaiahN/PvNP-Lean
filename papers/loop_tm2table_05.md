# WATSON loop tm2table_05 - TASK 3 concrete TM2 instantiation for QbBridge

QUESTION: With `lean/BridgeInstShadow.lean` landed
(4e7aef7b/4e79603a), does its concrete `QbBridge` have a
finite false set so the queued corollary
`tm2ConstructivePoly_of_finiteFalseSet` (loop_tm2table_04)
instantiates it at TM2 grade, and at what bound?
Effect terms: if the false set is finite and syntactic, the
bridge candidate's Qb function gains a TM2 checker at
`p = X + 1` with no new machine proof. If it were
rule-based or infinite, the exact agreement gap would be
named instead and no instantiation claimed.

DOMAIN CENSUS (per object, never averaged):
- D1 concrete Qb: actor `QbBridge` in BridgeInstShadow
  (read-only this loop): `fun c => !(c = (0,1) || c = (3,6))`,
  false exactly on `{(0,1),(3,6)}`; replayed verbatim as
  `qBBridgeReplay` here; currency syntactic finite false set.
- D2 agreement: actor `qBBridgeReplay_agree` (this loop),
  `forall c, qBBridgeReplay c = true iff c notin
  [(0,1),(3,6)]`, by finite case split (kernel simp on the
  replayed def, which is in Bool-not form, not if-form).
- D3 carrier + instantiation: actors `slotBridgeQb`
  (falsePairSlot carrier, f = (0,1), mirroring
  `bridgeOracleSlot`'s Qb and f in BridgeInstShadow),
  `tm2ConstructivePoly_slotBridgeQb` and general form
  `tm2ConstructivePoly_of_qBBridge` (this loop), via
  `tm2ConstructivePoly_of_finiteFalseSet`; currency
  polynomial `X + 1`, exact steps `a + b + 2` on unary input
  length `a + b + 1` (from `tmTable_run`).
- D4 sister shapes checked: `FiniteTableCheckerShadow`
  queued-instantiation note (fintable_03 section: exact
  landing work named there, falsePairSlot pattern of
  fintable_02) still present at read time; the sister
  fintable_04 concrete carrier had NOT landed at read time
  this loop, so the carrier here mirrors the shared
  falsePairSlot shape (identical in fintable_02/03 and
  loop_tm2table_02). `bridgeCandidate` in
  BridgeCandidateShadow (CircBetaBarrierSlot, Qb := circQb,
  f := (0,1)) read by grep for the boundary statement only.

TETHER (primary, verbatim canonical text):
- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else."
Triangulation: Fig 8 :40-42 (the loop_tm2table_04 block was
unreachable-at-budget only: the bridge file had not landed;
now landed, the queued term closes with no new search) with
Fig 6 :32 (the reject-table instrument improved once more,
by instantiation rather than by construction) and Fig 5
:65-66 (the concrete false set written as an ordinary List
term `[(0,1),(3,6)]` bound to the replayed Qb). TRIANGULATED.

WORLD (secondary, only sources actually opened this loop):
- `lean/BridgeInstShadow.lean` (read-only): `QbBridge` def
  and doc (false exactly at (0,1) and (3,6)),
  `bridgeOracleSlot` fields (Qb := QbBridge, f := (0,1),
  universalProof := universalBridge). Prediction: finite
  syntactic false set, agreement by finite case split.
  Corroborated; the Bool-not spelling (not if-form) needed
  only the same simp case split shape.
- `lean/FiniteTableCheckerShadow.lean` queued section and
  `papers/loop_fintable_03.md` shape (read this loop):
  sister OCode queued interface names the same landing work
  (read concrete Qb, falsePairSlot carrier, kernel
  agreement). Prediction: TM2 instantiation mirrors it
  term-for-term at its own grade/bound. Corroborated;
  sister fintable_04 itself not landed at read time.
- `lean/BridgeCandidateShadow.lean` (grep read): 
  `bridgeCandidate : CircBetaBarrierSlot`, Qb := circQb,
  f := (0,1). Prediction for the boundary: sister object is
  a barrier-slot over circuit evaluation, distinct type
  from this file's SlotData carrier. Corroborated.
- `lean/TM2TableShadow.lean` loop_tm2table_04 corollary
  (own file): queued interface hypothesis shape.
  Prediction: one application closes the instantiation.
  Corroborated by D3.
- Sources not opened this loop: NOT FOUND here, never ABSENT.

VERDICT (scoped):
- D1/D2 PASS kernel: `QbBridge` false set is the finite
  syntactic `{(0,1),(3,6)}`; replay agreement proved kernel
  side (`[propext]` only).
- D3 PASS kernel: `tm2ConstructivePoly_slotBridgeQb :
  TM2ConstructivePoly slotBridgeQb` at `p = X + 1`, steps
  `a + b + 2`; general form `tm2ConstructivePoly_of_qBBridge`
  for any slot agreeing with nonmembership in
  `[(0,1),(3,6)]` everywhere.
- Boundary (checker ≠ candidate completeness): this loop
  checks the QbBridge FUNCTION in a carrier SlotData. It
  does not import or assert `bridgeOracleSlot` /
  `universalBridge` (BridgeInstShadow) or `bridgeCandidate`
  (BridgeCandidateShadow) completeness, clock, or cost
  fields; those are sister objects with their own extended
  spec statuses, cited by name only. No filler claim beyond
  those sister statuses, no P=NP or P!=NP claim, no circuit
  lower bound.
- Verification: `lake build SlotIIAtom` EXIT=0 (SlotIIAtom
  unmodified in git status this loop; built current tree),
  then `lake env lean TM2TableShadow.lean` EXIT=0, 0
  sorryAx, no native_decide, no `Lean.ofReduceBool`;
  agreement and carrier print `[propext]`, both checker
  theorems print the standard trio.

Remaining: none for TASK 3 TM2 half. Sister fintable_04
(OCode half) coordination is by shared carrier shape only;
bytes of the two instantiations are independent.
