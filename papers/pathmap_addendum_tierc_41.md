# Pathmap addendum — Tier C tierc-41 (`FrontierTierC41`)

Room: `frontier_tierc_41` (SETTLEMENT / GENERATIVE, single remaining bridge condition `MissingUnarySharpBridge40`, Tier C, grounded). Landing: `lean/FrontierTierC41.lean` (16,072 bytes, 344 lines, namespace `FrontierTierC.TierC41`, importing `FrontierTierC40` only). Full record: `papers/loop_frontier_tierc_41.md`. Build: 3/3 compile attempts under the fixed 180 s cap, 0 timeouts, 0 `lean` PIDs left; **EXIT=0** on attempt 3, 0 errors/warnings, all 14 `#print axioms` items trio-only, 0 `sorryAx`. No sliderule widened, no refusal booked.

Change to the Tier C map (no route re-opened, no sliderule widened, no new sharp field issued):

- **Move 1 (UNBUNDLE / NEW-BOND):**
  - DISCHARGED: `missingUnarySharpBridge40_iff_valiantSharpBridge36`, `missingUnarySharpBridge40_iff_absence_imp_sharpCount`, `missingUnarySharpBridge40_three_way41` prove the requested three-way identification unconditionally in `closure(Γ)`.
  - DISCHARGED: `bridge_witness_iff_canonical41` collapses the existential over `G` in `ValiantSharpBridge36` onto the canonical `AdmBitProgClass` witness; no alternative class built from `zeroSatCount39` avoids `TierC34SharpCount`.
  - DISCHARGED: `bridge_iff_binaryToUnaryBridge41` names the exact equivalent new bond `BinaryToUnaryBridge41 := AdmBitProgClass satCircuit → ZeroSatFP39 zeroSatCount39`.
  - GENERATED AND REFUSED: `UnaryIndexedBridge41` prices description bits in `encCNF` and actions in `encUnary`; `unaryIndexedBridge41_refutes_absence` shows any such emulator of `zeroSatCount39` (modulo `BinomialMajorityAtom38`) refutes `ValiantReceiptAbsence36`.
- **Move 2 (IMPORT-OR-ABSENCE / OBSTRUCTION):**
  - DISCHARGED: `zero_count_obstruction41` and `no_count_preserving_map41` generalize tierc-38's M1 witness to arbitrary maps and to `zeroSatCount39`; `not_FP_pow2_encNat41` and `aligned_vs_binary_price41` price the unary-vs-binary M2 mismatch separately; `canonical_components_refuted41` re-records `¬ MissingParsimoniousReduction37 ∧ ¬ MissingRuntimeCompiler37`.
  - BOOKED GENUINE ABSENCE (exact on both sides): `not_bridge_iff_absence_and_admit41` proves `¬ MissingUnarySharpBridge40 ↔ ValiantReceiptAbsence36 ∧ AdmBitProgClass satCircuit`. `MissingUnarySharpBridge40` is unremovable in `closure(Γ)`: neither provable nor refutable from available receipts. `tierc41_verdict (hAbs)` records all settled fields with the booking OUT of its conclusion.

## Updated Tier C open-field list (delta from tierc-40)

Carried OPEN unchanged: `TierC15Sharp G`, `TierC15Joint G`, `TierC33Sharp G`, `TierC34SharpCount`, `TierC34FaithfulSharp`, `ValiantReceiptAbsence36`, `ValiantSharpBridge36` (≡ `MissingUnarySharpBridge40`), `ZeroSatSharpCount39`, `ZeroSatFrame39 G`, `BinomialMajorityAtom38`, `MissingSharpCountToPNeNP40`; TierC16 to TierC31 relabels. **NEW in tierc-41:** `ClosureGamma41` DISCHARGED; `BinaryToUnaryBridge41` and `UnaryIndexedBridge41` DEFINED; 14 named theorems DISCHARGED EXIT=0 trio-only with 0 `sorryAx` (including `missingUnarySharpBridge40_three_way41`, `bridge_witness_iff_canonical41`, `bridge_iff_binaryToUnaryBridge41`, `unaryIndexedBridge41_refutes_absence`, `zero_count_obstruction41`, `no_count_preserving_map41`, `not_FP_pow2_encNat41`, `aligned_vs_binary_price41`, `canonical_components_refuted41`, `not_bridge_iff_absence_and_admit41`, `tierc41_verdict`). `ValiantReceiptAbsence36` is NOT renamed into `P ≠ NP`; no `TierCSharp` re-issued; no `BinaryRuntimeAdequate` rebanding; no P=NP/P!=NP claim.
