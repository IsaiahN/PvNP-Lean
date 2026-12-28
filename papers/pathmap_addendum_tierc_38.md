# Pathmap addendum — Tier C tierc-38 (`FrontierTierC38`)

Room: `frontier_tierc_38` (SETTLEMENT / GENERATIVE BRIDGE, Tier C, grounded). Landing: `lean/FrontierTierC38.lean` (18,820 bytes, 362 lines, namespace `FrontierTierC.TierC38`, importing `FrontierTierC37`, cslib `PolyTime.Nat`, `PolyTime.Nat.Binary`, `PolyTime.BitString`, and `Mathlib.Data.Nat.Size`). Full record: `papers/loop_frontier_tierc_38.md`. Build: 3/3 compile attempts under the fixed 180 s cap, 0 timeouts, 0 `lean` PIDs left; **EXIT=0**, 0 errors, 0 warnings, 14 `#print axioms` lines all trio-only, 0 `sorryAx`.

Change to the Tier C map (no route re-opened, no sliderule widened, no new sharp field):

- **Move 1 (M1 — REFUTED, exact failing term = zero-count / count-range mismatch):**
  - `satCircuit_floor_pos38`: `1 ≤ ⌊satCircuit n⌋₊` for all `n` (`satPred` positive monotone clauses; all-true point).
  - `sharpThreeSAT_emptyClause38`: `SharpThreeSAT ([[]] : CNF ℕ) = 0` (width-0 guard passes, `CNF.Satisfiable` false).
  - `not_missing_parsimoniousReduction37 : ¬ MissingParsimoniousReduction37` — no count-preserving map `CNF ℕ → ℕ` into `fun n => ⌊satCircuit n⌋₊` exists, computable or not; `c1_c3_survive_zero_count_refutation` keeps C1–C3 in the in-repo → cslib direction.
  - Repair obligation: a cslib → in-repo count transfer must target a zero-admitting, binary-indexed counting family, not the single positive `satCircuit` sequence; still gated on `ValiantReceiptAbsence36`.
- **Move 2 (M2 — REFUTED, exact failing term = unary-value cost vs binary-input runtime):**
  - `encNat_size_le_time_of_polyTime38`: binary poly-time forces `Nat.size (f n) ≤ c*(Nat.size n + 1)^d` (cslib `polyBounded_length.exists_le`).
  - `pow2_id_cost_poly38`, `pow2_id_eval38`, `not_missing_runtimeCompiler37 : ¬ MissingRuntimeCompiler37` — `.pow2 .id` has cost `2n+2` and value `2^n`, contradicting `TierC3.exists_pow_gt_mul` at `n = 2^m - 1`.
  - `not_valiantBridgeAbsence37` / `not_valiantBridgeAbsence37_via_M2`: the tierc-37 absence booking `M1 ∧ M2` is refuted, so `missing_lemmas_discharge_bridge37` has impossible hypotheses; it is NOT a discharge of `ValiantSharpBridge36`.
- **Move 3 (NEW BOND — aligned runtime notion):**
  - `AlignedRuntimeCompiler38` uses `encUnary` input (length `n`, matching `AdmBitProg.cost`) and `encNat` output.
  - `alignedRuntimeCompiler_core38 (hAdm : BinomialMajorityAtom38)` DISCHARGES all ten `AdmBitProg` constructors modulo the single narrowed bond `BinomialMajorityAtom38 := ComputableInPolyTime (fun n => AdmBitProg.adm.eval n) encUnary encNat`; `pow2_id_polyTime_unary38` is the positive contrast to M2's refutation. Unary poly-time is EXPTIME in binary, so this class cannot host `ValiantCountFrame G`'s `¬ G satCircuit`.

## Updated Tier C open-field list (delta from tierc-37)

Carried OPEN unchanged: `TierC15Sharp G`, `TierC15Joint G`, `TierC33Sharp G`, `TierC34SharpCount`, `TierC34FaithfulSharp`, `ValiantReceiptAbsence36`, `ValiantSharpBridge36`; TierC16–TierC31 relabels (TierC31 `satCircuit 12 = 1376` does not establish hardness). REFUTED/DISCHARGED as before: `TierC11ID G`, `TierC13Sharp` (expressiveness gap), `TierC32ID G`, `TierC33ID G`, `count_bond_falsifier35`, `CountBitProg P`, `refusal_free_count_atom35`, `ClosureGamma36`, Valiant import + bridges B1–B4, `ClosureGamma37`, C1–C4, `admBitProgClass_witness_iff37`, `refusal_runtime_budget_37` (tierc-37's final compile subsequently verified EXIT=0 by the main session). **NEW in tierc-38:** `ClosureGamma38` DISCHARGED; `MissingParsimoniousReduction37` REFUTED; `MissingRuntimeCompiler37` REFUTED; `ValiantBridgeAbsence37` REFUTED; `encNat_size_le_time_of_polyTime38`, `satCircuit_floor_pos38`, `sharpThreeSAT_emptyClause38`, `c1_c3_survive_zero_count_refutation`, `pow2_id_cost_poly38`, `pow2_id_eval38`, `pow2_id_polyTime_unary38`, `tierc38_verdict` DISCHARGED; `AlignedRuntimeCompiler38` DISCHARGED modulo the single narrowed atom `BinomialMajorityAtom38`. `TierC34SharpCount` unchanged and OPEN; no new sharp field issued; no P=NP / P!=NP claim.
