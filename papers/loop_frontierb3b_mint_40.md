# Loop frontierb3b_mint_40: SETTLEMENT / FRONTIER-LINK — close `MissingLemma_LTFWeightIndepRestriction` by Kane–Williams import — FIELD CLOSED (unconditional Thm 4.5)

DECIDES: whether cslib-frontier's kernel-checked Kane–Williams Gate Random
Restriction Lemma (`WeightedThreshold.RandomRestriction.sum_card_not_forcedToConst_ltfEval_le`,
Kane–Williams Lemma 1.1, `C0 = 4`), imported and bridged B1–B4, inhabits
`Mint26.MissingLemma_LTFWeightIndepRestriction` — and hence, via the discharged
Mint26 reductions, the UNCONDITIONAL Thm 4.5 (both forms).
HOURS: one separate Lean file (`lean/FrontierB3bMint40.lean`, namespace
`FrontierB3bMint.Mint40`, importing `FrontierB3bMint26` and the cslib
`RandomRestriction` module) built via the serialized slot (owner mint-40).
PRIOR CASE: mint_26 (Stage 66c) capped the unbounded-weight Thm 4.5 loop at
exactly `MissingLemma_LTFWeightIndepRestriction` with discharged reductions
`thm45AvgCoverage_of_ltfWeightIndepRestriction` /
`thm45PartitionSelection_of_ltfWeightIndepRestriction`. mint_38 (Stage 78)
showed Peres/Berry-Esseen do not type-match the restriction fields.
papers/cslib_scan_integrated.md (MATH-LEVEL MATCHES) upgrades the name-scan
verdict for `MissingLemma_LTFWeightIndepRestriction` to an exact MATCH via
Kane–Williams, with bridges B1–B4 specified; the `MissingLemma_LTFWeightIndepRestriction`
statement is ∃-`C0`, ∀n,k>0, ∀g, Σ gateBadSpecs ≤ C0·k/√n·2^{n-k}·choose(n,k).
ANALOGUE: Kane–Williams Lemma 1.1 is the same weight-independent
Littlewood–Offord content as Peres/Kane 2014 — but cslib states it on the
restriction objects (`ForcedToConst` + `ltfSupport`), so the bridge is
encoding, not new analysis.
LIMIT: no P=NP claim, no P!=NP claim. The Thm 4.5 discharge is exactly as
strong as Mint26's already-discharged reductions; no new circuit-level claim
beyond what those reductions yield.

## Import

`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction`:
`sum_card_not_forcedToConst_ltfEval_le` — for `a : ι → ℝ`, `θ : ℝ`, live
sets `B : Ω → Finset ι` with `#{ω | i ∈ B ω} ≤ p · |Ω|` for every
`i ∈ ltfSupport a`:
`∑ ω, #{w | ¬ ForcedToConst (ltfEval a θ) (B ω) w}
  ≤ |Ω| · 2^{|ι|} · (4 · p · √(#(ltfSupport a)))`.
Module path resolved via the `cslib-frontier` Lake dependency in
`PvNP-Lean/lean/lakefile.toml` (rev 4e305867). The olean was missing and
built first (see build receipt).

## Bridges (all kernel-checked)

* **B1 `ThrGate → ltfEval`** (`thrGate_eval_eq_ltfEval`): `aᵢ = (g.w i : ℝ)`,
  `θ = (g.t : ℝ)`; `g.eval x = ltfEval a θ x` by decide congruence through
  the `Int → ℝ` cast of the integer sum.
* **B2 fiber count** (`gateNonConst_iff_not_forced`, `card_not_forced_eq`):
  `#{w | ¬ForcedToConst (ltfEval a θ) I w} = 2^{|I|} · gateBadSpecs g I`.
  `GateNonConstOnColumn ↔ ¬ForcedToConst` via `Column` = `restrictUpdate`
  completions; the fiber over a spec is exactly `Column n I (extendSpec s)`
  (card `2^{|I|}` by `column_card_eq`), so the fiber count is `2^{|I|}` on
  bad specs and `0` elsewhere.
* **B3 `powersetCard k ↔ {S // card = k}` at `p = k/n`**
  (`card_kSubsets_eq_choose`, `card_kSubsets_mem_eq`): card is `n.choose k`;
  each coordinate lies in `(k/n)·choose` of them. Re-proved privately
  (cslib's `RandomRestrictionAlg.card_kSubsets_mem_eq` is private).
* **B4 `√#supp ≤ √n`** (`sqrt_ltfSupport_card_le`): `ltfSupport ⊆ univ`,
  `Real.sqrt_le_sqrt`.

## Main discharge

`missingLemma_ltfWeightIndepRestriction_discharged`: applies the Kane–Williams
lemma at `Ω = {S : Finset (Fin n) // S.card = k}`, `B ω = ω.val`,
`p = ↑k/↑n`, `C0 = 4`, converts the LHS by B2 + B3-indexing to
`(2^k)·Σ gateBadSpecs`, bounds `√#supp` by B4, divides by `2^k`.
`thm45AvgCoverage_unconditional` and `thm45PartitionSelection_unconditional`
then apply Mint26's discharged reductions for all `0 < ε < 1`. No
`True`-trivial step.

Task 4 (dial_70 OrDegree template against `card_le_totalDegree_of_eval_eq_or`):
already discharged in mint_38 (`or_degree_ge_card`, `or_degree_ge_n_zmod`,
etc.); not repeated here.

## Build receipt

- `lake build CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction`
  (from `lean/.lake/packages/cslib-frontier`) → `BUILD-END EXIT=0`
  (RandomRestriction.olean was missing; dependency oleans built).
- `lake env lean -R . FrontierB3bMint40.lean` (from `lean`) →
  `BUILD-END EXIT=0`, 0 warnings, 0 errors, 0 sorryAx; `#print axioms` for
  `thrGate_eval_eq_ltfEval`, `gateNonConst_iff_not_forced`,
  `card_not_forced_eq`, `card_kSubsets_eq_choose`, `card_kSubsets_mem_eq`,
  `sqrt_ltfSupport_card_le`,
  `missingLemma_ltfWeightIndepRestriction_discharged`,
  `thm45AvgCoverage_unconditional`,
  `thm45PartitionSelection_unconditional` all
  `[propext, Classical.choice, Quot.sound]`.

## Verdict

FIELD CLOSED: **`MissingLemma_LTFWeightIndepRestriction` is inhabited**
(Kane–Williams Lemma 1.1 at `C0 = 4` via B1–B4), and the **UNCONDITIONAL
Thm 4.5 holds in both forms** (`thm45AvgCoverage_unconditional`,
`thm45PartitionSelection_unconditional`, all `0 < ε < 1`) via Mint26's
discharged reductions. No bridge failed; no corrected residual field is
needed. (Mint35/Mint37 per-column majorant fields remain NO-MATCH as stated —
they are strictly stronger than the Mint26 field and not needed for it.)

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)**:
  inhabited via Kane–Williams import (`missingLemma_ltfWeightIndepRestriction_discharged`, `C0 = 4`)
- `MissingLemma_Thm45AvgCoverage ε` — **CLOSED unconditionally (mint_40)** (`thm45AvgCoverage_unconditional`, `0 < ε < 1`)
- `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)** (`thm45PartitionSelection_unconditional`, `0 < ε < 1`)
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; per-column ℓ₂-normalized majorant form, not needed for the closed Mint26 field)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — cited, capped (mint_38/mint_37; local-limit majorant form, not needed for the closed Mint26 field)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `MissingLemma_AlmanWilliamsPointwise ε` — superseded, unrefuted (open)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_DNFThresholdWidth γ` — cited, capped (mint_34)
- `RemainingField_FourierThresholdSpectrum γ` — cited, capped (mint_36)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B N2.B.5's capped leaf
`MissingLemma_LTFWeightIndepRestriction` closes DISCHARGED (Kane–Williams
import, B1–B4), and its two unconditional Thm 4.5 descendants close WITH IT
by discharged reduction. Remaining Tier B leaves above are unchanged. No
P=NP/P!=NP claim.
