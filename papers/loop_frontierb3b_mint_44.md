# Loop frontierb3b_mint_44: SETTLEMENT / FRONTIER-LINK — majorant conversion isolated + charging synthesis against the closed Kane–Williams field

DECIDES: whether the per-column σ/ρ majorants (mint_35 `MissingLemma_SpectralLO`,
mint_37 `MissingLemma_LocalLimitLO`, corrected in mint_38 as
`*_restriction`) convert to/from the rank-sum/window form provided by the
closed Kane–Williams field (mint_40) — and whether the corrected
universal-`W0` CAPP (`CorrectedPointwise`/`ChargedPointwise`, mint_31; CAPP
witness mint_32) composes with the unconditional Thm 4.5.
HOURS: one separate Lean file (`lean/FrontierB3bMint44.lean`, namespace
`FrontierB3bMint.Mint44`, importing only in-repo oleans `FrontierB3bMint37` and
`FrontierB3bMint32`; no cslib-frontier imports) via the serialized slot
(owner mint-44).
PRIOR CASE: mint_35 (spectral per-column majorant + `not_weightedFiberBound`
refutation of the EO fiber route), mint_37 (Berry-Esseen local-limit majorant),
mint_38 (corrected restriction fields; Peres/Berry-Esseen type-mismatches),
mint_40 (FIELD CLOSED: `MissingLemma_LTFWeightIndepRestriction` inhabited by
Kane–Williams Lemma 1.1, `C0 = 4`, bridges B1–B4; unconditional Thm 4.5 both
forms), mint_31 (universal-`W0` refuted; `CorrectedPointwise`/`ChargedPointwise`
corrected hypotheses with discharged `corrected_of_1hot`/`charged_of_1hot`),
mint_32 (`capp_corrected_of_1hot`, `synthesis_corrected_of_1hot`).
ANALOGUE: Kane–Williams Lemma 1.1 is the averaged rank-sum form; the mint_35/37
majorants are per-column window forms. The conversion between averaged and
per-column forms is exactly the strength gap mint_40 noted ("strictly
stronger than the Mint26 field"), and each side's average clause is about a
different quantity (`gateBadSpecs` vs. the majorant).
LIMIT: no P=NP claim, no P!=NP claim. No cslib-frontier import (oleans take
hours): cslib results are restored only as named hypotheses (`KaneWilliamsClosed`,
`BerryEsseenSmallBallHypothesis`); mint_40 discharges `KaneWilliamsClosed`
unconditionally, mint_38 discharges the Berry-Esseen form as `berrySmallBallReuse`.

## Result: PARTIAL (conversion isolated exactly; synthesis discharged)

### 1. Majorant conversion

Discharged (kernel-checked):
* `windowMajorant_eq_spectralBound` — the window-slots majorant
  `C1·((W_I + ‖w_J‖₂)/‖w_J‖₂)·2^{n−|I|}/√(m_J+1)` (capped) equals Mint35's
  `spectralBound` exactly: the per-column σ-majorant IS the window form
  (window `[t−P_I, t−N_I−1]` of `gateNonConstOnColumn_iff`, measured in ℓ₂ units).
* `spectralBound_le_localLimitBound` — pointwise, spectral ≤ local-limit
  (same `C1`, any `C2 ≥ 0`); hence the spectral per-column clause implies the
  local-limit per-column clause.
* `ltfWeightIndep_of_spectralRestriction` /
  `ltfWeightIndep_of_localLimitRestriction` — both restriction fields ⇒ Mint26
  (re-quoted discharged Mint35/Mint37 reductions).

Isolated exactly (not discharged — and not dischargeable from the closed
average, as shown):
* `AvgConversionStep C1` — the `k`-average of the local-limit majorant. The
  average clause does not transfer: Mint35's spectral average bounds the
  *smaller* majorant, and the closed Kane–Williams average bounds
  `gateBadSpecs`, not the majorant. `localLimitRestriction_of_spectral_and_avgStep`
  discharges everything else from it.
* `perColumn_le_of_rankSum` — the rank sum implies only the weak
  `k`-dependent per-column bound `C0·(k/√n)·2^{n−k}·choose(n,k)` (one term ≤
  the total), not the scale-invariant `≤ 2^{n−|I|}` majorant. Hence
  `PerColumnMajorantConversion` = `MissingLemma_SpectralLO_restriction`
  stays cited (mint_38/mint_35), as does `MissingLemma_LocalLimitLO_restriction`
  (mint_38/mint_37). The closed Kane–Williams field is not a stepping stone
  to the per-column fields; it is stronger than needed for Thm 4.5 and
  weaker where they are stronger.

### 2. Charging synthesis

Discharged:
* `synthesisPackage_of_1hot`: Mint32's corrected universal-`W0` CAPP witness
  (`capp_corrected_of_1hot`) composed with unconditional Thm 4.5 both forms
  (Mint26 reductions + named `hKW`, discharged unconditionally by mint_40).
* `frontierTransfer_of_1hot`: Mint32's corrected frontier transfer with
  `hltf := hKW`.
* `chargedSynthesis_of_1hot`: `ChargedPointwise ε K` + Thm 4.5 both forms
  (Mint31 `charged_of_1hot` + Mint26 reductions).
* Weight bound as a named sub-theorem: `PerCircuitWeightBound`
  (`∃ W0, BoundedOutWeightCircuit C W0`, discharged with `W0of C`) and
  `chargedWeightBound`; the universal cap `UniversalWeightCapClaim` is
  REFUTED (`not_universalWeightCapClaim`, via mint_31) — no universal cap
  claim is made (Håstad weight-necessity).
* `perLayer_of_KW`: `PerLayerRestrictionCount` discharged gatewise from `hKW`
  (each `C.hidden j` counted separately with the Kane–Williams constant, not
  summed). The OpenGoat note-126 per-layer separate restriction count
  (Håstad switching/restriction machinery, banked via cslib `Hastad`/
  `RandomRestriction`) is **pending import data** — statement in record;
  beyond the gatewise discharge nothing further is claimed as inhabited.

## Build receipt

* `powershell -ExecutionPolicy Bypass -File C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner mint-44 -Command "cd PvNP-Lean/lean; lake env lean -R . FrontierB3bMint44.lean"`
  → `BUILD-END owner=mint-44 EXIT=0`, 0 warnings, 0 errors, 0 sorryAx.
* `#print axioms` for all fourteen discharged theorems
  (`windowMajorant_eq_spectralBound`, `spectralBound_le_localLimitBound`,
  `localLimitRestriction_of_spectral_and_avgStep`,
  `ltfWeightIndep_of_spectralRestriction`,
  `ltfWeightIndep_of_localLimitRestriction`, `perColumn_le_of_rankSum`,
  `synthesisPackage_of_1hot`, `chargedSynthesis_of_1hot`,
  `frontierTransfer_of_1hot`, `perCircuitWeightBound`, `chargedWeightBound`,
  `not_universalWeightCapClaim`, `perLayer_of_KW`, `mint44_verdict`) all
  `[propext, Classical.choice, Quot.sound]` (trio) or axiom-free
  (`mint44_verdict`).

## Verdict

PARTIAL: majorant conversion isolated exactly (window form = spectral form
discharged; per-column transfer discharged; average transfer and the
scale-invariant per-column clause isolated as named fields, with the closed
Kane–Williams average shown to imply only the weak `k`-dependent per-column
bound). Charging synthesis discharged: corrected universal-`W0` CAPP +
unconditional Thm 4.5 (both forms) from `h1hot` + Kane–Williams; charged-size
variant likewise; per-circuit/charged weight bounds discharged; universal
cap refuted; per-layer restriction count discharged gatewise. No P=NP/P!=NP claim.

Updated Tier B open-field list:

- ~~`MissingLemma_LTFWeightIndepRestriction`~~ — **CLOSED (mint_40)** (restored here as named hypothesis `KaneWilliamsClosed`)
- `MissingLemma_Thm45AvgCoverage ε` / `MissingLemma_Thm45PartitionSelection ε` — **CLOSED unconditionally (mint_40)**; composes with the corrected CAPP here
- `MissingLemma_SpectralLO_restriction` / `MissingLemma_SpectralLO` — cited, capped (mint_38/mint_35; exact conversion residual)
- `MissingLemma_LocalLimitLO_restriction` / `MissingLemma_LocalLimitLO` — cited, capped (mint_38/mint_37; exact conversion residual)
- `AvgConversionStep C1` — cited, capped (mint_44; the exact average-clause residual for spectral→local-limit conversion)
- `BerryEsseenSmallBallHypothesis` — cited, capped (mint_38 Berry-Esseen form; restored as named hypothesis, oleans unavailable)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33; subcube-only per mint_41)
- `RemainingField_WholeCubeAssembly` — cited, capped (mint_42; covering route refuted)
- `PerLayerRestrictionCount` — gatewise discharged from Kane–Williams here (`perLayer_of_KW`); Håstad per-layer import pending (OpenGoat note-126)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B's per-column conversion gap closes
exactly — window form = spectral form (discharged), per-column transfer
discharged, average/per-column scale-invariant clause isolated as cited
fields — and the corrected CAPP/synthesis chain composes with the closed
unconditional Thm 4.5. No P=NP/P!=NP claim.
