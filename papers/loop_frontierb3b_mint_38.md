# Loop frontierb3b_mint_38: SETTLEMENT / FRONTIER-LINK — close the spectral-LO fields BY COMPOSITION from cslib-frontier (no re-derivation) — PARTIAL (imports calibrated; OrDegree calibration discharged; exact restriction mismatches named)

DECIDES: whether cslib-frontier's kernel-checked theorems
(`Peres.lean`: Peres's theorem `NS_δ[f] ≤ √(3/2)·√δ` for LTFs via total
influence `≤ √m` + noise-sensitivity-vs-influence;
`RademacherBerryEsseen.lean`: Berry-Esseen for Rademacher sums;
`Anticoncentration.lean`: low-degree anticoncentration `9^k`;
`PolynomialThresholdWeight.lean`: Gotsman-Linial) close, by composition,
`Mint35.MissingLemma_SpectralLO` and/or
`Mint37.MissingLemma_LocalLimitLO` — i.e. derive the per-column
ℓ₂-normalized Littlewood–Offord bound + `k`-average discharging the named
fields, NOT by re-proving the underlying bounds.
HOURS: statement-matching only (no re-derivation, no Python check needed
for composition — the Python truth checks for both fields were already run
in mint_35 (Stage 75A) and mint_37 (Stage 77A) and stand; this run checks
whether the cslib statements *type-match* the field statements); one
separate Lean file (`lean/FrontierB3bMint38.lean`, namespace
`FrontierB3bMint.Mint38`, importing `FrontierB3bMint35`,
`FrontierB3bMint37`, and the five cslib modules) built via the serialized
slot (owner mint-38): EXIT=0, 0 warnings, 0 errors, 0 sorryAx, trio axioms
`[propext, Classical.choice, Quot.sound]` on every declared theorem.
PRIOR CASE: mint_35 (Stage 75): spectral window discharged; EO fiber route
refuted as weight-independent path; reduce-loop capped at
`MissingLemma_SpectralLO`. mint_37 (Stage 77): local-limit/Berry-Esseen/Stein
route; reduce-loop capped at `MissingLemma_LocalLimitLO`. Both imply
Mint26's `MissingLemma_LTFWeightIndepRestriction` by discharged reduction.
ANALOGUE: Peres (noise stability) and Berry-Esseen (small-ball comparison)
are the *same* anti-concentration content as the spectral/local-limit
Littlewood–Offord bounds — the composition question is whether the cslib
statements are on the *same objects* (restriction counts on `Spec I`) or
on different objects (noise integrals / Rademacher expectations).
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower bound or CAPP
claim. Neither original field is inhabited here; the whole reduction is
discharged except the minimal corrected restriction fields (capped,
uninhabited). No `True`-trivial step.

## STAGE 78A: STATEMENT MATCHING — cslib theorems do not type-match the fields

`Peres` (`IsPTF.noiseSensitivity_le_sqrt_three_div_two_mul`): conclusion
is `noiseSensitivity δ f ≤ √(3/2)·√δ`, where
`noiseSensitivity δ f = 𝔼 x, bernoulliAverage δ (f x ≠ f (x+P))` (flip-mask
noise model). Our field needs `(gateBadSpecs g I : ℝ) ≤ spectralBound`
where `gateBadSpecs` counts `Spec I` assignments on which the gate is
non-constant on `Column(I) z` (restriction model). Different probability
spaces, different predicates — no cslib theorem links them. Two further
mismatches: (i) hypothesis is `IsPTF 1 f` on `(ι → Bool) → Bool`, while
our gates are `g : ThrGate n` (integer weights + threshold); cslib's own
`Peres.lean` records the LTF-equivalence as unproved ("that equivalence
is not proved here, tracked on #2131"). (ii) No cslib theorem averages
over `powersetCard k`, which is Mint35 clause (b).

`RademacherBerryEsseen`
(`rademacher_abs_sub_lt_le_gaussianErf`: `Pr[|∑ signVal·D - θ| < B] ≤
gaussianErf(B/√(2V)) + 60(∑D³)/V^{3/2}`, unit-`V` normalized):
conclusion is an expectation small-ball bound in `±1` (signVal) encoding
over uniform `ε : Fin ℓ → Bool`. Mint37 needs a discrete window count
(`gateBadSpecs ≤ localLimitBound` counting integer weights in
`[t - P_I, t - N_I - 1]`, `0/1` encoding, `σ = 0` cap branch). Conversion
(signVal ↔ 0/1, θ/B ↔ (t, P_I, N_I), `V > 0` case split, cap/min form)
is absent; no `powersetCard k` averaging theorem either.
`Anticoncentration` (`nine_div_sixteen_div_nine_pow_le_dens`): lower
bound on deviation of a real-valued low-degree function — wrong direction
(lower tail mass vs. upper window count) and wrong object (real-valued
`f`, not an LTF threshold). `OrDegree`/`ZModTwoDegree` match nothing in
the LO fields; they calibrate the import path instead (Stage 78B).

Import path: `CslibFrontier.Foundations.BooleanAnalysis.{Peres,
RademacherBerryEsseen, Anticoncentration, OrDegree, ZModTwoDegree}` —
no fix needed (standard project-lane module names, resolved via the
`cslib-frontier` Lake dependency in `PvNP-Lean/lean/lakefile.toml`).

## STAGE 78B: DISCHARGED (kernel-checked)

1. **OrDegree/ZModTwoDegree refutation template (calibration, discharged
   as lemmas, not fields)** — `or_degree_ge_card` (`Fintype.card ι ≤
   p.totalDegree` for any polynomial agreeing with OR, via
   `card_le_totalDegree_of_eval_eq_or`),
   `orPoly_degree_eq_card` + `orPoly_computes_or` (attainment by
   `orPoly = 1 - ∏(1 - Xᵢ)`), `or_degree_ge_n_zmod` (GF(q) form),
   `zmodTwo_degree_iff_odd` + `zmodTwo_le_signDegree` (F₂-degree
   calibration). This is dial_70's DNF refutation shape — "OR needs
   degree n" — restated against cslib, confirming `import` path and
   namespace (`Cslib.BitString`).
2. **cslib reuse lemmas (discharged by application)** — `peres_noiseReuse`
   / `peres_noiseFloorReuse` / `peres_uniformStableReuse` (Peres noise
   bounds + uniform noise stability), `berryEsseenReuse` (1D Berry-Esseen
   `30∑c³`), `berrySmallBallReuse` (centered-interval anti-concentration
   `gaussianErf + 60(∑D³)/V^{3/2}`), `berryAntiConcReuse`
   (unit-variance anti-concentration `(b-a) + 8∑c³`), `anticoncReuse`
   (low-degree `9^k` anticoncentration, `9/16/9^k` form). These evidence
   exactly what composition supplies — and, by their statement text,
   what it does not.
3. **Corrected fields + reductions (capped)** — Stage 78C.

## STAGE 78C: MINIMAL REMAINING FIELDS + DISCHARGED REDUCTIONS (capped loop)

* `MissingLemma_SpectralLO_restriction` — the restriction form of
  Mint35's field (`spectralBound` per-column + `k`-average): precisely
  what Peres noise stability does not supply. `Iff.rfl`-equivalent to
  `MissingLemma_SpectralLO`.
* `MissingLemma_LocalLimitLO_restriction` — the restriction form of
  Mint37's field (`localLimitBound` per-column + `k`-average): precisely
  what Berry-Esseen small-ball comparison does not supply as a count.
  `Iff.rfl`-equivalent to `MissingLemma_LocalLimitLO`.

DISCHARGED REDUCTIONS: `ltfWeightIndep_of_spectralRestriction` /
`ltfWeightIndep_of_localLimitRestriction` (via the `Iff.rfl` bridges into
Mint35/Mint37's `ltfWeightIndep_of_spectralLO` /
`ltfWeightIndep_of_localLimitLO`), and
`thm45AvgCoverage/PartitionSelection_of_*Restriction` (via Mint35/Mint37
→ Mint26's Thm 4.5 theorems). Every step around the fields is
kernel-checked; only the restriction LO bounds + averaging remain cited.

## Build receipt

Commands run from `PvNP-Lean/lean` via the serialized slot wrapper
(equivalent to `cd lean; …` from `PvNP-Lean` root), owner mint-38:

* `lake build CslibFrontier.Foundations.BooleanAnalysis.Peres` →
  `BUILD-END owner=mint-38 EXIT=0`, `Build completed successfully
  (3971 jobs)` (dependency oleans built; `Peres.olean` was missing).
* `lake build CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
  CslibFrontier.Foundations.BooleanAnalysis.Anticoncentration
  CslibFrontier.Foundations.BooleanAnalysis.OrDegree
  CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree` →
  `BUILD-END EXIT=0`, `Build completed successfully (6653 jobs)`.
* `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint37.olean
  FrontierB3bMint37.lean` → `BUILD-END EXIT=0` (dependency olean for
  Mint37 was missing; rebuilt, trio axioms re-verified).
* `lake env lean -R . FrontierB3bMint38.lean` →
  `BUILD-END owner=mint-38 EXIT=0`, 0 warnings, 0 errors; `#print axioms`
  for `or_degree_ge_card`, `orPoly_degree_eq_card`,
  `orPoly_computes_or`, `or_degree_ge_n_zmod`, `zmodTwo_degree_iff_odd`,
  `zmodTwo_le_signDegree`, `peres_noiseReuse`, `peres_noiseFloorReuse`,
  `peres_uniformStableReuse`, `berryEsseenReuse`, `berrySmallBallReuse`,
  `berryAntiConcReuse`, `anticoncReuse`,
  `ltfWeightIndep_of_spectralRestriction`,
  `ltfWeightIndep_of_localLimitRestriction`,
  `thm45AvgCoverage_of_spectralRestriction`,
  `thm45PartitionSelection_of_spectralRestriction`,
  `thm45AvgCoverage_of_localLimitRestriction`,
  `thm45PartitionSelection_of_localLimitRestriction` all
  `[propext, Classical.choice, Quot.sound]`, 0 sorryAx.

## Verdict

PARTIAL (BY COMPOSITION): the cslib-frontier imports resolve on the
project lane with no import-path fix; the OrDegree/ZModTwoDegree
refutation template is discharged as import-path calibration; the
Peres / Berry-Esseen / anticoncentration theorems are reused by
application as lemmas; but neither `MissingLemma_SpectralLO` nor
`MissingLemma_LocalLimitLO` is inhabited, because cslib concludes
noise/Rademacher-expectation statements on different objects from the
restriction counts (`gateBadSpecs` over `Spec I`, `ThrGate` vs. `IsPTF`,
no `powersetCard k` averaging). The whole reduction is discharged except
the two minimal corrected restriction fields above (capped). The
Mint26 statement and both Mint35/Mint37 truth checks stand unchanged;
composition shortens no critical path (Tier B chain node N2.B.5 unchanged
below).

Updated Tier B open-field list:

- `MissingLemma_SpectralLO_restriction` — cited, capped (mint_38;
  `Iff.rfl`-equivalent to `MissingLemma_SpectralLO`; implies
  `MissingLemma_LTFWeightIndepRestriction` by discharged reduction)
- `MissingLemma_LocalLimitLO_restriction` — cited, capped (mint_38;
  `Iff.rfl`-equivalent to `MissingLemma_LocalLimitLO`; implies
  `MissingLemma_LTFWeightIndepRestriction` by discharged reduction)
- `MissingLemma_SpectralLO` — cited, capped (mint_35; now also attacked
  by composition in mint_38, same residual)
- `MissingLemma_LocalLimitLO` — cited, capped (mint_37; now also attacked
  by composition in mint_38, same residual)
- `MissingLemma_LTFWeightIndepRestriction` — cited, capped (mint_26;
  now also implied by both corrected restriction fields)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `MissingLemma_AlmanWilliamsPointwise ε` — superseded, unrefuted (open)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_DNFThresholdWidth γ` — cited, capped (mint_34)
- `RemainingField_FourierThresholdSpectrum γ` — cited, capped (mint_36)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B N2.B.5 (CTW Thm 4.5 unbounded-weight
gap) has one additional discharged off-path leaf cluster (OrDegree
calibration + cslib reuse lemmas, Stage 78B) and two renamed aliases of
the existing capped leaves (`*_restriction`); no leaf on any critical
path changed class, no `UNEXPANDED` node expanded, and the union horizon
is unchanged. The composition route is closed as "does not type-match"
with the mismatch now written as ordinary named terms (the two corrected
fields) for any future bridge lemma (noise→restriction, `ThrGate`→`IsPTF`,
Rademacher-expectation→`gateBadSpecs` count, `powersetCard k` averaging)
to discharge by name.

No P=NP/P!=NP claim.
