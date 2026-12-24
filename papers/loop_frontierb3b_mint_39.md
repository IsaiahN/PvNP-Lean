# Loop frontierb3b_mint_39: SETTLEMENT / FRONTIER-LINK — the noise→restriction conversion — REFUTED (AND-family kernel counterexample; corrected hypothesis is the direct LO window bound)

DECIDES: whether cslib's Peres noise bound (`NS_δ[f] ≤ √(3/2)·√δ` for LTFs,
via total influence `≤ √m`) converts into the restriction form Thm 4.5
needs (`gateBadSpecs` over `Spec I`, per-column and `powersetCard k`-averaged)
— i.e. whether random-restriction survival of an LTF is bounded by noise
sensitivity at a suitable `δ`, or whether the conversion is false with a
kernel counterexample and an exact corrected hypothesis.
HOURS: one separate Lean file (`lean/FrontierB3bMint39.lean`, namespace
`FrontierB3bMint.Mint39`, importing `FrontierB3bMint38` + cslib `Noise`)
built via the serialized slot (owner mint-39): EXIT=0, 0 warnings,
0 errors, 0 sorryAx, trio axioms `[propext, Classical.choice, Quot.sound]`
on every declared theorem.
PRIOR CASE: mint_35 (spectral window; capped `MissingLemma_SpectralLO`),
mint_37 (local-limit/Berry-Esseen; capped `MissingLemma_LocalLimitLO`),
mint_38 (cslib imports calibrated; Peres/Berry-Esseen reuse discharged;
mismatches (i)–(iv) named, in particular no noise→restriction theorem).
None attempted this conversion; this run attempts exactly it — and refutes
the naive form.
ANALOGUE: noise flips every coordinate independently; a restriction fixes
the outside coordinates to one *global* pattern. A function whose
restriction survival is controlled by a single rare global pattern (all-true
outside) while being globally near-constant is noise-stable but
restriction-fragile — the AND family.
LIMIT: no P=NP claim, no P!=NP claim. The Mint26 statement
(`MissingLemma_LTFWeightIndepRestriction`, true as stated per mint_35/37
Python checks) is NOT refuted — only its derivation from Peres noise
sensitivity.

## STAGE 79A: NAIVE CONVERSIONS (stated as ordinary terms, then refuted)

* `NaivePerColumnConversion`: `∃ K ≥ 0, ∀ g I (n>0),
  gateBadSpecs g I ≤ K · noiseSensitivity (|I|/n) (g.eval) · 2^{n-|I|}`
  — the per-column form a direct Peres→restriction conversion would take.
* `NaiveAvgConversion`: `∃ K ≥ 0, ∀ n k g (n>0),
  ∑_{|I|=k} gateBadSpecs g I ≤ K · NS_{k/n}(g.eval) · 2^{n-k} · C(n,k)`
  — the `powersetCard k`-averaged form (Mint35/38 clause (b) shape).

Both use the density rate `δ = k/n` (the only scale-invariant "suitable δ"
vanishing in the Thm 4.5 regime `k = n^{ε/10}`) and `noiseSensitivity` of
the gate's own evaluation — no `IsPTF` hypothesis is needed (the refutation
uses only cslib's near-constant bound, not Peres).

## STAGE 79B: DISCHARGED REFUTATION (kernel-checked) — the AND family

`andGate n` (`w ≡ 1`, `t = n`):

1. `andGate_eval_iff` — accepts exactly the all-true assignment.
2. `andGate_nonConst_iff` — non-constant on `Column(I) z` iff the outside
   spec `z` is all-true (via the exact window machinery of mint_35:
   `colLow`/`colHigh`, `sum_split_weight`, `inside_sum_colLow/High`).
3. `gateBadSpecs_andGate` — exactly **1** bad spec per column (`|I| ≥ 1`):
   the all-true spec; survival fraction `2^{-(n-|I|)}`.
4. `noiseSensitivity_andGate_le` — `NS_δ(andGate n).eval ≤ 2/2^n` for
   `δ ≤ 1`, by cslib's `noiseSensitivity_le_two_mul_hammingDist_div`
   (Hamming distance to constant `false` is 1, `hammingDist_andGate_false`).
   Peres does not apply (no `IsPTF` instance; also irrelevant — this is an
   upper bound on `NS`, and `NS = O(2^{-n})` is *smaller* than Peres's
   `√(3/2)·√δ`, widening the gap).

At `n = 2M`, `|I| = k = M`, `δ = 1/2`: naive bound reads
`1 ≤ K/2^{M-1}`. With `M` chosen via `pow_unbounded_of_one_lt` so that
`2^{M-1} > K`, contradiction — `not_naivePerColumnConversion` and
`not_naiveAvgConversion` (the latter after cancelling the common factor
`C(n,k) > 0`).

Why Peres cannot save the conversion: Peres upper-bounds `NS_δ`, so
`K·NS_δ ≤ K·√(3/2)·√δ`; the AND family has `NS_δ ≪ √(3/2)·√δ` while its
survival is `2^{-(n-k)}` — on the log scale, survival exceeds `NS` by
`Θ(n)` bits. Noise stability and restriction survival are genuinely
different quantities for LTFs; no constant-`K` conversion at the density
rate exists, per-column or averaged.

## STAGE 79C: CORRECTED CONVERSION HYPOTHESIS + NAMED INTERFACE (capped)

* `CorrectedNoiseToRestriction` := `Mint38.MissingLemma_SpectralLO_restriction`
  — the averaged Littlewood–Offord window bound itself (mint_35's
  `MissingLemma_SpectralLO`, `Iff.rfl`-equivalent). The conversion
  `noiseSensitivity → gateBadSpecs` is replaced by a direct
  restriction-space small-ball bound; it is NOT derivable from Peres.
  Discharged reductions by application: `ltfWeightIndep_of_correctedNoiseToRestriction`
  (→ Mint26), `thm45AvgCoverage_of_correctedNoiseToRestriction`
  (→ Thm 4.5 average coverage).
* `ThrGateIsPTFInterface` := `∀ g : ThrGate n, IsPTF 1 g.eval` — NAMED
  INTERFACE ONLY (cslib #2131), no instance claimed; the refutation needs
  no instance.

Secondary items (powersetCard averaging as a conversion, sign/θ/B window
conversion) were conditional on (1) discharging; (1) is refuted, so they
are recorded as not attempted (the corrected hypothesis above is their
successor: the averaging travels with the LO bound, not with noise).

## Build receipt

Commands run from `PvNP-Lean/lean` via the serialized slot wrapper
(owner mint-39):

* `lake env lean -R . -o .lake/build/lib/lean/FrontierB3bMint38.olean
  FrontierB3bMint38.lean` → `BUILD-END owner=mint-39 EXIT=0` (dependency
  olean for Mint38 was missing; rebuilt, trio axioms re-verified).
  Mint35/Mint37 oleans already present in `.lake/build/lib/lean`.
* `lake env lean -R . FrontierB3bMint39.lean` →
  `BUILD-END owner=mint-39 EXIT=0`, 0 warnings, 0 errors; `#print axioms`
  for `andGate_eval_iff`, `gateBadSpecs_andGate`,
  `noiseSensitivity_andGate_le`, `not_naivePerColumnConversion`,
  `not_naiveAvgConversion`,
  `ltfWeightIndep_of_correctedNoiseToRestriction`,
  `thm45AvgCoverage_of_correctedNoiseToRestriction` all
  `[propext, Classical.choice, Quot.sound]`, 0 sorryAx.

## Verdict

REFUTED (kernel counterexample): the naive Peres→restriction conversions —
per-column and `powersetCard k`-averaged, at the density rate `δ = k/n`,
with any universal constant `K` — are false, witnessed by the AND family
(`gateBadSpecs = 1` vs. `noiseSensitivity ≤ 2/2^n`). The exact corrected
conversion hypothesis is `CorrectedNoiseToRestriction` (the averaged LO
window bound itself); the noise route to Thm 4.5 is closed as "does not
exist", not merely "not found". Mint26's statement and both Mint35/Mint37
truth checks stand unchanged (Tier B chain node N2.B.5 unchanged below).

Updated Tier B open-field list:

- `CorrectedNoiseToRestriction` (= `MissingLemma_SpectralLO_restriction`) —
  cited, capped (mint_39; implies `MissingLemma_LTFWeightIndepRestriction`
  by discharged reduction) — THE exact corrected conversion hypothesis
- `MissingLemma_SpectralLO_restriction` — cited, capped (mint_38;
  `Iff.rfl`-equivalent to `MissingLemma_SpectralLO`)
- `MissingLemma_LocalLimitLO_restriction` — cited, capped (mint_38;
  `Iff.rfl`-equivalent to `MissingLemma_LocalLimitLO`)
- `MissingLemma_SpectralLO` — cited, capped (mint_35)
- `MissingLemma_LocalLimitLO` — cited, capped (mint_37)
- `MissingLemma_LTFWeightIndepRestriction` — cited, capped (mint_26;
  true as stated; not derivable from Peres by mint_39)
- `ThrGateIsPTFInterface` — named interface only, out of scope (mint_39;
  cslib #2131)
- `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — cited, capped (mint_27)
- `MissingLemma_AlmanWilliamsPointwise ε` — superseded, unrefuted (open)
- `RemainingField_SymmThresholdBits γ` — cited, capped (mint_33)
- `RemainingField_DNFThresholdWidth γ` — cited, capped (mint_34)
- `RemainingField_FourierThresholdSpectrum γ` — cited, capped (mint_36)
- Tier C `Tc0OpenHyp` — blocker, not inhabited (unchanged)

Pathmap addendum (this room): Tier B N2.B.5 (CTW Thm 4.5 unbounded-weight
gap) gains one discharged refutation cluster (AND family: per-column and
averaged naive noise→restriction conversions are false as ordinary named
terms, Stage 79B) and one renamed alias of the existing capped leaf
(`CorrectedNoiseToRestriction` = mint_38's `*_restriction` field) plus one
named interface node (`ThrGateIsPTFInterface`, out of scope). No leaf on
any critical path changed class, no `UNEXPANDED` node expanded, and the
union horizon is unchanged. Any future bridge lemma must now discharge the
direct LO window bound, not a noise conversion.

No P=NP/P!=NP claim.
