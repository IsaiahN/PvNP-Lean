/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_38.

  VERDICT: PARTIAL (by composition attempt) — cslib-frontier imports
  calibrated; OrDegree/ZModTwoDegree refutation template discharged as
  lemmas; Peres / Berry-Esseen / anticoncentration reuse lemmas discharged;
  original Mint35/Mint37 fields NOT inhabited (exact mismatches below);
  whole reduction discharged EXCEPT minimal corrected restriction fields
  (capped reduce-loop).

  TARGETS:
  * `Mint35.MissingLemma_SpectralLO` (spectral Littlewood-Offord, per-column
    ℓ₂-normalized bound + k-average; implies Mint26's
    `MissingLemma_LTFWeightIndepRestriction` by discharged reduction).
  * `Mint37.MissingLemma_LocalLimitLO` (local-limit/Berry-Esseen form of the
    same per-column + average bound; same Mint26 reduction).

  CSMIB EVIDENCE IMPORTED (all kernel-checked upstream; reused here, not
  re-proved):
  * `CslibFrontier.Foundations.BooleanAnalysis.Peres`:
    `IsPTF.noiseSensitivity_le_sqrt_three_div_two_mul`
    (Peres: NS_δ[f] ≤ √(3/2)·√δ for LTFs) + `_inv_sqrt_floor`,
    via `IsPTF.totalInfluence_le_sqrt_card` and
    `noiseSensitivity_le_div_of_totalInfluence_le`.
  * `CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen`:
    `rademacher_berryEsseen` (|Pr[Σ±c≤z] - Φ(z)| ≤ 30∑c³, unit-variance),
    `rademacher_antiConcentration` / `_of_abs_le`, and
    `rademacher_abs_sub_lt_le_gaussianErf`
    (Pr[|Σ signVal·D - θ| < B] ≤ gaussianErf(B/√(2V)) + 60(∑D³)/V^{3/2}).
  * `CslibFrontier.Foundations.BooleanAnalysis.Anticoncentration`:
    low-degree real-valued anticoncentration (`9^k`, Bonami + Paley-Zygmund).
  * `CslibFrontier.Foundations.BooleanAnalysis.OrDegree` +
    `ZModTwoDegree`: OR needs degree n (calibration; discharged below).

  EXACT MISMATCHES (why composition does NOT inhabit the Mint35/Mint37
  fields — no True-trivial; every reduction here is by application of
  already-discharged Mint35/Mint37/Mint26 theorems):
  1. Spectral (Peres): cslib concludes a bound on `noiseSensitivity`
     (Bernoulli-mask noise model: `𝔼 x, bernoulliAverage δ (f x ≠ f (x+P))`),
     while Mint35 needs a bound on `gateBadSpecs` (restriction model:
     count over `Spec I` of non-constancy on `Column(I) z`). Different
     probability spaces, different objects (`noiseSensitivity δ f` vs.
     `(gateBadSpecs g I : ℝ)`). No theorem in cslib-frontier links them.
     Additional type mismatch: Peres hypothesis is `IsPTF 1 f` on
     `(ι → Bool) → Bool`; our gate supplies `g : ThrGate n` (integer
     weights, threshold `t`). cslib's own `Peres.lean` records the
     LTF-equivalence as unproved ("that equivalence is not proved here,
     tracked on #2131"). And no cslib theorem averages over
     `powersetCard k` (Mint35 clause (b)). Hence per-column + average
     restriction bound remains cited, renamed as the corrected
     restriction field below.
  2. Local-limit (Berry-Esseen): cslib's
     `rademacher_abs_sub_lt_le_gaussianErf` is an expectation small-ball
     bound for a Rademacher sum `∑ signVal(ε r)·D r` over uniform
     `ε : Fin ℓ → Bool` in `±1` encoding, with `V = ∑ D² > 0` and
     interval `|S - θ| < B`. Mint37 needs a discrete window count:
     `gateBadSpecs g I ≤ localLimitBound` counting `Spec I` assignments
     whose outside integer weight lands in `[t - P_I, t - N_I - 1]`
     (0/1 encoding, threshold `t`, cap/min form, `σ = 0` branch). The
     conversion (signVal↔0/1, θ/B↔(t,P_I,N_I), V>0 case split, cap) is
     absent from cslib; no `powersetCard k` averaging theorem is present
     either. Low-degree anticoncentration (Bonami/Paley-Zygmund) concerns
     real-valued low-degree deviation, not an LTF threshold window upper
     bound — different direction (lower bound on tail mass vs. upper
     bound on window count). Hence the local-limit restriction field
     remains cited, renamed below.

  CORRECTED FIELDS (minimal residuals; all reductions from them are
  discharged below by applying Mint35/Mint37 → Mint26 theorems):
  * `MissingLemma_SpectralLO_restriction` — the restriction form of
    Mint35's field (spectralBound per-column + k-average), i.e. exactly
    what Peres noise stability does not supply.
  * `MissingLemma_LocalLimitLO_restriction` — the restriction form of
    Mint37's field (localLimitBound per-column + k-average), i.e. exactly
    what Berry-Esseen small-ball comparison does not supply as a count.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint35
import FrontierB3bMint37
import CslibFrontier.Foundations.BooleanAnalysis.Peres
import CslibFrontier.Foundations.BooleanAnalysis.RademacherBerryEsseen
import CslibFrontier.Foundations.BooleanAnalysis.Anticoncentration
import CslibFrontier.Foundations.BooleanAnalysis.OrDegree
import CslibFrontier.Foundations.BooleanAnalysis.ZModTwoDegree

namespace FrontierB3bMint

open FrontierB3bShadow
open Finset
open scoped BigOperators

namespace Mint38

/-! ## M1. OrDegree / ZModTwoDegree refutation template (calibration, discharged) -/

/-- CALIBRATION (disposed, not a field): OR needs degree n over any
nontrivial commutative ring — the dial_70 DNF refutation shape: any
polynomial agreeing with OR on the cube has total degree at least the
number of variables. Reused by application. -/
theorem or_degree_ge_card {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R]
    {p : MvPolynomial ι R}
    (hp : ∀ x : ι → Bool,
      MvPolynomial.eval (Cslib.BitString.bitPoint x) p =
        Cslib.BitString.bitVal R (decide (∃ i, x i = true))) :
    Fintype.card ι ≤ p.totalDegree :=
  Cslib.BitString.card_le_totalDegree_of_eval_eq_or hp

/-- The bound is attained by `orPoly = 1 - ∏(1 - Xᵢ)` (exact degree, not just ≤). -/
theorem orPoly_degree_eq_card {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] :
    (Cslib.BitString.orPoly ι R).totalDegree = Fintype.card ι :=
  Cslib.BitString.totalDegree_orPoly

/-- `orPoly` indeed computes OR (eval agrees on the cube). -/
theorem orPoly_computes_or {ι R : Type*} [Fintype ι] [CommRing R] (x : ι → Bool) :
    MvPolynomial.eval (Cslib.BitString.bitPoint x) (Cslib.BitString.orPoly ι R) =
      Cslib.BitString.bitVal R (decide (∃ i, x i = true)) :=
  Cslib.BitString.eval_orPoly x

/-- Over `GF(q)` (`q` prime) the same degree lower bound for OR on `Fin n`. -/
theorem or_degree_ge_n_zmod {q n : ℕ} [Fact q.Prime]
    {p : MvPolynomial (Fin n) (ZMod q)}
    (hp : ∀ x : Fin n → Bool, MvPolynomial.eval (Cslib.BitString.bitPoint x) p =
      Cslib.BitString.bitVal (ZMod q) (decide (∃ i, x i = true))) :
    n ≤ p.totalDegree :=
  Cslib.BitString.le_totalDegree_of_eval_eq_or_zmod hp

/-- ZModTwoDegree calibration: over a char-2 ring, `f` has full F₂-degree
exactly when it is true at an odd number of points. -/
theorem zmodTwo_degree_iff_odd {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CharP R 2] [Nonempty ι] (f : (ι → Bool) → Bool) :
    Cslib.BitString.totalDegree (fun x => Cslib.BitString.bitVal R (f x)) =
        Fintype.card ι ↔
          Odd (Finset.univ.filter (fun x => f x = true)).card :=
  Cslib.BitString.totalDegree_bitVal_eq_card_iff f

/-- F₂-degree ≤ Fourier (signVal) degree over any commutative ring. -/
theorem zmodTwo_le_signDegree {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (f : (ι → Bool) → Bool) :
    Cslib.BitString.totalDegree (fun x => Cslib.BitString.bitVal R (f x)) ≤
      Cslib.BitString.totalDegree (fun x => Cslib.BitString.signVal (f x)) :=
  Cslib.BitString.totalDegree_bitVal_le_totalDegree_signVal f

/-! ## M2. cslib reuse: what Peres / Berry-Esseen / anticoncentration DO give (discharged) -/

/-- REUSE: Peres's theorem — LTF noise sensitivity. Hypothesis is `IsPTF 1 f`
on `(ι → Bool) → Bool`; conclusion is about `noiseSensitivity` only.
This is the exact statement cslib supplies (no restriction count). -/
theorem peres_noiseReuse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : Cslib.BitString.IsPTF 1 f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) :
    Cslib.BitString.noiseSensitivity δ f ≤
      Real.sqrt (3 / 2) * Real.sqrt δ :=
  hf.noiseSensitivity_le_sqrt_three_div_two_mul hδ hδ'

/-- REUSE: Peres with the floor — sharper `1/√⌊δ⁻¹⌋₊` form. -/
theorem peres_noiseFloorReuse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : Cslib.BitString.IsPTF 1 f)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    Cslib.BitString.noiseSensitivity δ f ≤
      1 / Real.sqrt (⌊δ⁻¹⌋₊ : ℝ) :=
  hf.noiseSensitivity_le_inv_sqrt_floor hδ hδ'

/-- REUSE: LTF class is uniformly noise-stable. -/
theorem peres_uniformStableReuse :
    Cslib.BitString.IsUniformlyNoiseStable (fun _ => Cslib.BitString.IsPTF 1) :=
  Cslib.BitString.isUniformlyNoiseStable_isPTF_one

/-- REUSE: 1D Berry-Esseen for Rademacher sums (unit-variance, Kolmogorov
distance to the standard Gaussian ≤ 30∑c³). Hypothesis packaging: nonnegative
weights, `∑c² = 1`; conclusion is a CDF comparison in expectation notation. -/
theorem berryEsseenReuse {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) (z : ℝ) :
    |(𝔼 ε : Fin ℓ → Bool, if ∑ r, Cslib.BitString.signVal (ε r) * c r ≤ z
        then (1 : ℝ) else 0) -
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z| ≤
      30 * ∑ r, c r ^ 3 :=
  Cslib.BitString.rademacher_berryEsseen hc hsum z

/-- REUSE: centered-interval anti-concentration via Berry-Esseen
(`rademacher_abs_sub_lt_le_gaussianErf`). Conclusion is an expectation
small-ball bound in `±1` (signVal) encoding, no discrete gate count. -/
theorem berrySmallBallReuse {ℓ : ℕ} {D : Fin ℓ → ℝ} (hD : ∀ r, 0 ≤ D r)
    (hV : 0 < ∑ r, D r ^ 2) (θ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (𝔼 ε : Fin ℓ → Bool, if |∑ r, Cslib.BitString.signVal (ε r) * D r - θ| < B
        then (1 : ℝ) else 0) ≤
      Cslib.BitString.gaussianErf (B / Real.sqrt (2 * ∑ r, D r ^ 2)) +
        60 * (∑ r, D r ^ 3) / (∑ r, D r ^ 2) ^ (3 / 2 : ℝ) :=
  Cslib.BitString.rademacher_abs_sub_lt_le_gaussianErf hD hV θ hB

/-- REUSE: elementary unit-variance anti-concentration (upper small-ball bound). -/
theorem berryAntiConcReuse {ℓ : ℕ} {c : Fin ℓ → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hsum : ∑ r, c r ^ 2 = 1) {a b : ℝ} (hab : a ≤ b) :
    (𝔼 ε : Fin ℓ → Bool,
      if a ≤ ∑ r, Cslib.BitString.signVal (ε r) * c r ∧
          ∑ r, Cslib.BitString.signVal (ε r) * c r ≤ b then (1 : ℝ) else 0) ≤
      (b - a) + 8 * ∑ r, c r ^ 3 :=
  Cslib.BitString.rademacher_antiConcentration hc hsum hab

/-- REUSE: low-degree anticoncentration (Bonami + Paley-Zygmund, `9^k`).
Real-valued deviation lower bound for low-degree functions; not an LTF
threshold-window upper bound. -/
theorem anticoncReuse {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {f : (ι → Bool) → ℝ} (hf : f ∈ Cslib.BitString.lowDegree ℝ ι k)
    (hV : 0 < 𝔼 x, (f x - 𝔼 y, f y) ^ 2) :
    9 / 16 / 9 ^ k ≤
      (dens {x | Real.sqrt (𝔼 z, (f z - 𝔼 y, f y) ^ 2) / 2 <
        |f x - 𝔼 y, f y|} : ℝ) :=
  Cslib.BitString.nine_div_sixteen_div_nine_pow_le_dens hf hV

/-! ## M3. Corrected restriction fields (minimal residuals) + discharged reductions -/

/-- CORRECTED FIELD `MissingLemma_SpectralLO_restriction`: the exact
restriction statement cslib's Peres noise bound does NOT supply — Mint35's
`MissingLemma_SpectralLO` spelled with its `spectralBound` majorant
(per-column ℓ₂-normalized bound + k-average). No instance is claimed. -/
def MissingLemma_SpectralLO_restriction : Prop :=
  ∃ C1 C0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C0 ∧
    (∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
      (gateBadSpecs g I : ℝ) ≤ Mint35.spectralBound C1 g I) ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint35.spectralBound C1 g I) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- The corrected spectral restriction field is definitionally Mint35's
field (same majorant, same constants). -/
theorem spectralRestriction_iff_spectralLO :
    MissingLemma_SpectralLO_restriction ↔ Mint35.MissingLemma_SpectralLO :=
  Iff.rfl

/-- DISCHARGED REDUCTION: corrected spectral restriction field → Mint26. -/
theorem ltfWeightIndep_of_spectralRestriction
    (h : MissingLemma_SpectralLO_restriction) :
    Mint26.MissingLemma_LTFWeightIndepRestriction :=
  Mint35.ltfWeightIndep_of_spectralLO (spectralRestriction_iff_spectralLO.mp h)

/-- CORRECTED FIELD `MissingLemma_LocalLimitLO_restriction`: the exact
restriction statement cslib's Berry-Esseen small-ball comparison does NOT
supply as a count — Mint37's `MissingLemma_LocalLimitLO` spelled with its
`localLimitBound` majorant. No instance is claimed. -/
def MissingLemma_LocalLimitLO_restriction : Prop :=
  ∃ C1 C2 C0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C0 ∧
    (∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
      (gateBadSpecs g I : ℝ) ≤ Mint37.localLimitBound C1 C2 g I) ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 C2 g I) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- The corrected local-limit restriction field is definitionally Mint37's
field. -/
theorem localLimitRestriction_iff_localLimitLO :
    MissingLemma_LocalLimitLO_restriction ↔ Mint37.MissingLemma_LocalLimitLO :=
  Iff.rfl

/-- DISCHARGED REDUCTION: corrected local-limit restriction field → Mint26. -/
theorem ltfWeightIndep_of_localLimitRestriction
    (h : MissingLemma_LocalLimitLO_restriction) :
    Mint26.MissingLemma_LTFWeightIndepRestriction :=
  Mint37.ltfWeightIndep_of_localLimitLO (localLimitRestriction_iff_localLimitLO.mp h)

/-- DISCHARGED: corrected spectral field → Thm 4.5 average coverage. -/
theorem thm45AvgCoverage_of_spectralRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_SpectralLO_restriction) :
    MissingLemma_Thm45AvgCoverage ε :=
  Mint35.thm45AvgCoverage_of_spectralLO hε0 hε1
    (spectralRestriction_iff_spectralLO.mp h)

/-- DISCHARGED: corrected spectral field → Thm 4.5 partition selection. -/
theorem thm45PartitionSelection_of_spectralRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_SpectralLO_restriction) :
    MissingLemma_Thm45PartitionSelection ε :=
  Mint35.thm45PartitionSelection_of_spectralLO hε0 hε1
    (spectralRestriction_iff_spectralLO.mp h)

/-- DISCHARGED: corrected local-limit field → Thm 4.5 average coverage. -/
theorem thm45AvgCoverage_of_localLimitRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_LocalLimitLO_restriction) :
    MissingLemma_Thm45AvgCoverage ε :=
  Mint37.thm45AvgCoverage_of_localLimitLO hε0 hε1
    (localLimitRestriction_iff_localLimitLO.mp h)

/-- DISCHARGED: corrected local-limit field → Thm 4.5 partition selection. -/
theorem thm45PartitionSelection_of_localLimitRestriction {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_LocalLimitLO_restriction) :
    MissingLemma_Thm45PartitionSelection ε :=
  Mint37.thm45PartitionSelection_of_localLimitLO hε0 hε1
    (localLimitRestriction_iff_localLimitLO.mp h)

#print axioms or_degree_ge_card
#print axioms orPoly_degree_eq_card
#print axioms orPoly_computes_or
#print axioms or_degree_ge_n_zmod
#print axioms zmodTwo_degree_iff_odd
#print axioms zmodTwo_le_signDegree
#print axioms peres_noiseReuse
#print axioms peres_noiseFloorReuse
#print axioms peres_uniformStableReuse
#print axioms berryEsseenReuse
#print axioms berrySmallBallReuse
#print axioms berryAntiConcReuse
#print axioms anticoncReuse
#print axioms ltfWeightIndep_of_spectralRestriction
#print axioms ltfWeightIndep_of_localLimitRestriction
#print axioms thm45AvgCoverage_of_spectralRestriction
#print axioms thm45PartitionSelection_of_spectralRestriction
#print axioms thm45AvgCoverage_of_localLimitRestriction
#print axioms thm45PartitionSelection_of_localLimitRestriction

end Mint38

end FrontierB3bMint
