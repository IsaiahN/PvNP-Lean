/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_50.

  VERDICT: PARTIAL — PER-COLUMN SCALE-INVARIANCE DISCHARGED (σ/ρ majorant is
  exactly scale-invariant; the naive weight form is refuted, kernel-checked);
  AVERAGE CONVERSION isolated exactly: mint_44's `AvgConversionStep` is
  verbatim Mint35's spectral average clause (not a new field), so the spectral
  field now implies the local-limit field outright; the only genuinely new
  residual is the `C2 > 0` Stein-ratio average `RhoAverageField`
  (Jensen/power-mean obstruction — named, trivial regime discharged).

  TARGETS (mint_44 residuals):
  1. PER-COLUMN SCALE-INVARIANCE: mint_35 states that scaling the gate by `λ`
     leaves `gateBadSpecs` invariant while scaling `W_I` by `λ`; the
     per-column bound must therefore be built from scale-invariant
     (σ/ρ-normalized) quantities. Discharged here: `spectralBound_scale`
     (missing half of mint_37's `localLimitBound_scale` — the spectral
     majorant is shown exactly invariant, componentwise), with the
     decomposition `W_I → λ·W_I`, `σ → λ·σ`, `W_I/σ → W_I/σ`,
     `ρ → ρ`, `suppOutside → suppOutside`, total `→` total. The naive
     un-normalized weight form `W_I · FmaxSpec` is REFUTED (mint_35's
     `not_weightedFiberBound`, re-quoted + explicit `n = 1` dictator
     arithmetic), and the `λ = 0` degenerate end (`outsideL2 = 0`, pure cap)
     records why `0 < λ` is load-bearing.
  2. AVERAGE CONVERSION: mint_44's `AvgConversionStep` (the `k`-average of the
     larger majorant at `C2 = 0`) is proved to be *exactly* Mint35's spectral
     average clause via `spectralBound_eq_localLimitBound_zero` (the
     `C2 = 0` local-limit majorant IS the spectral majorant, termwise), so
     `localLimitRestriction_of_spectralRestriction` discharges the whole
     mint_44 residual modulo the cited spectral field itself. The B3
     transport (mint_40) is re-proved here as `sum_powersetCard_eq_sum_subtype`
     (no cslib import). The genuinely larger majorant (`C2 > 0`) splits as
     `localLimitBound C1 0 + C2·ρ_J·total` (`localLimitBound_le_add_rho`,
     discharged); its average then needs `RhoAverageField`, which is NAMED
     as the field: `ρ_J = L3_J/σ_J³` is neither concave nor convex in the
     restricted weight vector, and `x ↦ x^{-3/2}` is convex so Jensen gives
     the wrong direction (lower bound on `E[σ^{-3}]`) — the deficit is
     exactly a Jensen/power-mean gap (`E[L3/σ³]` vs `E[L3]/E[σ³]`). The
     trivial regime `√n ≤ k` is discharged unconditionally for all three
     averages (generic `sum_le_of_le_total` + `rhoOutside_le_one`).

  NO cslib-frontier imports (oleans take hours): mint_40's Kane–Williams
  closure is restored only as the named hypothesis shape already carried by
  mint_44 (`Mint44.KaneWilliamsClosed`); B3 transport is re-proved.
  Imports are in-repo oleans only (`FrontierB3bMint44`, hence `FrontierB3bMint37`).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint44

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint50

/-! ## 1. Per-column scale-invariance: the σ/ρ majorant under rescaling -/

/-- DISCHARGED (scale behavior, inside weight): `W_I` scales by `λ`
(mint_35's `absWeightIn_scale` — the component that BREAKS naive weight forms). -/
theorem absWeightIn_scale {n lam : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    absWeightIn (Mint35.scaleGate lam g) I = lam * absWeightIn g I :=
  Mint35.absWeightIn_scale g I

/-- DISCHARGED (scale behavior, bad specs): `gateBadSpecs` is exactly invariant
under positive rescaling (mint_35's `gateBadSpecs_scale`). -/
theorem gateBadSpecs_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    gateBadSpecs (Mint35.scaleGate lam g) I = gateBadSpecs g I :=
  Mint35.gateBadSpecs_scale hlam g I

/-- DISCHARGED (scale behavior, outside ℓ₂ norm): `σ_J → λ·σ_J`
(mint_37's `outsideL2_scale`, stated in `Mint35.outsideL2` form — the two
`outsideL2` definitions are definitionally equal by mint_37's `outsideL2_eq`). -/
theorem outsideL2_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    Mint35.outsideL2 (Mint35.scaleGate lam g) I =
      (lam : ℝ) * Mint35.outsideL2 g I :=
  Mint37.outsideL2_scale hlam g I

/-- DISCHARGED (scale behavior, Stein ratio): `ρ_J → ρ_J` (mint_37's
`rhoOutside_scale` — the dimensionless Berry-Esseen correction). -/
theorem rhoOutside_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    Mint37.rhoOutside (Mint35.scaleGate lam g) I = Mint37.rhoOutside g I :=
  Mint37.rhoOutside_scale hlam g I

/-- DISCHARGED (scale behavior, normalized ratio): the window length in ℓ₂
units `W_I / σ_J` is exactly scale-invariant — the numerator and denominator
both scale by `λ` and the factor cancels (in Lean `x/0 = 0`, so this holds
also when `σ_J = 0`; no side condition is needed). -/
theorem spectralRatio_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    (absWeightIn (Mint35.scaleGate lam g) I : ℝ) /
        Mint35.outsideL2 (Mint35.scaleGate lam g) I =
      (absWeightIn g I : ℝ) / Mint35.outsideL2 g I := by
  have hlamR : (0 : ℝ) < (lam : ℝ) := by positivity
  have hlamNe : (lam : ℝ) ≠ 0 := ne_of_gt hlamR
  rw [absWeightIn_scale g I, outsideL2_scale hlam g I]
  push_cast
  exact mul_div_mul_left _ _ hlamNe

/-- DISCHARGED (PER-COLUMN SCALE-INVARIANCE, spectral majorant): Mint35's
capped spectral majorant is exactly invariant under positive rescaling —
every component is (see `scaleBehavior_summary`). This is the correct
scale-invariant form of mint_35's claim. -/
theorem spectralBound_scale {n lam : Nat} (hlam : 0 < lam) (C1 : ℝ)
    (g : ThrGate n) (I : Finset (Fin n)) :
    Mint35.spectralBound C1 (Mint35.scaleGate lam g) I =
      Mint35.spectralBound C1 g I := by
  have hlamR : (0 : ℝ) < (lam : ℝ) := by positivity
  have hlamNe : (lam : ℝ) ≠ 0 := ne_of_gt hlamR
  have hz : Mint35.outsideL2 (Mint35.scaleGate lam g) I = 0 ↔
      Mint35.outsideL2 g I = 0 := by
    rw [outsideL2_scale hlam g I, mul_eq_zero]
    exact or_iff_right hlamNe
  unfold Mint35.spectralBound
  by_cases hσ : Mint35.outsideL2 g I = 0
  · simp [hσ, hz.mpr hσ]
  · have hσ' : Mint35.outsideL2 (Mint35.scaleGate lam g) I ≠ 0 :=
      fun h => hσ (hz.mp h)
    simp only [hσ, hσ', ↓reduceIte]
    rw [Mint37.suppOutside_scale hlam g I, spectralRatio_scale hlam g I]

/-- DISCHARGED (PER-COLUMN SCALE-INVARIANCE, window form): mint_44's window
majorant — the spectral majorant in window-slots form — is exactly invariant. -/
theorem windowMajorant_scale {n lam : Nat} (hlam : 0 < lam) (C1 : ℝ)
    (g : ThrGate n) (I : Finset (Fin n)) :
    Mint44.windowMajorant C1 (Mint35.scaleGate lam g) I =
      Mint44.windowMajorant C1 g I := by
  rw [Mint44.windowMajorant_eq_spectralBound, Mint44.windowMajorant_eq_spectralBound,
    spectralBound_scale hlam C1 g I]

/-- DISCHARGED (PER-COLUMN SCALE-INVARIANCE, local-limit majorant): re-quoted
mint_37 discharge (the `C2·ρ` term is λ-independent by `rhoOutside_scale`). -/
theorem localLimitBound_scale {n lam : Nat} (hlam : 0 < lam) (C1 C2 : ℝ)
    (g : ThrGate n) (I : Finset (Fin n)) :
    Mint37.localLimitBound C1 C2 (Mint35.scaleGate lam g) I =
      Mint37.localLimitBound C1 C2 g I :=
  Mint37.localLimitBound_scale hlam C1 C2 g I

/-- DISCHARGED (transfer): the per-column spectral bound is a
scale-invariant statement — if it holds for `g` it holds for every positive
rescaling (both sides are invariant above). -/
theorem perColumn_scale_transfer {n lam : Nat} (hlam : 0 < lam) (C1 : ℝ)
    (g : ThrGate n)
    (h : ∀ I : Finset (Fin n),
      (gateBadSpecs g I : ℝ) ≤ Mint35.spectralBound C1 g I) :
    ∀ I : Finset (Fin n),
      (gateBadSpecs (Mint35.scaleGate lam g) I : ℝ) ≤
        Mint35.spectralBound C1 (Mint35.scaleGate lam g) I := by
  intro I
  rw [gateBadSpecs_scale hlam g I, spectralBound_scale hlam C1 g I]
  exact h I

/-- DISCHARGED (scale-behavior summary): the full componentwise table —
`W_I` scales by `λ`; `σ`, `ρ`, both majorants and `gateBadSpecs` are
exactly invariant. -/
theorem scaleBehavior_summary {n lam : Nat} (hlam : 0 < lam) (C1 C2 : ℝ)
    (g : ThrGate n) (I : Finset (Fin n)) :
    absWeightIn (Mint35.scaleGate lam g) I = lam * absWeightIn g I ∧
    Mint35.outsideL2 (Mint35.scaleGate lam g) I =
      (lam : ℝ) * Mint35.outsideL2 g I ∧
    Mint37.rhoOutside (Mint35.scaleGate lam g) I = Mint37.rhoOutside g I ∧
    Mint35.spectralBound C1 (Mint35.scaleGate lam g) I =
      Mint35.spectralBound C1 g I ∧
    Mint37.localLimitBound C1 C2 (Mint35.scaleGate lam g) I =
      Mint37.localLimitBound C1 C2 g I ∧
    gateBadSpecs (Mint35.scaleGate lam g) I = gateBadSpecs g I :=
  ⟨absWeightIn_scale g I, outsideL2_scale hlam g I, rhoOutside_scale hlam g I,
    spectralBound_scale hlam C1 g I, localLimitBound_scale hlam C1 C2 g I,
    gateBadSpecs_scale hlam g I⟩

/-- DISCHARGED (degenerate end `λ = 0`): the zero gate has `σ_J = 0`, so the
majorant collapses to the pure cap `2^{n-|I|}` — the reason every statement
above requires `0 < λ` (the corrected form is positive-scale invariance; the
`λ = 0` end is the cap branch, not the ratio branch). -/
theorem outsideL2_scaleGate_zero {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Mint35.outsideL2 (Mint35.scaleGate 0 g) I = 0 := by
  have h0 : ∀ j : Fin n, (((Mint35.scaleGate 0 g).w j : ℤ) : ℝ) = 0 := by
    intro j
    show (((0 : ℤ) * g.w j : ℤ) : ℝ) = 0
    simp
  have hsum : (∑ j ∈ Finset.univ \ I, ((Mint35.scaleGate 0 g).w j : ℝ) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [h0 j]
    ring
  unfold Mint35.outsideL2
  rw [hsum]
  exact Real.sqrt_zero

/-- DISCHARGED (degenerate end, majorant form): at `λ = 0` the spectral
majorant is the pure cap — no ratio information survives. -/
theorem spectralBound_scaleGate_zero {n : Nat} (C1 : ℝ) (g : ThrGate n)
    (I : Finset (Fin n)) :
    Mint35.spectralBound C1 (Mint35.scaleGate 0 g) I = (2 : ℝ) ^ (n - I.card) := by
  unfold Mint35.spectralBound
  simp [outsideL2_scaleGate_zero g I]

/-- REFUTED (naive scale-invariance claim): the un-normalized weighted form
`W_I · FmaxSpec` admits no uniform bound — scaling the `n = 1` dictator by
`λ` multiplies the left side by `λ` while the right side is fixed (mint_35's
`not_weightedFiberBound`, re-quoted). The `σ`-normalization above is the
correct scale-invariant replacement; the raw `W_I` dependence is NOT
scale-invariant. -/
theorem weightedForm_refuted : ¬ Mint35.WeightedFiberBound :=
  Mint35.not_weightedFiberBound

/-- DISCHARGED (kernel counterexample, explicit arithmetic): the `n = 1`
dictator at `I = univ` — doubling the gate doubles `W_I`
(`1 → 2`) while `gateBadSpecs` is unchanged. -/
theorem dictator_scale_counterexample :
    absWeightIn (Mint35.scaleGate 2 Mint35.dictGate) (Finset.univ : Finset (Fin 1)) =
      2 ∧
    absWeightIn Mint35.dictGate (Finset.univ : Finset (Fin 1)) = 1 ∧
    gateBadSpecs (Mint35.scaleGate 2 Mint35.dictGate) (Finset.univ : Finset (Fin 1)) =
      gateBadSpecs Mint35.dictGate (Finset.univ : Finset (Fin 1)) :=
  ⟨by rw [absWeightIn_scale, Mint35.absWeightIn_dictGate, mul_one],
    Mint35.absWeightIn_dictGate,
    gateBadSpecs_scale (by norm_num) _ _⟩

/-! ## 2. Average conversion: `AvgConversionStep` vs. the spectral average -/

/-- DISCHARGED (key identification): at `C2 = 0` the local-limit majorant IS
Mint35's spectral majorant, termwise (the uncapped algebra is a ring
identity inside the same cap). Hence mint_44's "larger majorant" average
residual is not a new analytic input: it is verbatim the spectral average
clause at the field's `C1`. -/
theorem spectralBound_eq_localLimitBound_zero (C1 : ℝ) {n : Nat}
    (g : ThrGate n) (I : Finset (Fin n)) :
    Mint35.spectralBound C1 g I = Mint37.localLimitBound C1 0 g I := by
  unfold Mint35.spectralBound Mint37.localLimitBound
  have hσeq : Mint37.outsideL2 g I = Mint35.outsideL2 g I := rfl
  rw [hσeq]
  split_ifs with hσ
  · rfl
  · congr 1
    ring

/-- DISCHARGED (window form of the identification, via mint_44's window form). -/
theorem windowMajorant_eq_localLimitBound_zero (C1 : ℝ) {n : Nat}
    (g : ThrGate n) (I : Finset (Fin n)) :
    Mint44.windowMajorant C1 g I = Mint37.localLimitBound C1 0 g I :=
  (Mint44.windowMajorant_eq_spectralBound C1 g I).trans
    (spectralBound_eq_localLimitBound_zero C1 g I)

/-- Mint35's spectral average clause, isolated (the exact content of
mint_44's `AvgConversionStep` at the field's `C1`). -/
def SpectralAvgClause (C1 : ℝ) : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          Mint35.spectralBound C1 g I) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- DISCHARGED (sum identification): the `k`-sum of the `C2 = 0` local-limit
majorant equals the `k`-sum of the spectral majorant, termwise. -/
theorem sum_localLimitBound_zero_eq_sum_spectralBound (C1 : ℝ) {n k : Nat}
    (g : ThrGate n) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 0 g I)
      = ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint35.spectralBound C1 g I :=
  Finset.sum_congr rfl (fun I _ => (spectralBound_eq_localLimitBound_zero C1 g I).symm)

/-- DISCHARGED (exact isolation of mint_44's residual): `AvgConversionStep C1`
is IFF the spectral average clause at `C1` — an equality of statements, not
an implication needing extra analysis. -/
theorem avgConversionStep_iff_spectralAvg (C1 : ℝ) :
    Mint44.AvgConversionStep C1 ↔ SpectralAvgClause C1 := by
  constructor
  · rintro ⟨C0, hC0, hbound⟩
    refine ⟨C0, hC0, ?_⟩
    intro n k g hk0 hkn
    have hsum := sum_localLimitBound_zero_eq_sum_spectralBound (k := k) C1 g
    rw [← hsum]
    exact hbound g hk0 hkn
  · rintro ⟨C0, hC0, hbound⟩
    refine ⟨C0, hC0, ?_⟩
    intro n k g hk0 hkn
    rw [sum_localLimitBound_zero_eq_sum_spectralBound]
    exact hbound g hk0 hkn

/-- DISCHARGED (average conversion completed): mint_35's spectral field now
implies mint_38's local-limit field outright — the pointwise transfer is
mint_44's `spectralBound_le_localLimitBound`, and the average transfer is
the termwise identification above. The mint_44 residual `AvgConversionStep`
is discharged (it is the spectral average clause itself, not an extra field). -/
theorem localLimitRestriction_of_spectralRestriction
    (h : Mint44.MissingLemma_SpectralLO_restriction) :
    Mint44.MissingLemma_LocalLimitLO_restriction := by
  obtain ⟨C1, C0, hC1, hC0, hper, havg⟩ :=
    Mint44.spectralRestriction_iff_spectralLO.mp h
  refine Mint44.localLimitRestriction_iff_localLimitLO.mpr ?_
  refine ⟨C1, 0, C0, hC1, le_refl 0, hC0, ?_, ?_⟩
  · intro n g I
    exact (hper g I).trans (Mint44.spectralBound_le_localLimitBound C1 0 (le_refl 0) g I)
  · intro n k g hk0 hkn
    rw [sum_localLimitBound_zero_eq_sum_spectralBound]
    exact havg g hk0 hkn

/-- DISCHARGED (composition): spectral field ⇒ Mint26 (via the local-limit
field just discharged and mint_44's Mint37 reduction). -/
theorem ltfWeightIndep_of_spectralRestriction
    (h : Mint44.MissingLemma_SpectralLO_restriction) :
    Mint26.MissingLemma_LTFWeightIndepRestriction :=
  Mint44.ltfWeightIndep_of_localLimitRestriction
    (localLimitRestriction_of_spectralRestriction h)

/-! ## B3 transport (re-proved; mint_40's `powersetCard k ↔ {S // card = k}`) -/

/-- B3 (averaging form): the `k`-subset sum equals the subtype sum — the
transport mint_40 uses to apply the Kane–Williams lemma at
`Ω = {S // card = k}`. Re-proved (no cslib import in this file). -/
theorem sum_powersetCard_eq_sum_subtype {n k : Nat} (F : Finset (Fin n) → ℝ) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), F I)
      = ∑ ω : {S : Finset (Fin n) // S.card = k}, F ω.val := by
  apply Finset.sum_bij (fun I hI => ⟨I, (Finset.mem_powersetCard.mp hI).2⟩)
  · intro I _
    exact Finset.mem_univ _
  · intro I₁ _ I₂ _ h
    exact congrArg Subtype.val h
  · intro ω _
    exact ⟨ω.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ω.property⟩,
      Subtype.ext rfl⟩
  · intro I _
    rfl

/-- B3 corollary: the `AvgConversionStep` sum in subtype form (the shape for
comparing against mint_40's discharged Kane–Williams average). -/
theorem avgStep_sum_eq_subtype (C1 : ℝ) {n k : Nat} (g : ThrGate n) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 0 g I)
      = ∑ ω : {S : Finset (Fin n) // S.card = k},
        Mint37.localLimitBound C1 0 g ω.val :=
  sum_powersetCard_eq_sum_subtype _

/-! ## Trivial regime (unconditional) -/

/-- DISCHARGED (trivial regime, generic): any majorant bounded by the total
`2^{n-k}` sums to `≤ choose·2^{n-k}`, and `k/√n ≥ 1` yields the Mint26 form
with `C0 = 1` when `√n ≤ k` (mint_35's `sum_gateBadSpecs_le_of_large` shape,
abstracted to an arbitrary majorant). -/
theorem sum_le_of_le_total {n k : Nat} (F : Finset (Fin n) → ℝ)
    (hg : ∀ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      F I ≤ (2 : ℝ) ^ (n - k))
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), F I)
      ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  have hsqrtPos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  have hfrac : (1 : ℝ) ≤ (k : ℝ) / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrtPos]
    simpa using hlarge
  have h1 : (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), F I)
      ≤ ((n.choose k : ℕ) : ℝ) * (2 : ℝ) ^ (n - k) := by
    have h2 := Finset.sum_le_card_nsmul _ _ ((2 : ℝ) ^ (n - k)) hg
    rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
  refine h1.trans ?_
  calc ((n.choose k : ℕ) : ℝ) * (2 : ℝ) ^ (n - k)
      = 1 * (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by ring
    _ ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
        have hmul : (1 : ℝ) * (2 : ℝ) ^ (n - k) ≤
            ((k : ℝ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (n - k) :=
          mul_le_mul_of_nonneg_right hfrac (by positivity)
        calc 1 * (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)
            = ((1 : ℝ) * (2 : ℝ) ^ (n - k)) * ((n.choose k : ℕ) : ℝ) := by ring
          _ ≤ (((k : ℝ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (n - k)) *
              ((n.choose k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
              (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by ring

/-- DISCHARGED: the local-limit majorant is capped by the total (each branch
of the definition). -/
theorem localLimitBound_le_total (C1 C2 : ℝ) {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    Mint37.localLimitBound C1 C2 g I ≤ (2 : ℝ) ^ (n - I.card) := by
  unfold Mint37.localLimitBound
  split_ifs with _
  · exact le_refl _
  · exact min_le_left _ _

/-- DISCHARGED (trivial-regime corollary): `AvgConversionStep` in the
`√n ≤ k` regime with `C0 = 1` — no analytic input. -/
theorem avgConversionStep_trivial_regime (C1 : ℝ) {n k : Nat} (g : ThrGate n)
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 0 g I)
      ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  apply sum_le_of_le_total _ _ hk0 hkn hlarge
  intro I hI
  have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
  have h := localLimitBound_le_total C1 0 g I
  rwa [hkI] at h

/-- DISCHARGED (large-majorant trivial regime): the full `C1, C2` local-limit
majorant average in the `√n ≤ k` regime with `C0 = 1`. -/
theorem largerMajorantAvg_trivial_regime (C1 C2 : ℝ) {n k : Nat} (g : ThrGate n)
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 C2 g I)
      ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  apply sum_le_of_le_total _ _ hk0 hkn hlarge
  intro I hI
  have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
  have h := localLimitBound_le_total C1 C2 g I
  rwa [hkI] at h

/-! ## The genuinely larger majorant (`C2 > 0`): Stein-ratio average -/

/-- DISCHARGED (pointwise `ρ ≤ 1`): the Stein ratio never exceeds 1
(`|w_j|³ ≤ σ·w_j²` termwise since `|w_j| ≤ σ_J` for `j ∉ I`, summed to
`L3 ≤ σ³`). Gives the trivial-regime Stein average but not the `k/√n`
factor in the `k < √n` regime. -/
theorem rhoOutside_le_one {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Mint37.rhoOutside g I ≤ 1 := by
  unfold Mint37.rhoOutside
  split_ifs with hσ
  · exact zero_le_one
  · have hterm : ∀ j ∈ Finset.univ \ I,
        |(g.w j : ℝ)| ^ 3 ≤ Mint37.outsideL2 g I * ((g.w j : ℝ) ^ 2) := by
      intro j hj
      have hsq : (g.w j : ℝ) ^ 2 ≤
          (∑ j' ∈ Finset.univ \ I, (g.w j' : ℝ) ^ 2) :=
        Finset.single_le_sum (fun j' _ => sq_nonneg (g.w j' : ℝ)) hj
      have habs : |(g.w j : ℝ)| ≤ Mint37.outsideL2 g I := by
        rw [Mint37.outsideL2_eq]
        have h : |(g.w j : ℝ)| = Real.sqrt ((g.w j : ℝ) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
        rw [h]
        exact Real.sqrt_le_sqrt hsq
      have hsq2 : |(g.w j : ℝ)| ^ 2 = ((g.w j : ℝ)) ^ 2 := sq_abs _
      calc |(g.w j : ℝ)| ^ 3 = |(g.w j : ℝ)| * ((g.w j : ℝ)) ^ 2 := by
            rw [← hsq2]
            ring
        _ ≤ Mint37.outsideL2 g I * ((g.w j : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right habs (sq_nonneg _)
    have hsum : (∑ j ∈ Finset.univ \ I, |(g.w j : ℝ)| ^ 3)
        ≤ Mint37.outsideL2 g I * (∑ j ∈ Finset.univ \ I, (g.w j : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    have hσsq : (Mint37.outsideL2 g I) ^ 2 =
        ∑ j ∈ Finset.univ \ I, (g.w j : ℝ) ^ 2 := by
      rw [Mint37.outsideL2_eq,
        Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    have hσpos : (0 : ℝ) < Mint37.outsideL2 g I :=
      lt_of_le_of_ne (Real.sqrt_nonneg _)
        (Ne.symm hσ)
    unfold Mint37.l3Outside
    rw [div_le_iff₀ (pow_pos hσpos 3), one_mul]
    calc (∑ j ∈ Finset.univ \ I, |(g.w j : ℝ)| ^ 3)
        ≤ Mint37.outsideL2 g I * (∑ j ∈ Finset.univ \ I, (g.w j : ℝ) ^ 2) := hsum
      _ = (Mint37.outsideL2 g I) ^ 3 := by rw [← hσsq]; ring

/-- DISCHARGED (trivial-regime Stein average): `Σ ρ ≤ choose` plus
`k/√n ≥ 1` gives the `RhoAverageField` bound with `Cρ = 1` in the `√n ≤ k`
regime. -/
theorem rhoAverage_trivial_regime {n k : Nat} (g : ThrGate n)
    (hk0 : 0 < k) (hkn : k ≤ n)
    (hlarge : Real.sqrt (n : ℝ) ≤ (k : ℝ)) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hk0 hkn)
  have hsqrtPos : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
  have hfrac : (1 : ℝ) ≤ (k : ℝ) / Real.sqrt (n : ℝ) := by
    rw [le_div_iff₀ hsqrtPos]
    simpa using hlarge
  have h1 : (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I)
      ≤ ((n.choose k : ℕ) : ℝ) * (1 : ℝ) := by
    have h2 := Finset.sum_le_card_nsmul
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))) _ (1 : ℝ)
      (fun I _ => rhoOutside_le_one g I)
    rwa [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h2
  refine h1.trans ?_
  calc ((n.choose k : ℕ) : ℝ) * (1 : ℝ)
      = ((n.choose k : ℕ) : ℝ) := by ring
    _ ≤ 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) := by
        calc ((n.choose k : ℕ) : ℝ)
            = 1 * ((n.choose k : ℕ) : ℝ) := by ring
          _ ≤ ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
          _ = 1 * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ) := by ring

/-- NAMED FIELD (exact Stein-average residual): the `k`-average of the
Berry-Esseen/Stein ratio over live sets of size `k`. This is the ONLY
component of the larger (`C2 > 0`) majorant average not covered by the
`C2 = 0` (spectral) identification, the closed Kane–Williams average, or the
trivial regime. It is where a Jensen/power-mean step would be needed and
where none is available: `ρ_J = L3_J / σ_J³` is neither concave nor convex
in the restricted weights, and `x ↦ x^{-3/2}` is convex, so Jensen bounds
`E[σ^{-3}]` from BELOW (wrong direction); closing the gap needs a
power-mean comparison between `E[L3/σ³]` and `E[L3]/E[σ³]` (Jensen gap),
which is exactly this field. Trivial regime `√n ≤ k` discharged above. -/
def RhoAverageField : Prop :=
  ∃ Cρ : ℝ, 0 ≤ Cρ ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          Mint37.rhoOutside g I) ≤
        Cρ * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ)

/-- DISCHARGED (pointwise split): the larger majorant is at most the spectral
one plus the Stein penalty — `min T (u + v) ≤ min T u + v` for `v ≥ 0`,
with the uncapped algebra a ring identity. -/
theorem localLimitBound_le_add_rho (C1 C2 : ℝ) (hC2 : 0 ≤ C2) {n : Nat}
    (g : ThrGate n) (I : Finset (Fin n)) :
    Mint37.localLimitBound C1 C2 g I ≤
      Mint37.localLimitBound C1 0 g I +
        C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - I.card) := by
  have hρ := Mint37.rhoOutside_nonneg g I
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ (n - I.card) := by positivity
  have hmin : ∀ (T u v : ℝ), 0 ≤ v → min T (u + v) ≤ min T u + v := by
    intro T u v hv
    rcases le_total T u with hT2 | hT2
    · have h1 : min T (u + v) ≤ T := min_le_left T (u + v)
      have h2 : T ≤ min T u + v := by
        rw [min_eq_left hT2]
        exact le_add_of_nonneg_right hv
      exact h1.trans h2
    · rw [min_eq_right hT2]
      exact min_le_right T (u + v)
  unfold Mint37.localLimitBound
  split_ifs with hσ
  · exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hC2 hρ) hT)
  · have hv : (0 : ℝ) ≤ C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - I.card) :=
      mul_nonneg (mul_nonneg hC2 hρ) hT
    have heq : (C1 * ((1 + (absWeightIn g I : ℝ) / Mint37.outsideL2 g I) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) +
          C2 * Mint37.rhoOutside g I) * (2 : ℝ) ^ (n - I.card)
        = (C1 * ((1 + (absWeightIn g I : ℝ) / Mint37.outsideL2 g I) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) +
          0 * Mint37.rhoOutside g I) * (2 : ℝ) ^ (n - I.card)
          + C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - I.card) := by ring
    rw [heq]
    exact hmin ((2 : ℝ) ^ (n - I.card))
      ((C1 * ((1 + (absWeightIn g I : ℝ) / Mint37.outsideL2 g I) /
          Real.sqrt (((suppOutside g I).card : ℝ) + 1)) +
        0 * Mint37.rhoOutside g I) * (2 : ℝ) ^ (n - I.card))
      (C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - I.card)) hv

/-- DISCHARGED (summed split): the larger-majorant average is at most the
`C2 = 0` average plus `C2` times the (unscaled) Stein-ratio average. -/
theorem sum_localLimitBound_le_add_rho (C1 C2 : ℝ) (hC2 : 0 ≤ C2)
    {n k : Nat} (g : ThrGate n) :
    (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 C2 g I)
      ≤ (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          Mint37.localLimitBound C1 0 g I)
        + C2 * ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            Mint37.rhoOutside g I) * (2 : ℝ) ^ (n - k)) := by
  have step : ∀ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      Mint37.localLimitBound C1 C2 g I
        ≤ Mint37.localLimitBound C1 0 g I
          + C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - k) := by
    intro I hI
    have hkI : I.card = k := (Finset.mem_powersetCard.mp hI).2
    have h := localLimitBound_le_add_rho C1 C2 hC2 g I
    rwa [hkI] at h
  refine (Finset.sum_le_sum step).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]

/-- DISCHARGED modulo the two named average fields (exact residual
decomposition): the larger-majorant average follows from `AvgConversionStep`
(= spectral average, discharged via the spectral field) plus
`RhoAverageField`, with constant `C0a + C2·Cρ`. The Stein/Jensen gap is the
SOLE remaining analytic input for `C2 > 0`. -/
theorem largerMajorantAvg_of_fields {C1 C2 : ℝ} (hC2 : 0 ≤ C2)
    (hstep : Mint44.AvgConversionStep C1) (hrho : RhoAverageField) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
        (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            Mint37.localLimitBound C1 C2 g I) ≤
          C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
            (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  obtain ⟨C0a, hC0a, hab⟩ := hstep
  obtain ⟨Cρ, hCρ, hρ⟩ := hrho
  refine ⟨C0a + C2 * Cρ, add_nonneg hC0a (mul_nonneg hC2 hCρ), ?_⟩
  intro n k g hk0 hkn
  refine (sum_localLimitBound_le_add_rho C1 C2 hC2 g).trans ?_
  have h2 : C2 * ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.rhoOutside g I) * (2 : ℝ) ^ (n - k))
      ≤ C2 * ((Cρ * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ)) *
          (2 : ℝ) ^ (n - k)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hρ g hk0 hkn) (by positivity)) hC2
  have heq : C0a * ((k : ℝ) / Real.sqrt (n : ℝ)) * (2 : ℝ) ^ (n - k) *
          ((n.choose k : ℕ) : ℝ)
        + C2 * ((Cρ * ((k : ℝ) / Real.sqrt (n : ℝ)) * ((n.choose k : ℕ) : ℝ)) *
          (2 : ℝ) ^ (n - k))
      = (C0a + C2 * Cρ) * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by ring
  exact (add_le_add (hab g hk0 hkn) h2).trans_eq heq

/-- DISCHARGED (local-limit field modulo `RhoAverageField`): the full
mint_38 local-limit field for `C2 > 0` follows from the spectral field
(handling the `C2 = 0` total) plus the Stein average — the only remaining
gap for the larger majorant, isolated as `RhoAverageField`. -/
theorem localLimitRestriction_of_spectral_and_rhoField
    (h : Mint44.MissingLemma_SpectralLO_restriction)
    (hrho : RhoAverageField) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∃ C1 C0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C0 ∧
      (∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
        (gateBadSpecs g I : ℝ) ≤ Mint37.localLimitBound C1 C2 g I) ∧
      ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
        (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            Mint37.localLimitBound C1 C2 g I) ≤
          C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
            (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  obtain ⟨C1, C0, hC1, hC0, hper, havg⟩ :=
    Mint44.spectralRestriction_iff_spectralLO.mp h
  have hstep : Mint44.AvgConversionStep C1 :=
    (avgConversionStep_iff_spectralAvg C1).mpr ⟨C0, hC0, havg⟩
  obtain ⟨C0', hC0', hab⟩ := largerMajorantAvg_of_fields hC2 hstep hrho
  refine ⟨C1, C0', hC1, hC0', ?_, hab⟩
  intro n g I
  exact (hper g I).trans (Mint44.spectralBound_le_localLimitBound C1 C2 hC2 g I)

/-- Verdict record for Mint50. -/
theorem mint50_verdict : True := by trivial

#print axioms absWeightIn_scale
#print axioms gateBadSpecs_scale
#print axioms outsideL2_scale
#print axioms rhoOutside_scale
#print axioms spectralRatio_scale
#print axioms spectralBound_scale
#print axioms windowMajorant_scale
#print axioms localLimitBound_scale
#print axioms perColumn_scale_transfer
#print axioms scaleBehavior_summary
#print axioms outsideL2_scaleGate_zero
#print axioms spectralBound_scaleGate_zero
#print axioms weightedForm_refuted
#print axioms dictator_scale_counterexample
#print axioms spectralBound_eq_localLimitBound_zero
#print axioms windowMajorant_eq_localLimitBound_zero
#print axioms sum_localLimitBound_zero_eq_sum_spectralBound
#print axioms avgConversionStep_iff_spectralAvg
#print axioms localLimitRestriction_of_spectralRestriction
#print axioms ltfWeightIndep_of_spectralRestriction
#print axioms sum_powersetCard_eq_sum_subtype
#print axioms avgStep_sum_eq_subtype
#print axioms sum_le_of_le_total
#print axioms localLimitBound_le_total
#print axioms avgConversionStep_trivial_regime
#print axioms largerMajorantAvg_trivial_regime
#print axioms rhoOutside_le_one
#print axioms rhoAverage_trivial_regime
#print axioms localLimitBound_le_add_rho
#print axioms sum_localLimitBound_le_add_rho
#print axioms largerMajorantAvg_of_fields
#print axioms localLimitRestriction_of_spectral_and_rhoField
#print axioms mint50_verdict

end Mint50

end FrontierB3bMint
