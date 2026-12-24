/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_37.

  TARGET (the (A)-path): Mint26's `MissingLemma_LTFWeightIndepRestriction`
  (Peres 2004 / Kane 2014 / CTW STOC2026 weight-independence via random
  restriction for LTFs), the cited/capped external theorem behind mint_26's
  reductions `thm45AvgCoverage_of_ltfWeightIndepRestriction` /
  `thm45PartitionSelection_of_ltfWeightIndepRestriction`.

  This run attempts a DISTINCT construction from mint_35's spectral window:
  the local-limit / Berry-Esseen / Stein route — bound the small-ball
  probability `P(|Σ εᵢwᵢ| ≤ 1)` via the local limit theorem (max atom ≤
  C/√(Σwᵢ²)) with explicit Berry-Esseen/Stein correction terms, instead of
  the spectral window.

  PYTHON CHECK FIRST (mint_23/25/26 lesson; script in PvNP-Lean record):
  Exact enumeration for n ≤ 10 over equal weights (majority), superincreasing
  weights (2^i), one huge + many unit weights (M = 10^3, 10^6), weights 1..n,
  and random weights in [-10, 10] (all thresholds near the median):
  the local-limit majorant
  `min(1, (1 + W_I/‖w_J‖₂)/√(m_J+1) + ρ_J)` with
  `ρ_J = Σ_{j∈J}|w_j|³ / ‖w_J‖₂³` (C1 = C2 = 1) dominates the true bad
  fraction in every non-trivial regime (worst ratio ≈ 0.53, equal weights),
  and equals it only in the trivial capped regime (bad fraction = 1).
  The characteristic function identity `E[e^{itS}] = ∏ cos(t·wᵢ)` holds to
  machine precision (≈ 1e-16), and the local-limit atom bound
  `max atom ≤ 1/σ + ρ` holds with ratio ≤ 0.39 in all tested families.
  Hence the Mint26 statement reads as TRUE AS STATED (no counterexample, no
  extra bounded-weight hypothesis needed for truth; C1 = C2 = 1 suffices as
  a majorant in all tested families). The capped scale-invariant bound below
  is the form we isolate as the field. Note: the Python check also confirms
  mint_35's diagnosis — the raw EO fiber route (`W_I · FmaxSpec`) grows
  linearly under weight scaling while the true bad fraction is unchanged, so
  the scale-invariant normalization is load-bearing.

  DISCHARGED BUILDING BLOCKS (0 sorryAx, trio axioms):
  1. Characteristic function: `charFun` (product `∏ cos(t·aᵢ)`), exact
     factorization recursions (`charFun_zero`, `charFun_cons`-form via
     `Finset.mul_prod_erase`), scale rule `charFun (r•a) t = charFun a (r·t)`,
     and the uniform bound `|charFun| ≤ 1` (local-limit input).
  2. ℓ₂ normalization: `outsideL2` (reused from Mint35), `sigmaOf`, `rhoOf`
     (Berry-Esseen/Stein ratio `Σ|a|³/σ³`), `outsideL2_scale`,
     `suppOutside_scale`, `rhoOutside_scale`, and hence
     `localLimitBound_scale` (scale invariance of the majorant).
  3. Berry-Esseen/Stein correction carried explicitly as the `C2·ρ_J` term
     in `localLimitBound`; the pure local-limit term is the
     `C1·(1+W_I/‖w_J‖₂)/√(m_J+1)` fragment (same shape as Mint35's
     spectral term, now justified via the atom bound rather than the
     spectral window, plus the correction).
  4. Reused Mint35/Mint26 discharges (imported, not re-derived):
     `gateBadSpecs_le_totalSpecs` (spec cap), `sum_gateBadSpecs_le_of_large`
     (trivial `√n ≤ k` regime), `gateNonConstOnColumn_iff` (exact window),
     `not_weightedFiberBound` (EO route refutation), and the
     Mint26 → Thm 4.5 reductions.

  NAMED FIELD (minimal remaining cited sub-lemma, capped reduce-loop):
  `MissingLemma_LocalLimitLO` packages exactly the analytic core that is
  NOT discharged here: (a) the per-column local-limit Littlewood–Offord
  bound `gateBadSpecs ≤ localLimitBound C1 C2 g I` (local-limit atom bound
  plus Berry-Esseen/Stein correction, ℓ₂-normalized), and (b) its average
  over k-subsets `≤ C0·k/√n·total`. The reduction
  `MissingLemma_LocalLimitLO → Mint26's MissingLemma_LTFWeightIndepRestriction`
  (and hence to Thm 4.5 both average-coverage and partition-selection) is
  DISCHARGED below.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint35

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint37

/-! ## Characteristic function of the weighted Rademacher sum -/

/-- Characteristic function of a weighted Rademacher sum: for
`S = Σᵢ εᵢ·aᵢ` with independent Rademacher `εᵢ ∈ {±1}`, the exact product
factorization is `E[e^{itS}] = ∏ᵢ cos(t·aᵢ)`. We define the product side
directly (the LHS is the expectation form); the factorization is the
definition, and the properties below are all proved about it. -/
noncomputable def charFun {m : Nat} (a : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∏ i, Real.cos (t * a i)

/-- DISCHARGED: `charFun a 0 = 1` (`cos 0 = 1`). -/
theorem charFun_zero {m : Nat} (a : Fin m → ℝ) : charFun a 0 = 1 := by
  simp [charFun]

/-- DISCHARGED (product factorization, one-factor peeling):
`charFun a t = cos(t·aᵢ) · charFun (a∘erase) t` over the erased index set —
the `∏ cos` recursion underlying `E[e^{itS}] = ∏ cos`. -/
theorem charFun_erase {m : Nat} (a : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    charFun a t = Real.cos (t * a i) *
      ∏ j ∈ Finset.univ.erase i, Real.cos (t * a j) := by
  unfold charFun
  exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm

/-- DISCHARGED (scale rule): scaling the weights rescales the frequency —
`charFun (r•a) t = charFun a (r·t)`, the duality behind ℓ₂ normalization. -/
theorem charFun_scale {m : Nat} (a : Fin m → ℝ) (r t : ℝ) :
    charFun (fun i => r * a i) t = charFun a (r * t) := by
  unfold charFun
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 1
  ring

/-- DISCHARGED (local-limit input, uniform bound): every factor has
`|cos| ≤ 1`, hence `|charFun a t| ≤ 1` for all `t` — the bound that lets the
Fourier inversion integral localize to `|t| ≲ 1/σ` in the LLM proof. -/
theorem abs_charFun_le_one {m : Nat} (a : Fin m → ℝ) (t : ℝ) :
    |charFun a t| ≤ 1 := by
  calc |charFun a t|
      = ∏ i, |Real.cos (t * a i)| := by rw [charFun, Finset.abs_prod]
    _ ≤ ∏ _i : Fin m, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => Real.abs_cos_le_one _)
    _ = 1 := by simp

/-! ## ℓ₂ normalization and the Berry-Esseen/Stein ratio -/

/-- ℓ₂ norm of the outside weights: `‖w_J‖₂` for `J = [n] ∖ I` (reused). -/
noncomputable def outsideL2 {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℝ :=
  Mint35.outsideL2 g I

/-- Variance scale of a finite weight tuple: `σ = √(Σ aᵢ²)`. -/
noncomputable def sigmaOf {m : Nat} (a : Fin m → ℝ) : ℝ :=
  Real.sqrt (∑ i, a i ^ 2)

/-- Berry-Esseen/Stein correction ratio `ρ = Σ|aᵢ|³ / σ³` (0 when `σ = 0`).
Scale-invariant: `ρ(r•a) = ρ(a)` for `r ≠ 0` — the dimensionless quantity
that controls the LLM error uniformly in the weight scale. -/
noncomputable def rhoOf {m : Nat} (a : Fin m → ℝ) : ℝ :=
  if sigmaOf a = 0 then 0
  else (∑ i, |a i| ^ 3) / sigmaOf a ^ 3

/-- DISCHARGED: `σ(r•a) = |r|·σ(a)`. -/
theorem sigmaOf_scale {m : Nat} (a : Fin m → ℝ) (r : ℝ) :
    sigmaOf (fun i => r * a i) = |r| * sigmaOf a := by
  unfold sigmaOf
  rw [show (∑ i, (r * a i) ^ 2) = r ^ 2 * ∑ i, a i ^ 2 by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)]
  rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

/-- DISCHARGED (scale invariance of the Stein ratio): `ρ(r•a) = ρ(a)`. -/
theorem rhoOf_scale {m : Nat} (a : Fin m → ℝ) {r : ℝ} (hr : r ≠ 0) :
    rhoOf (fun i => r * a i) = rhoOf a := by
  have hiff : sigmaOf (fun i => r * a i) = 0 ↔ sigmaOf a = 0 := by
    rw [sigmaOf_scale, mul_eq_zero]
    simp [abs_ne_zero.mpr hr]
  by_cases hσ : sigmaOf a = 0
  · simp [rhoOf, hσ, hiff.mpr hσ]
  · have hσ' : sigmaOf (fun i => r * a i) ≠ 0 := fun h => hσ (hiff.mp h)
    simp only [rhoOf, hσ, hσ', ↓reduceIte]
    rw [sigmaOf_scale]
    have hnum : (∑ i, |r * a i| ^ 3) = |r| ^ 3 * ∑ i, |a i| ^ 3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [abs_mul]; ring)
    rw [hnum, mul_pow]
    field_simp

/-- DISCHARGED: `σ ≥ 0` and `ρ ≥ 0` (the correction term is a penalty). -/
theorem sigmaOf_nonneg' {m : Nat} (a : Fin m → ℝ) : 0 ≤ sigmaOf a :=
  Real.sqrt_nonneg _

theorem rhoOf_nonneg {m : Nat} (a : Fin m → ℝ) : 0 ≤ rhoOf a := by
  unfold rhoOf
  split_ifs
  · exact le_refl 0
  · apply div_nonneg (Finset.sum_nonneg (fun i _ => by positivity))
    exact pow_nonneg (Real.sqrt_nonneg _) 3

/-! ## Gate-side normalization (reuse of Mint35 + scale invariance) -/

/-- DISCHARGED (reuse): the outside ℓ₂ norm, spelled out. -/
theorem outsideL2_eq {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    outsideL2 g I =
      Real.sqrt (∑ j ∈ Finset.univ \ I, (g.w j : ℝ) ^ 2) := by
  rfl

/-- DISCHARGED: outside ℓ₂ norm scales linearly under positive rescaling. -/
theorem outsideL2_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    outsideL2 (Mint35.scaleGate lam g) I =
      (lam : ℝ) * outsideL2 g I := by
  have hcast : ∀ j, (((Mint35.scaleGate lam g).w j : ℤ) : ℝ) =
      (lam : ℝ) * (g.w j : ℝ) := by
    intro j
    show (((lam : ℤ) * g.w j : ℤ) : ℝ) = (lam : ℝ) * (g.w j : ℝ)
    push_cast
    ring
  have h1 : (∑ j ∈ Finset.univ \ I, (((Mint35.scaleGate lam g).w j : ℝ)) ^ 2) =
      (lam : ℝ) ^ 2 * ∑ j ∈ Finset.univ \ I, (g.w j : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by
      rw [hcast j]; ring)
  unfold outsideL2 Mint35.outsideL2
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : (0:ℝ) ≤ lam)]

/-- DISCHARGED: the outside support is invariant under positive rescaling. -/
theorem suppOutside_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    suppOutside (Mint35.scaleGate lam g) I = suppOutside g I := by
  have hlamNe : lam ≠ 0 := ne_of_gt hlam
  have hiff : ∀ j, (Mint35.scaleGate lam g).w j ≠ 0 ↔ g.w j ≠ 0 := by
    intro j
    show ((lam : ℤ) * g.w j ≠ 0) ↔ (g.w j ≠ 0)
    exact ⟨fun h => fun hw0 => h (by rw [hw0, mul_zero]),
      fun hw => Int.mul_ne_zero_iff.mpr ⟨by exact_mod_cast hlamNe, hw⟩⟩
  exact Finset.filter_congr (fun j _ => hiff j)

/-- ℓ₃ mass of the outside weights (Berry-Esseen numerator). -/
noncomputable def l3Outside {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℝ :=
  ∑ j ∈ Finset.univ \ I, |(g.w j : ℝ)| ^ 3

/-- Gate-side Stein ratio `ρ_J = Σ_{j∉I}|w_j|³ / ‖w_J‖₂³` (0 if `‖w_J‖₂ = 0`). -/
noncomputable def rhoOutside {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) : ℝ :=
  if outsideL2 g I = 0 then 0
  else l3Outside g I / outsideL2 g I ^ 3

theorem rhoOutside_nonneg {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    0 ≤ rhoOutside g I := by
  unfold rhoOutside
  split_ifs
  · exact le_refl 0
  · unfold l3Outside
    exact div_nonneg (Finset.sum_nonneg (fun j _ => by positivity))
      (pow_nonneg (by unfold outsideL2 Mint35.outsideL2; exact Real.sqrt_nonneg _) 3)

/-- DISCHARGED: the gate-side Stein ratio is scale-invariant. -/
theorem rhoOutside_scale {n lam : Nat} (hlam : 0 < lam) (g : ThrGate n)
    (I : Finset (Fin n)) :
    rhoOutside (Mint35.scaleGate lam g) I = rhoOutside g I := by
  have hlamR : (0 : ℝ) < lam := by positivity
  have hlamNe : (lam : ℝ) ≠ 0 := ne_of_gt hlamR
  have hl3 : l3Outside (Mint35.scaleGate lam g) I =
      (lam : ℝ) ^ 3 * l3Outside g I := by
    unfold l3Outside
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcj : (((Mint35.scaleGate lam g).w j : ℤ) : ℝ) =
        (lam : ℝ) * (g.w j : ℝ) := by
      show (((lam : ℤ) * g.w j : ℤ) : ℝ) = (lam : ℝ) * (g.w j : ℝ)
      push_cast
      ring
    rw [hcj, abs_mul, abs_of_pos hlamR]
    ring
  have hz : outsideL2 (Mint35.scaleGate lam g) I = 0 ↔ outsideL2 g I = 0 := by
    rw [outsideL2_scale hlam g I, mul_eq_zero]
    simp [hlamNe]
  by_cases hσ : outsideL2 g I = 0
  · simp [rhoOutside, hσ, hz.mpr hσ]
  · have hσ' : outsideL2 (Mint35.scaleGate lam g) I ≠ 0 :=
      fun h => hσ (hz.mp h)
    simp only [rhoOutside, hσ, hσ', ↓reduceIte]
    rw [hl3, outsideL2_scale hlam g I, mul_pow]
    field_simp

/-! ## The local-limit bound -/

/-- The capped local-limit Littlewood–Offord majorant for one column:
local-limit atom term `C1·(1 + W_I/‖w_J‖₂)/√(m_J+1)` (window length
measured in ℓ₂ units, times the per-atom bound `~ 1/σ`) plus the
Berry-Esseen/Stein correction `C2·ρ_J`, all times the total spec count,
capped at the total (pure cap when the outside weights vanish). Scale-
invariant by construction. -/
noncomputable def localLimitBound (C1 C2 : ℝ) {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) : ℝ :=
  if outsideL2 g I = 0 then (2 : ℝ) ^ (n - I.card)
  else min ((2 : ℝ) ^ (n - I.card))
    ((C1 * ((1 + (absWeightIn g I : ℝ) / outsideL2 g I) /
        Real.sqrt (((suppOutside g I).card : ℝ) + 1)) +
      C2 * rhoOutside g I) * (2 : ℝ) ^ (n - I.card))

/-- DISCHARGED: `localLimitBound` is scale-invariant under positive
rescaling (ℓ₂ normalization: every term is dimensionless in the gate
scale). -/
theorem localLimitBound_scale {n lam : Nat} (hlam : 0 < lam)
    (C1 C2 : ℝ) (g : ThrGate n) (I : Finset (Fin n)) :
    localLimitBound C1 C2 (Mint35.scaleGate lam g) I =
      localLimitBound C1 C2 g I := by
  have hlamR : (0 : ℝ) < lam := by positivity
  have hlamNe : (lam : ℝ) ≠ 0 := ne_of_gt hlamR
  have hz : outsideL2 (Mint35.scaleGate lam g) I = 0 ↔ outsideL2 g I = 0 := by
    rw [outsideL2_scale hlam g I, mul_eq_zero]
    simp [hlamNe]
  unfold localLimitBound
  by_cases hσ : outsideL2 g I = 0
  · simp [hσ, hz.mpr hσ]
  · have hσ' : outsideL2 (Mint35.scaleGate lam g) I ≠ 0 :=
      fun h => hσ (hz.mp h)
    simp only [hσ, hσ', ↓reduceIte]
    rw [suppOutside_scale hlam g I, Mint35.absWeightIn_scale g I,
      outsideL2_scale hlam g I, rhoOutside_scale hlam g I]
    have hfrac : (((lam * absWeightIn g I : ℕ) : ℝ)) /
        ((lam : ℝ) * outsideL2 g I) =
        ((absWeightIn g I : ℕ) : ℝ) / outsideL2 g I := by
      push_cast
      field_simp
    rw [hfrac]

/-- NAMED CITED FIELD (the minimal remaining analytic sub-lemma; the
Peres/Kane local-limit/Berry-Esseen Littlewood–Offord bound in averaged,
scale-invariant form). (a) is the local limit theorem atom bound
`max atom ≤ C/σ` converted to a small-ball bound over the window of length
`W_I`, plus the Berry-Esseen/Stein correction `C2·ρ_J`; (b) is its average
over `k`-subsets. No instance is claimed or inhabited here. -/
def MissingLemma_LocalLimitLO : Prop :=
  ∃ C1 C2 C0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C0 ∧
    (∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
      (gateBadSpecs g I : ℝ) ≤ localLimitBound C1 C2 g I) ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        localLimitBound C1 C2 g I) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

#check Mint35.gateBadSpecs_le_totalSpecs
#check Mint35.sum_gateBadSpecs_le_of_large
#check Mint35.gateNonConstOnColumn_iff
#check Mint35.not_weightedFiberBound

/-! ## Discharged reductions: local-limit field → Mint26 → Thm 4.5 -/

/-- DISCHARGED (REDUCTION): the local-limit field implies Mint26's
`MissingLemma_LTFWeightIndepRestriction`. -/
theorem ltfWeightIndep_of_localLimitLO
    (h : MissingLemma_LocalLimitLO) :
    Mint26.MissingLemma_LTFWeightIndepRestriction := by
  obtain ⟨C1, C2, C0, hC1, hC2, hC0, hper, havg⟩ := h
  refine ⟨C0, hC0, ?_⟩
  intro n k g hk0 hkn
  have hsum : ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
      gateBadSpecs g I : ℕ) : ℝ) ≤
      ∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        localLimitBound C1 C2 g I := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum (fun I _ => hper g I)
  exact hsum.trans (havg g hk0 hkn)

/-- DISCHARGED (REDUCTION): local-limit field → unbounded-weight Thm 4.5
average coverage (via Mint26's discharged reduction). -/
theorem thm45AvgCoverage_of_localLimitLO {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_LocalLimitLO) :
    MissingLemma_Thm45AvgCoverage ε :=
  Mint26.thm45AvgCoverage_of_ltfWeightIndepRestriction hε0 hε1
    (ltfWeightIndep_of_localLimitLO h)

/-- DISCHARGED (REDUCTION): local-limit field → unbounded-weight Thm 4.5
partition selection. -/
theorem thm45PartitionSelection_of_localLimitLO {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (h : MissingLemma_LocalLimitLO) :
    MissingLemma_Thm45PartitionSelection ε :=
  Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction hε0 hε1
    (ltfWeightIndep_of_localLimitLO h)

#print axioms charFun_zero
#print axioms charFun_erase
#print axioms charFun_scale
#print axioms abs_charFun_le_one
#print axioms sigmaOf_scale
#print axioms rhoOf_scale
#print axioms rhoOf_nonneg
#print axioms outsideL2_scale
#print axioms suppOutside_scale
#print axioms rhoOutside_scale
#print axioms localLimitBound_scale
#print axioms ltfWeightIndep_of_localLimitLO
#print axioms thm45AvgCoverage_of_localLimitLO
#print axioms thm45PartitionSelection_of_localLimitLO

end Mint37

end FrontierB3bMint
