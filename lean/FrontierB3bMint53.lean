/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_53
  (Mathlib convex-rpow Jensen / power-mean import for Mint50's
  `RhoAverageField` — verdict: Jensen direction is WRONG for the needed
  upper bound; chain discharged modulo the corrected named field).

  CORRECTION TO THE TASK PREMISE (kernel-checked against Mathlib v4.37.0):
  `Real.convexOn_rpow` is NOT the Mathlib name, and root `convexOn_rpow`
  covers only `1 ≤ p` (Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean,
  line 213) — it does NOT cover `p ≤ 0`, so `p = -3/2` is NOT in its scope.
  Likewise `Real.rpow_arith_mean_le_arith_mean_rpow`
  (Mathlib/Analysis/MeanInequalitiesPow.lean, line 77) requires `1 ≤ p`.
  The `p ≤ 0` coverage the task hoped for exists only in integer form:
  root `convexOn_zpow` (Mathlib/Analysis/Convex/Mul.lean, line 179) is
  convex on `(0,+∞)` for EVERY `n : ℤ`, and its power-mean companion
  `Real.zpow_arith_mean_le_arith_mean_zpow` likewise. Both are imported
  below by exact repo name. The non-integer `p = -3/2` convexity is then
  obtained here by composition: `x ↦ x^{-3/2} = (x^{-1})^{3/2}`, an
  increasing convex rpow composed with the convex map `x ↦ x^{-1}`
  (`ConvexOn.comp`), discharged as `convexOn_rpow_neg_three_halves`.

  DIRECTION CHECK (the load-bearing point): every imported Jensen /
  power-mean lemma bounds `E[φ(Z)]` from BELOW by `φ(E[Z])`
  (`(E Z)^p ≤ E[Z^p]` for `1 ≤ p`, and likewise for every integer power
  and for `p = -3/2` above). Mint50's `RhoAverageField` needs an UPPER
  bound on `E[ρ]`, `ρ = L3/σ³ = L3·(σ²)^{-3/2}`. Jensen for the convex
  `x ↦ x^{-3/2}` therefore gives the wrong direction, and the reverse
  inequality is false in general (kernel-checked counterexamples below,
  `reverse_jensen_zpow_neg_one_false` / `reverse_jensen_zpow_neg_three_false`).
  Hence `RhoAverageField` is NOT closed by this import; the whole
  Mint50 chain is discharged modulo the corrected named field
  `RhoAverageField_ineq` (whose Jensen-gap content is stated exactly).

  No cslib-frontier imports. Imports: in-repo `FrontierB3bMint50`
  (hence Mint37/35/44) + Mathlib analysis modules only.
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint50
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalitiesPow

namespace FrontierB3bMint

namespace Mint53

open FrontierB3bShadow
open Finset Set

/-! ## 1. Imported convexity and power-mean lemmas (exact repo names) -/

/-- Imported: root `convexOn_rpow` at `p = 3/2` (scope `1 ≤ p` — the
positive counterpart of `-3/2`; the premise that this lemma covers
`p ≤ 0` is false, see header). -/
theorem convexOn_rpow_three_halves :
    ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ (3 / 2 : ℝ) :=
  convexOn_rpow (by norm_num)

/-- Imported: root `convexOn_zpow` at `n = -1` (scope: every integer `n`,
convex on `(0,+∞)` — this is the `p ≤ 0` coverage, in integer form). -/
theorem convexOn_zpow_neg_one :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ (-1 : ℤ) :=
  convexOn_zpow (-1)

/-- Imported: `Real.rpow_arith_mean_le_arith_mean_rpow` at `p = 3/2`
(scope `1 ≤ p`): `(∑ wᵢzᵢ)^{3/2} ≤ ∑ wᵢzᵢ^{3/2}` — a LOWER bound on
`E[Z^{3/2}]`. -/
theorem jensen_rpow_three_halves {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    (∑ i ∈ s, w i * z i) ^ (3 / 2 : ℝ) ≤ ∑ i ∈ s, w i * z i ^ (3 / 2 : ℝ) :=
  Real.rpow_arith_mean_le_arith_mean_rpow s w z hw hw' hz (by norm_num)

/-- Imported: `Real.arith_mean_le_rpow_mean` at `p = 3/2` (scope `1 ≤ p`):
`∑ wᵢzᵢ ≤ (∑ wᵢzᵢ^{3/2})^{2/3}` — again a mean comparison in the
`p ≥ 1` direction only. -/
theorem arith_mean_le_rpow_mean_three_halves {ι : Type*} (s : Finset ι)
    (w z : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 ≤ z i) :
    ∑ i ∈ s, w i * z i ≤ (∑ i ∈ s, w i * z i ^ (3 / 2 : ℝ)) ^ ((1 : ℝ) / (3 / 2)) :=
  Real.arith_mean_le_rpow_mean s w z hw hw' hz (by norm_num)

/-- Imported: `Real.zpow_arith_mean_le_arith_mean_zpow` at `m = -1`
(scope: every integer `m`): `(∑ wᵢzᵢ)^{-1} ≤ ∑ wᵢzᵢ^{-1}` for `zᵢ > 0`
— a LOWER bound on `E[Z^{-1}]`. -/
theorem jensen_zpow_neg_one {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 < z i) :
    (∑ i ∈ s, w i * z i) ^ (-1 : ℤ) ≤ ∑ i ∈ s, w i * z i ^ (-1 : ℤ) :=
  Real.zpow_arith_mean_le_arith_mean_zpow s w z hw hw' hz (-1)

/-- Imported: `Real.zpow_arith_mean_le_arith_mean_zpow` at `m = -3`:
`(∑ wᵢzᵢ)^{-3} ≤ ∑ wᵢzᵢ^{-3}` — a LOWER bound on `E[Z^{-3}]`. -/
theorem jensen_zpow_neg_three {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 < z i) :
    (∑ i ∈ s, w i * z i) ^ (-3 : ℤ) ≤ ∑ i ∈ s, w i * z i ^ (-3 : ℤ) :=
  Real.zpow_arith_mean_le_arith_mean_zpow s w z hw hw' hz (-3)

/-! ## 2. Convexity of `x ↦ x^{-3/2}` (composition; not a direct Mathlib lemma) -/

/-- DISCHARGED (convexity of `x^{-3/2}` on `(0,+∞)`): `x^{-3/2} =
(x^{-1})^{3/2}` — the increasing convex rpow `t ↦ t^{3/2}`
(`convexOn_rpow_three_halves`) composed with the convex map
`x ↦ x^{-1}` (`convexOn_zpow_neg_one`), via `ConvexOn.comp`
(monotone outer map). This is the correct route: `convexOn_rpow`
itself does not cover `p = -3/2`. -/
theorem convexOn_rpow_neg_three_halves :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ (-3 / 2 : ℝ) := by
  have himage : (fun x : ℝ => x ^ (-1 : ℤ)) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact zpow_pos (Set.mem_Ioi.mp hx) (-1)
    · intro ht
      exact ⟨t⁻¹, Set.mem_Ioi.mpr (inv_pos.mpr (Set.mem_Ioi.mp ht)), by simp⟩
  have hg : ConvexOn ℝ ((fun x : ℝ => x ^ (-1 : ℤ)) '' Set.Ioi 0)
      (fun t : ℝ => t ^ (3 / 2 : ℝ)) :=
    convexOn_rpow_three_halves.subset
      (by rw [himage]; exact Set.Ioi_subset_Ici_self)
      (by rw [himage]; exact convex_Ioi 0)
  have hg' : MonotoneOn (fun t : ℝ => t ^ (3 / 2 : ℝ))
      ((fun x : ℝ => x ^ (-1 : ℤ)) '' Set.Ioi 0) := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    exact Real.rpow_le_rpow (le_of_lt (zpow_pos (Set.mem_Ioi.mp hx) (-1))) hab
      (by norm_num)
  have hcomp : ConvexOn ℝ (Set.Ioi 0)
      ((fun t : ℝ => t ^ (3 / 2 : ℝ)) ∘ (fun x : ℝ => x ^ (-1 : ℤ))) :=
    ConvexOn.comp hg convexOn_zpow_neg_one hg'
  apply hcomp.congr
  intro x hx
  have hx0 : (0 : ℝ) < x := Set.mem_Ioi.mp hx
  show (x ^ (-1 : ℤ)) ^ (3 / 2 : ℝ) = x ^ (-3 / 2 : ℝ)
  calc (x ^ (-1 : ℤ)) ^ (3 / 2 : ℝ)
      = x ^ ((((-1 : ℤ) : ℝ)) * (3 / 2)) := by
        rw [← Real.rpow_intCast, ← Real.rpow_mul hx0.le]
    _ = x ^ (-3 / 2 : ℝ) := by norm_num

/-- DISCHARGED (Jensen for `x^{-3/2}`, exact direction): for `zᵢ > 0`,
`(∑ wᵢzᵢ)^{-3/2} ≤ ∑ wᵢzᵢ^{-3/2}`. This is a LOWER bound on the
mean of `Z^{-3/2}`. It cannot upper-bound an average of `ρ`. -/
theorem jensen_rpow_neg_three_halves {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw' : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, 0 < z i) :
    (∑ i ∈ s, w i * z i) ^ (-3 / 2 : ℝ) ≤
      ∑ i ∈ s, w i * z i ^ (-3 / 2 : ℝ) :=
  convexOn_rpow_neg_three_halves.map_sum_le hw hw' hz

/-! ## 3. Direction check: the reverse Jensen inequality is FALSE -/

/-- REFUTED (reverse Jensen, kernel counterexample): with equal weights
`1/2, 1/2` and values `1, 3`, `E[Z^{-1}] = 2/3 > 1/2 = (E Z)^{-1}`.
So no upper bound of the form `E[φ(Z)] ≤ φ(E Z)` holds for the convex
`φ(x) = x^{-1}` — the direction a `RhoAverageField` closure would need. -/
theorem reverse_jensen_zpow_neg_one_false :
    ¬ ((∑ i : Fin 2, (1 / 2 : ℝ) * (fun j => if j = 0 then (1 : ℝ) else 3) i ^
        (-1 : ℤ)) ≤
      (∑ i : Fin 2, (1 / 2 : ℝ) * (fun j => if j = 0 then (1 : ℝ) else 3) i) ^
        (-1 : ℤ)) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- REFUTED (reverse Jensen at the integer `-3` analogue, kernel
counterexample): equal weights, values `1, 2`: `E[Z^{-3}] = 9/16 >
8/27 = (E Z)^{-3}`. The `E[L3/σ³]` vs `E[L3]/E[σ³]` gap in Mint50 is
real and strict; Jensen closes it only from below. -/
theorem reverse_jensen_zpow_neg_three_false :
    ¬ ((∑ i : Fin 2, (1 / 2 : ℝ) * (fun j => if j = 0 then (1 : ℝ) else 2) i ^
        (-3 : ℤ)) ≤
      (∑ i : Fin 2, (1 / 2 : ℝ) * (fun j => if j = 0 then (1 : ℝ) else 2) i) ^
        (-3 : ℤ)) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-- DISCHARGED (the Jensen gap is strict, quantitative form at `-1`):
`E[Z^{-1}] - (E Z)^{-1} = 1/6 > 0` for the above example — the gap
Mint50 named is nonzero and cannot be bounded above by Jensen. -/
theorem jensen_gap_strict_zpow_neg_one :
    (∑ i : Fin 2, (1 / 2 : ℝ) * (fun j => if j = 0 then (1 : ℝ) else 3) i ^
        (-1 : ℤ)) -
      (∑ i : Fin 2, (1 / 2 : ℝ) * (fun j => if j = 0 then (1 : ℝ) else 3) i) ^
        (-1 : ℤ) = 1 / 6 := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-! ## 4. `ρ` in Jensen form (pointwise identity) -/

/-- DISCHARGED (σ ≥ 0): the outside ℓ₂ norm is a square root. -/
theorem outsideL2_nonneg {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    0 ≤ Mint37.outsideL2 g I := by
  rw [Mint37.outsideL2_eq]
  exact Real.sqrt_nonneg _

/-- DISCHARGED (`ρ` in `x^{-3/2}` form): for `σ ≠ 0`,
`ρ_J = L3_J · (σ_J²)^{-3/2}`. This is the exact shape to which
`jensen_rpow_neg_three_halves` applies — and it applies only as a
lower bound on the `(σ²)^{-3/2}` factor (with `L3_J` varying over
`J`, it does not even factor out of the average). -/
theorem rhoOutside_eq_l3_mul {n : Nat} (g : ThrGate n) (I : Finset (Fin n))
    (hσ : Mint37.outsideL2 g I ≠ 0) :
    Mint37.rhoOutside g I =
      Mint37.l3Outside g I * (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) := by
  have hσnn : 0 ≤ Mint37.outsideL2 g I := outsideL2_nonneg g I
  have hpow : (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ) =
      (Mint37.outsideL2 g I ^ 3)⁻¹ := by
    calc (Mint37.outsideL2 g I ^ 2) ^ (-3 / 2 : ℝ)
        = (Mint37.outsideL2 g I ^ ((2 : ℕ) : ℝ)) ^ (-3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast]
      _ = Mint37.outsideL2 g I ^ (((2 : ℕ) : ℝ) * (-3 / 2)) :=
          (Real.rpow_mul hσnn _ _).symm
      _ = Mint37.outsideL2 g I ^ (-3 : ℝ) := by norm_num
      _ = (Mint37.outsideL2 g I ^ ((3 : ℕ) : ℝ))⁻¹ := Real.rpow_neg hσnn _
      _ = (Mint37.outsideL2 g I ^ 3)⁻¹ := by rw [Real.rpow_natCast]
  unfold Mint37.rhoOutside
  simp only [hσ, ↓reduceIte]
  rw [hpow, div_eq_mul_inv]

/-! ## 5. Corrected named field + whole chain modulo it -/

/-- CORRECTED NAMED FIELD (exact Jensen-gap residual): the
`k`-average of `rhoOutside`, i.e. Mint50's `RhoAverageField` carried
forward as the sole remaining analytic input for `C2 > 0`. The
imported Jensen/power-mean lemmas bound `E[·^{-3/2}]` from below
only (Sections 1–3); closing this field needs an upper bound on
`E[L3·(σ²)^{-3/2}]`, which Jensen does not supply (reverse direction
refuted above). No Mathlib lemma quoted here has the needed
direction. -/
def RhoAverageField_ineq : Prop :=
  Mint50.RhoAverageField

/-- DISCHARGED modulo `RhoAverageField_ineq` (re-quote of Mint50's
`largerMajorantAvg_of_fields` in the corrected field's name): the
larger-majorant average follows from `AvgConversionStep` plus
`RhoAverageField_ineq`, constant `C0a + C2·Cρ`. -/
theorem largerMajorantAvg_of_rhoField_ineq {C1 C2 : ℝ} (hC2 : 0 ≤ C2)
    (hstep : Mint44.AvgConversionStep C1) (hrho : RhoAverageField_ineq) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
        (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            Mint37.localLimitBound C1 C2 g I) ≤
          C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
            (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) :=
  Mint50.largerMajorantAvg_of_fields hC2 hstep hrho

/-- DISCHARGED modulo `RhoAverageField_ineq` (re-quote of Mint50's
`localLimitRestriction_of_spectral_and_rhoField`): the full `C2 > 0`
local-limit field from the spectral field + the corrected field. -/
theorem localLimitRestriction_of_spectral_and_rhoField_ineq
    (h : Mint44.MissingLemma_SpectralLO_restriction)
    (hrho : RhoAverageField_ineq) {C2 : ℝ} (hC2 : 0 ≤ C2) :
    ∃ C1 C0 : ℝ, 0 ≤ C1 ∧ 0 ≤ C0 ∧
      (∀ {n : Nat} (g : ThrGate n) (I : Finset (Fin n)),
        (gateBadSpecs g I : ℝ) ≤ Mint37.localLimitBound C1 C2 g I) ∧
      ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
        (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
            Mint37.localLimitBound C1 C2 g I) ≤
          C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
            (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) :=
  Mint50.localLimitRestriction_of_spectral_and_rhoField h hrho hC2

/-- Verdict record for Mint53. -/
theorem mint53_verdict : True := by trivial

#print axioms convexOn_rpow_three_halves
#print axioms convexOn_zpow_neg_one
#print axioms jensen_rpow_three_halves
#print axioms arith_mean_le_rpow_mean_three_halves
#print axioms jensen_zpow_neg_one
#print axioms jensen_zpow_neg_three
#print axioms convexOn_rpow_neg_three_halves
#print axioms jensen_rpow_neg_three_halves
#print axioms reverse_jensen_zpow_neg_one_false
#print axioms reverse_jensen_zpow_neg_three_false
#print axioms jensen_gap_strict_zpow_neg_one
#print axioms outsideL2_nonneg
#print axioms rhoOutside_eq_l3_mul
#print axioms largerMajorantAvg_of_rhoField_ineq
#print axioms localLimitRestriction_of_spectral_and_rhoField_ineq
#print axioms mint53_verdict

end Mint53

end FrontierB3bMint
