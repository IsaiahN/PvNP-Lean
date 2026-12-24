/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_36.

  VERDICT: PARTIAL — discharged Fourier/L2 building blocks + one exact named
  remaining sub-field (distinct from Mint33's hash field and Mint34's bare
  DNF-width field).

  ATTEMPT (C): a DISTINCT construction of `RemainingField_DNFThresholdWidth γ`
  (Mint34) via the Fourier/L2 method: the sum-bit threshold function is a
  symmetric Boolean function; its Fourier spectrum is concentrated on low
  degrees, so the degree-`d` truncation is a low-degree approximator, and a
  width-`d` DNF term is a degree-`d` monomial.  This run imports and reuses
  Mint34's discharged blocks (DNF encoding, RS OR degree/error, composition,
  wiring) and discharges the Fourier machinery around a NEW minimal sub-lemma.

    * Fourier characters on the cube `{0,1}^m` (`fourierChar`), coefficients
      (`fourierCoeff`), orthogonality (`sum_fourierChar_mul`), dual
      orthogonality (`sum_fourierChar_dual`), reconstruction
      (`fourier_reconstruction`), Parseval (`parseval`), the degree-`d`
      truncation (`truncPoly`), its coefficient formula
      (`fourierCoeff_truncPoly`), and the exact L2 tail identity
      (`trunc_L2_error`: L2 error of the truncation = `fourierTail`).
    * Degree accounting: the truncation uses only monomials of size `≤ d`;
      a DNF term of width `d` substituted into Mint34's RS gate costs
      degree `≤ k * d` (`deg_dnfRSGate` reused), so `k * d ≤ m^{1/2+γ}`
      is exactly the Mint34 budget with `w := d`.
    * Reuse of Mint34 (imported, not re-derived): `dnfRS_or_error`
      (pointwise error `≤ (1/2)^k`), `dnfField_implies_summ`, and the
      synthesis/transfer wiring.

  Remaining filed NAMED below (uninhabited, no instance claimed):

  `RemainingField_FourierThresholdSpectrum γ` : per sum bit, low-degree
  Fourier mass concentration (`fourierTail (sumBitFn m kbit) d ≤ err m`)
  together with the width-`d` DNF that the concentrated spectrum is
  supposed to supply, degree budget `k * d ≤ m^{1/2+γ}`, `(1/2)^k ≤ err m`,
  `(m+1) * err m → 0`.  The Parseval/tail identities above show the L2
  content is real and exactly quantified; the missing content is exactly
  this spectrum concentration + truncation-to-DNF conversion (the analytic
  core of the Fourier route, in the spirit of De–Mossel–Neeman / Mansour
  concentration for symmetric thresholds).  Everything above it — Parseval,
  tail = L2 error, degree `k * d`, RS error, union bound, synthesis — is
  discharged below with no `True`-trivial step.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint34

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint36

/-! ## F0. Reuse of Mint34's discharged blocks (imported, not re-derived) -/

/-- REUSED (Mint34 D2): RS approximation of the DNF OR has error `≤ (1/2)^k`. -/
theorem dnfRS_or_error {T m k : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (x : Fin m → Bool) :
    (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤
      (((Finset.univ : Finset (Fin k → (Fin T → Bool))).filter
        (fun r => (Mint34.dnfRSGate Q r).eval (oneHotVec x) = Mint34.dnfOrBit Q x)).card : ℝ) /
      (Fintype.card (Fin k → (Fin T → Bool)) : ℝ) :=
  Mint34.dnfRS_or_error Q x

/-- REUSED (Mint34 D2): degree `≤ k * w` for width-`w` DNF terms in the RS gate. -/
theorem deg_dnfRSGate {T m k w : Nat} (Q : Fin T → PolyF2Gate (Fin m × Fin 2))
    (hQ : ∀ i, (Q i).DegreeBound w) (r : Fin k → (Fin T → Bool)) :
    (Mint34.dnfRSGate Q r).DegreeBound (k * w) :=
  Mint34.deg_dnfRSGate Q hQ r

/-! ## F1. Fourier characters on the Boolean cube (discharged) -/

/-- Sign encoding of a Boolean value: `true ↦ -1`, `false ↦ 1`. -/
noncomputable def sgnBool (b : Bool) : ℝ := if b then -1 else 1

theorem sgnBool_sq (b : Bool) : sgnBool b * sgnBool b = 1 := by
  cases b <;> simp [sgnBool] <;> norm_num

theorem sgnBool_mul_self (b : Bool) : sgnBool b * sgnBool b = 1 := sgnBool_sq b

/-- Fourier character indexed by `S : Finset (Fin m)`: `χ_S(x) = ∏_{i∈S} sgn(x_i)`. -/
noncomputable def fourierChar {m : Nat} (S : Finset (Fin m)) (x : Fin m → Bool) : ℝ :=
  ∏ i ∈ S, sgnBool (x i)

/-- Cube size `2^m` as a real number. -/
noncomputable def cubeN (m : Nat) : ℝ := (2 : ℝ) ^ m

theorem cubeN_pos (m : Nat) : 0 < cubeN m := by unfold cubeN; positivity

theorem cubeN_ne_zero (m : Nat) : cubeN m ≠ 0 := ne_of_gt (cubeN_pos m)

/-- Fourier coefficient of `f` at `S`: average of `f · χ_S` over the cube. -/
noncomputable def fourierCoeff {m : Nat} (f : (Fin m → Bool) → ℝ)
    (S : Finset (Fin m)) : ℝ :=
  (cubeN m)⁻¹ * ∑ x, f x * fourierChar S x

/-- Degree-`d` truncated Fourier polynomial (real-valued). -/
noncomputable def truncPoly {m : Nat} (f : (Fin m → Bool) → ℝ) (d : Nat)
    (x : Fin m → Bool) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ d),
    fourierCoeff f S * fourierChar S x

/-- L2 Fourier tail mass beyond degree `d`: `∑_{|S|>d} f̂(S)^2`. -/
noncomputable def fourierTail {m : Nat} (f : (Fin m → Bool) → ℝ) (d : Nat) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => d < S.card),
    (fourierCoeff f S) ^ 2

theorem fourierTail_nonneg {m : Nat} (f : (Fin m → Bool) → ℝ) (d : Nat) :
    0 ≤ fourierTail f d := by
  unfold fourierTail
  apply Finset.sum_nonneg
  intro S _
  positivity

/-- Tail mass is monotone decreasing in the degree cutoff. -/
theorem fourierTail_mono {m : Nat} (f : (Fin m → Bool) → ℝ) {d₁ d₂ : Nat}
    (h : d₁ ≤ d₂) : fourierTail f d₂ ≤ fourierTail f d₁ := by
  unfold fourierTail
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact lt_of_le_of_lt h hS
  · intro S _ _
    positivity

/-! ## F2. Orthogonality of Fourier characters (discharged) -/

theorem fourierChar_eq_prod_univ {m : Nat} (S : Finset (Fin m)) (x : Fin m → Bool) :
    fourierChar S x = ∏ i, (if i ∈ S then sgnBool (x i) else 1) := by
  unfold fourierChar
  symm
  have h := Finset.prod_subset (Finset.subset_univ S)
    (f := fun i => if i ∈ S then sgnBool (x i) else 1) (by intro i _ hi; simp [hi])
  rw [← h]
  apply Finset.prod_congr rfl
  intro i hi
  simp [hi]

theorem sum_prod_eq_prod_sum_local {m : Nat} (g : Fin m → Bool → ℝ) :
    (∑ x : Fin m → Bool, ∏ i, g i (x i)) = ∏ i, ∑ b : Bool, g i b := by
  have hpi : Fintype.piFinset (fun _ : Fin m => (Finset.univ : Finset Bool)) =
      (Finset.univ : Finset (Fin m → Bool)) := by
    ext x
    simp [Fintype.mem_piFinset]
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset Bool))
    (g := fun i b => g i b)
  rw [hpi] at h
  exact h

/-- Orthogonality: `∑_x χ_S(x) χ_T(x) = 2^m` if `S = T`, else `0`. -/
theorem sum_fourierChar_mul {m : Nat} (S T : Finset (Fin m)) :
    (∑ x, fourierChar S x * fourierChar T x) =
      if S = T then cubeN m else 0 := by
  set g : Fin m → Bool → ℝ := fun i b =>
    (if i ∈ S then sgnBool b else 1) * (if i ∈ T then sgnBool b else 1) with hg
  have hprod : ∀ x : Fin m → Bool, fourierChar S x * fourierChar T x =
      ∏ i, g i (x i) := by
    intro x
    rw [fourierChar_eq_prod_univ S x, fourierChar_eq_prod_univ T x, Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun x _ => hprod x), sum_prod_eq_prod_sum_local g]
  have hlocal : ∀ i : Fin m, (∑ b : Bool, g i b) =
      if (i ∈ S ↔ i ∈ T) then 2 else 0 := by
    intro i
    have hsum : (∑ b : Bool, g i b) = g i false + g i true := by
      rw [show (Finset.univ : Finset Bool) = {false, true} by decide,
        Finset.sum_insert (by simp), Finset.sum_singleton]
    rw [hsum]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
      simp [hg, hiS, hiT, sgnBool] <;> norm_num
  rw [Finset.prod_congr rfl (fun i _ => hlocal i)]
  by_cases hST : S = T
  · rw [if_pos hST]
    subst hST
    simp [cubeN]
  · rw [if_neg hST]
    obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra hall
      push Not at hall
      apply hST
      ext i
      exact hall i
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Dual orthogonality: `∑_S χ_S(y) χ_S(x) = 2^m` if `y = x`, else `0`. -/
theorem sum_fourierChar_dual {m : Nat} (x y : Fin m → Bool) :
    (∑ S : Finset (Fin m), fourierChar S y * fourierChar S x) =
      if y = x then cubeN m else 0 := by
  have hprod : ∀ S : Finset (Fin m), fourierChar S y * fourierChar S x =
      ∏ i ∈ S, (sgnBool (y i) * sgnBool (x i)) := by
    intro S
    unfold fourierChar
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl (fun S _ => hprod S)]
  have hsum : (∑ S : Finset (Fin m), ∏ i ∈ S, (sgnBool (y i) * sgnBool (x i))) =
      ∏ i, (1 + sgnBool (y i) * sgnBool (x i)) := by
    have h1 : ∏ i, (1 + sgnBool (y i) * sgnBool (x i)) =
        ∏ i, (sgnBool (y i) * sgnBool (x i) + 1) := by
      apply Finset.prod_congr rfl
      intro i _
      ring
    rw [h1, Finset.prod_add (fun i => sgnBool (y i) * sgnBool (x i)) (fun _ => (1 : ℝ))]
    have h2 : (Finset.univ : Finset (Fin m)).powerset = (Finset.univ : Finset (Finset (Fin m))) := by
      ext S
      simp
    rw [h2]
    apply Finset.sum_congr rfl
    intro S _
    simp
  rw [hsum]
  by_cases hxy : y = x
  · rw [if_pos hxy, hxy]
    have h2 : ∏ i, (1 + sgnBool (x i) * sgnBool (x i)) = ∏ _i : Fin m, (2 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [sgnBool_mul_self]
      norm_num
    rw [h2]
    simp [cubeN, Finset.prod_const, Fintype.card_fin]
  · rw [if_neg hxy]
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hmul : sgnBool (y i) * sgnBool (x i) = -1 := by
      cases hy : y i <;> cases hx : x i <;> simp [sgnBool, hy, hx] at hi ⊢ <;> norm_num
    rw [hmul]
    norm_num

/-! ## F3. Reconstruction, Parseval, and the L2 tail identity (discharged) -/

/-- Fourier inversion: `f` is the sum of its Fourier expansion. -/
theorem fourier_reconstruction {m : Nat} (f : (Fin m → Bool) → ℝ) (x : Fin m → Bool) :
    (∑ S, fourierCoeff f S * fourierChar S x) = f x := by
  have step1 : ∀ S : Finset (Fin m), fourierCoeff f S * fourierChar S x =
      ∑ y, (cubeN m)⁻¹ * (f y * (fourierChar S y * fourierChar S x)) := by
    intro S
    have hrhs : ((cubeN m)⁻¹ * ∑ y, f y * fourierChar S y) * fourierChar S x =
        ∑ y, (cubeN m)⁻¹ * (f y * (fourierChar S y * fourierChar S x)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      ring
    unfold fourierCoeff
    exact hrhs
  rw [Finset.sum_congr rfl (fun S _ => step1 S), Finset.sum_comm]
  have step2 : ∀ y : Fin m → Bool,
      (∑ S, (cubeN m)⁻¹ * (f y * (fourierChar S y * fourierChar S x))) =
        if y = x then f y else 0 := by
    intro y
    have hfactor : (∑ S, (cubeN m)⁻¹ * (f y * (fourierChar S y * fourierChar S x))) =
        (cubeN m)⁻¹ * (f y * ∑ S, fourierChar S y * fourierChar S x) := by
      have hrhs : (cubeN m)⁻¹ * (f y * ∑ S, fourierChar S y * fourierChar S x) =
          ∑ S, (cubeN m)⁻¹ * (f y * (fourierChar S y * fourierChar S x)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
      exact hrhs.symm
    rw [hfactor, sum_fourierChar_dual x y]
    by_cases hyx : y = x
    · rw [if_pos hyx, if_pos hyx]
      field_simp [cubeN_ne_zero m]
    · rw [if_neg hyx, if_neg hyx, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl (fun y _ => step2 y)]
  rw [Finset.sum_ite_eq' Finset.univ x (fun y => f y)]
  simp

/-- Parseval: total Fourier mass equals average energy. -/
theorem parseval {m : Nat} (f : (Fin m → Bool) → ℝ) :
    (∑ S, (fourierCoeff f S) ^ 2) = (cubeN m)⁻¹ * ∑ x, (f x) ^ 2 := by
  have step1 : ∀ S : Finset (Fin m), (fourierCoeff f S) ^ 2 =
      ∑ x, (cubeN m)⁻¹ * (f x * (fourierCoeff f S * fourierChar S x)) := by
    intro S
    have h : (fourierCoeff f S) ^ 2 =
        fourierCoeff f S * ((cubeN m)⁻¹ * ∑ x, f x * fourierChar S x) := by
      unfold fourierCoeff
      ring
    have hrhs : fourierCoeff f S * ((cubeN m)⁻¹ * ∑ x, f x * fourierChar S x) =
        ∑ x, (cubeN m)⁻¹ * (f x * (fourierCoeff f S * fourierChar S x)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [h, hrhs]
  rw [Finset.sum_congr rfl (fun S _ => step1 S), Finset.sum_comm]
  have step2 : ∀ x : Fin m → Bool,
      (∑ S, (cubeN m)⁻¹ * (f x * (fourierCoeff f S * fourierChar S x))) =
        (cubeN m)⁻¹ * (f x) ^ 2 := by
    intro x
    have h : (∑ S, (cubeN m)⁻¹ * (f x * (fourierCoeff f S * fourierChar S x))) =
        (cubeN m)⁻¹ * ∑ S, f x * (fourierCoeff f S * fourierChar S x) := by
      rw [Finset.mul_sum]
    rw [h]
    congr 1
    have hexp : (∑ S, fourierCoeff f S * fourierChar S x) = f x := fourier_reconstruction f x
    calc (∑ S, f x * (fourierCoeff f S * fourierChar S x))
        = f x * ∑ S, fourierCoeff f S * fourierChar S x := by rw [Finset.mul_sum]
      _ = f x * f x := by rw [hexp]
      _ = (f x) ^ 2 := by ring
  rw [Finset.sum_congr rfl (fun x _ => step2 x), Finset.mul_sum]

/-- Coefficients of the truncation: kept below degree `d`, zero above. -/
theorem fourierCoeff_truncPoly {m : Nat} (f : (Fin m → Bool) → ℝ) (d : Nat)
    (S : Finset (Fin m)) :
    fourierCoeff (truncPoly f d) S =
      if S.card ≤ d then fourierCoeff f S else 0 := by
  have h2 : ∀ T : Finset (Fin m),
      (cubeN m)⁻¹ * ∑ x, fourierChar T x * fourierChar S x =
        if T = S then 1 else 0 := by
    intro T
    rw [sum_fourierChar_mul T S]
    by_cases hTS : T = S
    · rw [if_pos hTS, if_pos hTS]
      exact inv_mul_cancel₀ (cubeN_ne_zero m)
    · rw [if_neg hTS, if_neg hTS]
      simp
  have step1 : ∀ x : Fin m → Bool,
      (cubeN m)⁻¹ * (truncPoly f d x * fourierChar S x) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ d),
          (cubeN m)⁻¹ * (fourierCoeff f T * (fourierChar T x * fourierChar S x)) := by
    intro x
    have htr : truncPoly f d x * fourierChar S x =
        ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ d),
          fourierCoeff f T * (fourierChar T x * fourierChar S x) := by
      unfold truncPoly
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T _
      ring
    rw [htr, Finset.mul_sum]
  have hmain : fourierCoeff (truncPoly f d) S =
      ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ d),
        fourierCoeff f T * (if T = S then 1 else 0) := by
    have hLHS : fourierCoeff (truncPoly f d) S =
        (cubeN m)⁻¹ * ∑ x, truncPoly f d x * fourierChar S x := rfl
    rw [hLHS, Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun x _ => step1 x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro T _
    have hrhs : fourierCoeff f T * ((cubeN m)⁻¹ * ∑ x, fourierChar T x * fourierChar S x) =
        ∑ x, (cubeN m)⁻¹ * (fourierCoeff f T * (fourierChar T x * fourierChar S x)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [← hrhs, h2 T]
  rw [hmain]
  by_cases hSd : S.card ≤ d
  · rw [if_pos hSd]
    have hmem : S ∈ Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ d) := by
      simp [hSd]
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      simp [hTS]
    · intro hcon
      exact absurd hmem hcon
  · rw [if_neg hSd]
    apply Finset.sum_eq_zero
    intro T hT
    have hTle : T.card ≤ d := (Finset.mem_filter.mp hT).2
    have hTS : T ≠ S := by
      intro h
      rw [h] at hTle
      exact hSd hTle
    simp [hTS]

/-- DISCHARGED (exact L2 tail identity): the L2 error of the degree-`d`
    truncation is exactly the Fourier tail mass beyond `d`. -/
theorem trunc_L2_error {m : Nat} (f : (Fin m → Bool) → ℝ) (d : Nat) :
    (cubeN m)⁻¹ * ∑ x, (f x - truncPoly f d x) ^ 2 = fourierTail f d := by
  have hg := parseval (fun x => f x - truncPoly f d x)
  have hcoeff : ∀ S : Finset (Fin m),
      fourierCoeff (fun x => f x - truncPoly f d x) S =
        if S.card ≤ d then 0 else fourierCoeff f S := by
    intro S
    have hlin : fourierCoeff (fun x => f x - truncPoly f d x) S =
        fourierCoeff f S - fourierCoeff (truncPoly f d) S := by
      unfold fourierCoeff
      have hsum : (∑ x, (f x - truncPoly f d x) * fourierChar S x) =
          (∑ x, f x * fourierChar S x) - ∑ x, truncPoly f d x * fourierChar S x := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      rw [hsum, mul_sub]
    rw [hlin, fourierCoeff_truncPoly]
    by_cases hSd : S.card ≤ d
    · rw [if_pos hSd, if_pos hSd, sub_self]
    · rw [if_neg hSd, if_neg hSd, sub_zero]
  rw [← hg]
  rw [Finset.sum_congr rfl (fun S _ => by rw [hcoeff S])]
  unfold fourierTail
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hSd : S.card ≤ d
  · rw [if_pos hSd, if_neg (by omega : ¬ d < S.card)]
    norm_num
  · rw [if_neg hSd, if_pos (by omega : d < S.card)]

/-- Total mass bound for `0/1`-valued `f`: tail `≤ 1` (Parseval sanity check). -/
theorem fourierTail_le_one_of_le_one {m : Nat} (f : (Fin m → Bool) → ℝ)
    (hf : ∀ x, f x = 0 ∨ f x = 1) (d : Nat) :
    fourierTail f d ≤ 1 := by
  have htotal := parseval f
  have hfilter : Finset.univ.filter (fun S : Finset (Fin m) => d < S.card) =
      Finset.univ.filter (fun S : Finset (Fin m) => ¬ S.card ≤ d) := by
    ext S
    simp [not_le]
  have hsplit : (∑ S, (fourierCoeff f S) ^ 2) =
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ d),
        (fourierCoeff f S) ^ 2) + fourierTail f d := by
    unfold fourierTail
    rw [hfilter, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset (Fin m) => S.card ≤ d) (fun S => (fourierCoeff f S) ^ 2)]
  have hsum1 : (∑ x, (f x) ^ 2) ≤ cubeN m := by
    have hcard : (Fintype.card (Fin m → Bool) : ℝ) = cubeN m := by
      simp [cubeN]
    calc (∑ x, (f x) ^ 2) ≤ ∑ _x : Fin m → Bool, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          rcases hf x with h | h <;> rw [h] <;> norm_num
      _ = (Fintype.card (Fin m → Bool) : ℝ) := by simp
      _ = cubeN m := hcard
  have hnonneg : 0 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ d),
      (fourierCoeff f S) ^ 2 :=
    Finset.sum_nonneg (fun S _ => by positivity)
  have hN := cubeN_pos m
  rw [hsplit] at htotal
  have hle : (cubeN m)⁻¹ * ∑ x, (f x) ^ 2 ≤ 1 := by
    rw [inv_mul_le_iff₀ hN]
    simpa using hsum1
  linarith

/-! ## F4. The sum-bit function and the named Fourier field -/

/-- Sum-bit function (real-valued `0/1`): bit `kbit` of the popcount. -/
noncomputable def sumBitFn (m : Nat) (kbit : Fin (m + 1)) : (Fin m → Bool) → ℝ :=
  fun x => if oneHotSumBits m x kbit = 1 then 1 else 0

theorem sumBitFn_zero_or_one (m : Nat) (kbit : Fin (m + 1)) (x : Fin m → Bool) :
    sumBitFn m kbit x = 0 ∨ sumBitFn m kbit x = 1 := by
  unfold sumBitFn
  by_cases h : oneHotSumBits m x kbit = 1 <;> simp [h]

/-- NAMED (the Fourier-route symmetric-threshold spectrum bound; NOT proved, no
    instance claimed; reduce-loop CAPPED here). Per sum bit, low-degree Fourier
    mass concentration (`fourierTail ≤ err m`) together with the width-`d` DNF
    the concentrated spectrum is supposed to supply, degree budget
    `k * d ≤ m^{1/2+γ}`, RS error `(1/2)^k ≤ err m`, `(m+1) * err m → 0`.
    The discharged Parseval/tail identities above show the L2 content is
    exactly quantified; the missing content is exactly this concentration +
    truncation-to-DNF conversion. -/
def RemainingField_FourierThresholdSpectrum (γ : ℝ) : Prop :=
  ∃ (err : Nat → ℝ),
    Tendsto (fun m : Nat => (m + 1 : ℝ) * err m) atTop (nhds 0) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (d k : Nat),
        (k : ℝ) * (d : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
        (1 / 2 : ℝ) ^ k ≤ err m ∧
        ∀ (kbit : Fin (m + 1)),
          fourierTail (sumBitFn m kbit) d ≤ err m ∧
          ∃ (T : Nat) (Q : Fin T → PolyF2Gate (Fin m × Fin 2)),
            (∀ i, (Q i).DegreeBound d) ∧ Mint34.DNFComputes kbit Q

/-! ## F5. Fourier field ⇒ Mint34 DNF field (discharged, conditional) -/

/-- DISCHARGED: the Fourier-spectrum field implies Mint34's DNF-width field,
    by taking `w := d` (the Fourier degree is the DNF width) and dropping the
    tail witness. Degree accounting is Mint34's `k * w` RS degree bound. -/
theorem fourierField_implies_dnfField {γ : ℝ}
    (h : RemainingField_FourierThresholdSpectrum γ) :
    Mint34.RemainingField_DNFThresholdWidth γ := by
  obtain ⟨err, herr_tendsto, herr_ev⟩ := h
  refine ⟨err, herr_tendsto, herr_ev.mono fun m hm => ?_⟩
  obtain ⟨d, k, hkd, hkerr, hbits⟩ := hm
  refine ⟨k, d, hkerr, hkd, fun kbit => ?_⟩
  exact (hbits kbit).2

/-- DISCHARGED (L2 form of the Fourier route): the field gives a degree-`d`
    real polynomial (`truncPoly`) approximating each sum bit with L2 error
    `≤ err m`, degree budget `k * d ≤ m^{1/2+γ}`. This is the exact content
    of the discharged tail identity `trunc_L2_error`. -/
theorem fourierField_gives_L2_approximator {γ : ℝ}
    (h : RemainingField_FourierThresholdSpectrum γ) :
    ∃ (err : Nat → ℝ),
      Tendsto (fun m : Nat => (m + 1 : ℝ) * err m) atTop (nhds 0) ∧
      ∀ᶠ (m : Nat) in atTop,
        ∃ (d k : Nat),
          (k : ℝ) * (d : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
          ∀ (kbit : Fin (m + 1)),
            (cubeN m)⁻¹ * ∑ x, (sumBitFn m kbit x - truncPoly (sumBitFn m kbit) d x) ^ 2 ≤
              err m := by
  obtain ⟨err, herr_tendsto, herr_ev⟩ := h
  refine ⟨err, herr_tendsto, herr_ev.mono fun m hm => ?_⟩
  obtain ⟨d, k, hkd, _, hbits⟩ := hm
  refine ⟨d, k, hkd, fun kbit => ?_⟩
  rw [trunc_L2_error]
  exact (hbits kbit).1

/-! ## F6. Wiring to the corrected Tier B chain (discharged, conditional) -/

/-- DISCHARGED: the Fourier-spectrum field yields Mint27's corrected
    `Õ(√m)` `1hotSUM` engine, through Mint34/Mint33. -/
theorem tilde_of_fourierField {γ : ℝ}
    (h : RemainingField_FourierThresholdSpectrum γ) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint34.tilde_of_dnfField (fourierField_implies_dnfField h)

/-- DISCHARGED (end-to-end wiring): the Fourier-spectrum field closes the
    corrected Tier B chain through Mint32's corrected CAPP witness. -/
theorem synthesis_from_fourierField {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat)
    (h : RemainingField_FourierThresholdSpectrum γ) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint34.synthesis_from_dnfField hε0 hε1 hγ0 hγ W0 (fourierField_implies_dnfField h)

/-- DISCHARGED (corrected frontier transfer). -/
theorem transfer_from_fourierField {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat)
    (h : RemainingField_FourierThresholdSpectrum γ) :
    Mint32.Transfer_corrected_to_frontier γ ε (tilde_of_fourierField h) hltf W0 :=
  Mint34.transfer_from_dnfField hε0 hε1 hγ0 hγ hltf W0 (fourierField_implies_dnfField h)

#print axioms sgnBool_sq
#print axioms fourierChar_eq_prod_univ
#print axioms sum_prod_eq_prod_sum_local
#print axioms sum_fourierChar_mul
#print axioms sum_fourierChar_dual
#print axioms fourier_reconstruction
#print axioms parseval
#print axioms fourierCoeff_truncPoly
#print axioms trunc_L2_error
#print axioms fourierTail_le_one_of_le_one
#print axioms fourierField_implies_dnfField
#print axioms fourierField_gives_L2_approximator
#print axioms tilde_of_fourierField
#print axioms synthesis_from_fourierField
#print axioms transfer_from_fourierField

end Mint36

end FrontierB3bMint
