/-
  Tier B (THR-THR) CAPP mint, room frontierb3b_mint_27 (Stage 67).

  THREE-PART DISPOSITION OF THE FIRST ENGINE (N2.B.4):
    1. Stage 67a (REFUTATION — DISCHARGED):
       `not_missingLemma_AlmanWilliams1hotSUMPointwise :
         ¬ MissingLemma_AlmanWilliams1hotSUMPointwise`.
       mint_25's `MissingLemma_AlmanWilliams1hotSUMPointwise` fixed the
       whole-subcube bug to pointwise, but kept the literal degree bound
       `D ≤ m^{1/2}` (dropping the `Õ` from Alman-Williams 2015's
       `O(√(m log(1/δ)))` / slides' `Õ(√m)`).  By Smolensky's (1993)
       linear-algebraic lower bound for `MAJ_m` over `F₂`:
       - At `m = 2^t - 1 = 2k + 1`, bit `t - 1` of `oneHotSumBits m x` is
         literally `MAJ_m(x) = [|supp(x)| ≥ k + 1]`.
       - Any degree-`D` polynomial over `ZMod 2` agreeing with `MAJ_m` on
         `S ⊆ {0,1}^m` forces `V_{k+D} → (S → ZMod 2)` to be surjective, so
         `|S| ≤ ∑_{i=0}^{k+D} C(m, i)`.
       - By an elementary binomial-ratio bound, for `m = 2k + 1 ≥ 255` and
         `D ≤ √m`, the tail `(∑_{i=k+D+1}^m C(m, i)) / 2^m ≥ c₀ > 0` where
         `c₀ = 1 / (2 * (Real.exp 32 + 1))` (numerically `→ 1 - Φ(2) ≈ 0.02275`).
       - Averaging over `x` forces `errProb (2^t - 1) ≥ c₀` eventually,
         contradicting `errProb → 0`.
    2. Stage 67b (BUILDING BLOCK — DISCHARGED):
       `razborovSmolensky_OR`: genuine Razborov-Smolensky (1987) degree-`k`
       probabilistic `F₂`-polynomial for `OR_m` with exact pointwise error
       `≤ (1/2)^k`, built via full `PolyF2Gate` ring algebra (`add`, `mul`,
       degree bounds).
    3. Stage 67c (CORRECTED ENGINE + REDUCTION — DISCHARGED):
       - Names the corrected, Smolensky-consistent, paper-faithful engine
         `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ : ℝ)` (degree
         `D ≤ m^{1/2 + γ}`, matching `Õ(√m)`; uninhabited, CAPPED).
       - Proves `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde`: for every
         `0 < ε < 1`, universal output-weight bound `W0 : Nat`, and
         `0 < γ < ε / 24`, `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`
         implies `MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0` (and hence
         bounded-output-weight `Thm52LowDegreeFamilySpecOnly`).

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint25

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint27

/-! ## Stage 67a: Refutation of `MissingLemma_AlmanWilliams1hotSUMPointwise`
via Smolensky's (1993) degree lower bound for `MAJ_m` over `ZMod 2` -/

/-- Support of a Boolean vector `x : Fin m → Bool`. -/
def suppVec {m : Nat} (x : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => x i = true)

/-- Characteristic Boolean vector of a subset `T : Finset (Fin m)`. -/
def charVec {m : Nat} (T : Finset (Fin m)) : Fin m → Bool :=
  fun i => decide (i ∈ T)

theorem suppVec_charVec {m : Nat} (T : Finset (Fin m)) :
    suppVec (charVec T) = T := by
  ext i
  simp [suppVec, charVec]

theorem charVec_suppVec {m : Nat} (x : Fin m → Bool) :
    charVec (suppVec x) = x := by
  funext i
  simp [suppVec, charVec]

/-- Multilinear monomial over `ZMod 2` indexed by `T : Finset (Fin m)`. -/
def monoEval {m : Nat} (T : Finset (Fin m)) (x : Fin m → Bool) : ZMod 2 :=
  ∏ i ∈ T, (if x i then (1 : ZMod 2) else 0)

theorem monoEval_eq_ite {m : Nat} (T : Finset (Fin m)) (x : Fin m → Bool) :
    monoEval T x = (if T ⊆ suppVec x then (1 : ZMod 2) else 0) := by
  unfold monoEval
  by_cases h : T ⊆ suppVec x
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn)]
    apply Finset.prod_eq_one
    intro i hi
    have hxi : x i = true := (Finset.mem_filter.mp (h hi)).2
    simp [hxi]
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp h)]
    rw [Finset.not_subset] at h
    obtain ⟨i, hiT, hiS⟩ := h
    have hxi : x i = false := by
      cases hx : x i
      · rfl
      · exfalso; exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩)
    apply Finset.prod_eq_zero hiT
    simp [hxi]

theorem monoEval_empty {m : Nat} (x : Fin m → Bool) :
    monoEval (∅ : Finset (Fin m)) x = 1 := by
  simp [monoEval]

theorem monoEval_mul {m : Nat} (T₁ T₂ : Finset (Fin m)) (x : Fin m → Bool) :
    monoEval T₁ x * monoEval T₂ x = monoEval (T₁ ∪ T₂) x := by
  rw [monoEval_eq_ite, monoEval_eq_ite, monoEval_eq_ite]
  by_cases h₁ : T₁ ⊆ suppVec x <;> by_cases h₂ : T₂ ⊆ suppVec x
  · simp [h₁, h₂, Finset.union_subset_iff]
  · simp [h₁, h₂, Finset.union_subset_iff]
  · simp [h₁, h₂, Finset.union_subset_iff]
  · simp [h₁, h₂, Finset.union_subset_iff]

/-- The set of subsets of `Fin m` of cardinality at most `d`. -/
def lowDegBasis (m d : Nat) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun T : Finset (Fin m) => T.card ≤ d)

/-- The `ZMod 2`-submodule of functions `(Fin m → Bool) → ZMod 2` spanned by
multilinear monomials of degree `≤ d`. -/
def lowDegSubmodule (m d : Nat) : Submodule (ZMod 2) ((Fin m → Bool) → ZMod 2) :=
  Submodule.span (ZMod 2) ((lowDegBasis m d).image monoEval : Set ((Fin m → Bool) → ZMod 2))

theorem monoEval_mem_lowDeg {m d : Nat} {T : Finset (Fin m)} (hT : T.card ≤ d) :
    monoEval T ∈ lowDegSubmodule m d := by
  apply Submodule.subset_span
  rw [Finset.coe_image]
  exact Set.mem_image_of_mem monoEval (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

theorem lowDeg_mono {m d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    lowDegSubmodule m d₁ ≤ lowDegSubmodule m d₂ := by
  apply Submodule.span_le.mpr
  intro f hf
  rw [Finset.coe_image] at hf
  rcases hf with ⟨T, hT, rfl⟩
  have hcard : T.card ≤ d₁ := (Finset.mem_filter.mp hT).2
  exact monoEval_mem_lowDeg (hcard.trans hd)

theorem const_one_mem_lowDeg (m d : Nat) :
    (fun _ : Fin m → Bool => (1 : ZMod 2)) ∈ lowDegSubmodule m d := by
  have h : (fun _ : Fin m → Bool => (1 : ZMod 2)) = monoEval (∅ : Finset (Fin m)) := by
    funext x; simp [monoEval]
  rw [h]
  exact monoEval_mem_lowDeg (by simp)

theorem lowDeg_mul {m d₁ d₂ : Nat} {f g : (Fin m → Bool) → ZMod 2}
    (hf : f ∈ lowDegSubmodule m d₁) (hg : g ∈ lowDegSubmodule m d₂) :
    (fun x => f x * g x) ∈ lowDegSubmodule m (d₁ + d₂) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro f0 hf0
    rw [Finset.coe_image] at hf0
    rcases hf0 with ⟨T₁, hT₁, rfl⟩
    have hcard₁ : T₁.card ≤ d₁ := (Finset.mem_filter.mp hT₁).2
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · intro g0 hg0
      rw [Finset.coe_image] at hg0
      rcases hg0 with ⟨T₂, hT₂, rfl⟩
      have hcard₂ : T₂.card ≤ d₂ := (Finset.mem_filter.mp hT₂).2
      have hfun : (fun x => monoEval T₁ x * monoEval T₂ x) = monoEval (T₁ ∪ T₂) := by
        funext x; exact monoEval_mul T₁ T₂ x
      rw [hfun]
      exact monoEval_mem_lowDeg ((Finset.card_union_le T₁ T₂).trans (Nat.add_le_add hcard₁ hcard₂))
    · simp only [Pi.zero_apply, mul_zero]
      exact Submodule.zero_mem _
    · intro u v _ _ hu hv
      have hfun : (fun x => monoEval T₁ x * (u + v) x) =
          (fun x => monoEval T₁ x * u x) + (fun x => monoEval T₁ x * v x) := by
        funext x; simp [mul_add]
      rw [hfun]
      exact Submodule.add_mem _ hu hv
    · intro c u _ hu
      have hfun : (fun x => monoEval T₁ x * (c • u) x) =
          c • (fun x => monoEval T₁ x * u x) := by
        funext x; simp [smul_eq_mul]; ring
      rw [hfun]
      exact Submodule.smul_mem _ c hu
  · simp only [Pi.zero_apply, zero_mul]
    exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    have hfun : (fun x => (u + v) x * g x) =
        (fun x => u x * g x) + (fun x => v x * g x) := by
      funext x; simp [add_mul]
    rw [hfun]
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    have hfun : (fun x => (c • u) x * g x) = c • (fun x => u x * g x) := by
      funext x; simp [smul_eq_mul, mul_assoc]
    rw [hfun]
    exact Submodule.smul_mem _ c hu

theorem oneHotVec_mem_lowDeg_one {m : Nat} (p : Fin m × Fin 2) :
    (fun x : Fin m → Bool => oneHotVec x p) ∈ lowDegSubmodule m 1 := by
  by_cases hp : p.2 = 1
  · have hfun : (fun x : Fin m → Bool => oneHotVec x p) = monoEval {p.1} := by
      funext x
      simp [oneHotVec, hp, monoEval]
    rw [hfun]
    exact monoEval_mem_lowDeg (by simp)
  · have hfun : (fun x : Fin m → Bool => oneHotVec x p) =
        monoEval (∅ : Finset (Fin m)) + monoEval {p.1} := by
      funext x
      simp only [oneHotVec, hp, ↓reduceIte, Pi.add_apply, monoEval, Finset.prod_empty,
        Finset.prod_singleton]
      cases x p.1
      · decide
      · decide
    rw [hfun]
    exact Submodule.add_mem _ (monoEval_mem_lowDeg (by simp)) (monoEval_mem_lowDeg (by simp))

theorem prod_oneHotVec_mem_lowDeg {m : Nat} (s : Finset (Fin m × Fin 2)) :
    (fun x : Fin m → Bool => ∏ p ∈ s, oneHotVec x p) ∈ lowDegSubmodule m s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using const_one_mem_lowDeg m 0
  | @insert a s ha ih =>
    have hfun : (fun x : Fin m → Bool => ∏ p ∈ insert a s, oneHotVec x p) =
        fun x => oneHotVec x a * (∏ p ∈ s, oneHotVec x p) := by
      funext x; rw [Finset.prod_insert ha]
    rw [hfun, Finset.card_insert_of_notMem ha]
    have hmul := lowDeg_mul (oneHotVec_mem_lowDeg_one a) ih
    exact lowDeg_mono (by omega) hmul

/-- Any `PolyF2Gate (Fin m × Fin 2)` of degree `≤ D` evaluates on `oneHotVec x`
to a multilinear polynomial in `lowDegSubmodule m D`. -/
theorem polyGate_eval_mem_lowDeg {m D : Nat} (G : PolyF2Gate (Fin m × Fin 2))
    (hdeg : G.DegreeBound D) :
    (fun x : Fin m → Bool => G.eval (oneHotVec x)) ∈ lowDegSubmodule m D := by
  have hfun : (fun x : Fin m → Bool => G.eval (oneHotVec x)) =
      ∑ s ∈ G.mons, (fun x => ∏ p ∈ s, oneHotVec x p) := by
    funext x
    simp [PolyF2Gate.eval]
  rw [hfun]
  apply Submodule.sum_mem
  intro s hs
  exact lowDeg_mono (hdeg s hs) (prod_oneHotVec_mem_lowDeg s)

/-- Low-weight interpolation: any function on `{0,1}^m` agrees on `{x | |x| ≤ k}`
with a multilinear polynomial of degree `≤ k`. -/
theorem exists_lowDeg_eq_on_lowWeight (m k : Nat) (g : (Fin m → Bool) → ZMod 2) :
    ∃ q ∈ lowDegSubmodule m k, ∀ x : Fin m → Bool, (suppVec x).card ≤ k → q x = g x := by
  suffices h : ∀ w : Nat, w ≤ k →
      ∃ q ∈ lowDegSubmodule m k, ∀ x : Fin m → Bool, (suppVec x).card ≤ w → q x = g x by
    exact h k le_rfl
  intro w
  induction w with
  | zero =>
    intro _
    refine ⟨g (charVec ∅) • monoEval (∅ : Finset (Fin m)),
      Submodule.smul_mem _ _ (monoEval_mem_lowDeg (by simp)), ?_⟩
    intro x hx
    have hsupp : suppVec x = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hx)
    have hx0 : x = charVec ∅ := by
      rw [← charVec_suppVec x, hsupp]
    simp [hx0, monoEval]
  | succ w ih =>
    intro hwk
    obtain ⟨q0, hq0_mem, hq0_eq⟩ := ih (Nat.le_of_succ_le hwk)
    let layer : Finset (Finset (Fin m)) :=
      Finset.univ.filter (fun T : Finset (Fin m) => T.card = w + 1)
    let corr : (Fin m → Bool) → ZMod 2 :=
      ∑ T ∈ layer, (g (charVec T) - q0 (charVec T)) • monoEval T
    have hcorr_mem : corr ∈ lowDegSubmodule m k := by
      apply Submodule.sum_mem
      intro T hT
      have hcard : T.card = w + 1 := (Finset.mem_filter.mp hT).2
      exact Submodule.smul_mem _ _ (monoEval_mem_lowDeg (hcard ▸ hwk))
    refine ⟨q0 + corr, Submodule.add_mem _ hq0_mem hcorr_mem, ?_⟩
    intro x hx
    by_cases hle : (suppVec x).card ≤ w
    · have hcorr0 : corr x = 0 := by
        simp only [corr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_eq_zero
        intro T hT
        have hcard : T.card = w + 1 := (Finset.mem_filter.mp hT).2
        have hnsub : ¬ T ⊆ suppVec x := by
          intro hsub
          have := Finset.card_le_card hsub
          omega
        rw [monoEval_eq_ite]
        simp [hnsub]
      simp [Pi.add_apply, hcorr0, hq0_eq x hle]
    · have heq : (suppVec x).card = w + 1 := by omega
      have hmem : suppVec x ∈ layer := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
      have hcorr_val : corr x = g x - q0 x := by
        simp only [corr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (suppVec x)]
        · rw [charVec_suppVec, monoEval_eq_ite]
          simp
        · intro T hT hne
          have hcard : T.card = w + 1 := (Finset.mem_filter.mp hT).2
          have hnsub : ¬ T ⊆ suppVec x := by
            intro hsub
            exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
          rw [monoEval_eq_ite]
          simp [hnsub]
        · intro habs; exact absurd hmem habs
      simp [Pi.add_apply, hcorr_val]

/-- Bitwise negation of a Boolean vector. -/
def flipVec {m : Nat} (x : Fin m → Bool) : Fin m → Bool :=
  fun i => !x i

theorem flipVec_involutive {m : Nat} (x : Fin m → Bool) :
    flipVec (flipVec x) = x := by
  funext i; simp [flipVec]

theorem suppVec_flipVec_card {m : Nat} (x : Fin m → Bool) :
    (suppVec (flipVec x)).card + (suppVec x).card = m := by
  have hdisj : Disjoint (suppVec (flipVec x)) (suppVec x) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have h1 : (!x i) = true := (Finset.mem_filter.mp hi1).2
    have h2 : x i = true := (Finset.mem_filter.mp hi2).2
    rw [h2] at h1
    exact Bool.noConfusion h1
  have hunion : suppVec (flipVec x) ∪ suppVec x = Finset.univ := by
    ext i
    simp only [Finset.mem_union, suppVec, flipVec, Finset.mem_filter, Finset.mem_univ, true_and]
    cases hxi : x i <;> simp [hxi]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

theorem comp_flipVec_mem_lowDeg {m k : Nat} {q : (Fin m → Bool) → ZMod 2}
    (hq : q ∈ lowDegSubmodule m k) :
    (fun x => q (flipVec x)) ∈ lowDegSubmodule m k := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · intro f0 hf0
    rw [Finset.coe_image] at hf0
    rcases hf0 with ⟨T, hT, rfl⟩
    have hcard : T.card ≤ k := (Finset.mem_filter.mp hT).2
    have hfun : (fun x : Fin m → Bool => monoEval T (flipVec x)) =
        fun x => ∏ p ∈ T.image (fun i => (i, (0 : Fin 2))), oneHotVec x p := by
      funext x
      rw [Finset.prod_image (fun a _ b _ h => congrArg Prod.fst h)]
      unfold monoEval flipVec oneHotVec
      apply Finset.prod_congr rfl
      intro i _
      cases x i <;> simp
    rw [hfun]
    have hcard_img : (T.image (fun i => (i, (0 : Fin 2)))).card ≤ k :=
      Finset.card_image_le.trans hcard
    exact lowDeg_mono hcard_img (prod_oneHotVec_mem_lowDeg _)
  · exact Submodule.zero_mem _
  · intro u v _ _ hu hv
    exact Submodule.add_mem _ hu hv
  · intro c u _ hu
    exact Submodule.smul_mem _ c hu

/-- High-weight interpolation: on `m = 2k + 1` variables, any function agrees on
`{x | |x| ≥ k + 1}` with a multilinear polynomial of degree `≤ k`. -/
theorem exists_lowDeg_eq_on_highWeight (k : Nat) (g : (Fin (2 * k + 1) → Bool) → ZMod 2) :
    ∃ q ∈ lowDegSubmodule (2 * k + 1) k,
      ∀ x : Fin (2 * k + 1) → Bool, k + 1 ≤ (suppVec x).card → q x = g x := by
  obtain ⟨q0, hq0_mem, hq0_eq⟩ :=
    exists_lowDeg_eq_on_lowWeight (2 * k + 1) k (fun y => g (flipVec y))
  refine ⟨fun x => q0 (flipVec x), comp_flipVec_mem_lowDeg hq0_mem, ?_⟩
  intro x hx
  have hcard : (suppVec (flipVec x)).card ≤ k := by
    have hsum := suppVec_flipVec_card x
    omega
  dsimp only
  rw [hq0_eq (flipVec x) hcard, flipVec_involutive]

/-- Majority on `2k + 1` Boolean variables, valued in `ZMod 2`. -/
def majBit (k : Nat) (x : Fin (2 * k + 1) → Bool) : ZMod 2 :=
  if k + 1 ≤ (suppVec x).card then 1 else 0

/-- Every element of `lowDegSubmodule m d` is a `ZMod 2`-linear combination of
`monoEval T` for `T ∈ lowDegBasis m d`. -/
theorem exists_coeff_of_mem_lowDeg {m d : Nat} {h : (Fin m → Bool) → ZMod 2}
    (hh : h ∈ lowDegSubmodule m d) :
    ∃ c : lowDegBasis m d → ZMod 2, ∀ x, h x = ∑ T : lowDegBasis m d, c T * monoEval T.1 x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hh
  · intro f0 hf0
    rw [Finset.coe_image] at hf0
    rcases hf0 with ⟨T0, hT0, rfl⟩
    refine ⟨fun T => if T.1 = T0 then 1 else 0, ?_⟩
    intro x
    rw [Finset.sum_eq_single ⟨T0, hT0⟩]
    · simp
    · intro T _ hne
      have hne' : T.1 ≠ T0 := fun h => hne (Subtype.ext h)
      simp [hne']
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · refine ⟨fun _ => 0, ?_⟩
    intro x; simp
  · intro u v _ _ ⟨c1, hc1⟩ ⟨c2, hc2⟩
    refine ⟨fun T => c1 T + c2 T, ?_⟩
    intro x
    simp only [Pi.add_apply, hc1 x, hc2 x, add_mul, Finset.sum_add_distrib]
  · intro a u _ ⟨c, hc⟩
    refine ⟨fun T => a * c T, ?_⟩
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, hc x, Finset.mul_sum, mul_assoc]

/-- DISCHARGED (Smolensky 1993): any degree-`D` multilinear polynomial over
`ZMod 2` on `m = 2k + 1` variables agrees with `MAJ_m` on at most
`∑_{i=0}^{k+D} C(m, i)` inputs. -/
theorem smolensky_maj_card_le {k D : Nat} {p : (Fin (2 * k + 1) → Bool) → ZMod 2}
    (hp : p ∈ lowDegSubmodule (2 * k + 1) D) :
    (Finset.univ.filter (fun x : Fin (2 * k + 1) → Bool => p x = majBit k x)).card ≤
      (lowDegBasis (2 * k + 1) (k + D)).card := by
  classical
  set S : Finset (Fin (2 * k + 1) → Bool) :=
    Finset.univ.filter (fun x => p x = majBit k x)
  set B : Finset (Finset (Fin (2 * k + 1))) := lowDegBasis (2 * k + 1) (k + D)
  let evalLin : (B → ZMod 2) → (S → ZMod 2) :=
    fun c x => ∑ T : B, c T * monoEval T.1 x.1
  have hsurj : Function.Surjective evalLin := by
    intro f
    let g : (Fin (2 * k + 1) → Bool) → ZMod 2 :=
      fun x => if hx : x ∈ S then f ⟨x, hx⟩ else 0
    obtain ⟨qA, hqA_mem, hqA_eq⟩ := exists_lowDeg_eq_on_lowWeight (2 * k + 1) k g
    obtain ⟨qB, hqB_mem, hqB_eq⟩ := exists_lowDeg_eq_on_highWeight k g
    have hdiff : qB - qA ∈ lowDegSubmodule (2 * k + 1) k :=
      Submodule.sub_mem _ hqB_mem hqA_mem
    have hprod : (fun x => p x * (qB - qA) x) ∈ lowDegSubmodule (2 * k + 1) (k + D) := by
      have hm := lowDeg_mul hp hdiff
      exact lowDeg_mono (by omega) hm
    have hqA' : qA ∈ lowDegSubmodule (2 * k + 1) (k + D) :=
      lowDeg_mono (Nat.le_add_right k D) hqA_mem
    let hfun : (Fin (2 * k + 1) → Bool) → ZMod 2 :=
      fun x => qA x + p x * (qB - qA) x
    have hh_mem : hfun ∈ lowDegSubmodule (2 * k + 1) (k + D) :=
      Submodule.add_mem _ hqA' hprod
    obtain ⟨c, hc⟩ := exists_coeff_of_mem_lowDeg hh_mem
    refine ⟨c, ?_⟩
    funext ⟨x, hx⟩
    have hpx : p x = majBit k x := (Finset.mem_filter.mp hx).2
    have hval : evalLin c ⟨x, hx⟩ = hfun x := (hc x).symm
    rw [hval]
    change qA x + p x * (qB x - qA x) = f ⟨x, hx⟩
    have hgx : g x = f ⟨x, hx⟩ := by simp [g, hx]
    by_cases hcard : k + 1 ≤ (suppVec x).card
    · have hmaj : majBit k x = 1 := by simp [majBit, hcard]
      rw [hpx, hmaj, one_mul, add_sub_cancel, hqB_eq x hcard, hgx]
    · have hmaj : majBit k x = 0 := by simp [majBit, hcard]
      have hle : (suppVec x).card ≤ k := by omega
      rw [hpx, hmaj, zero_mul, add_zero, hqA_eq x hle, hgx]
  have hcard_le : Fintype.card (S → ZMod 2) ≤ Fintype.card (B → ZMod 2) :=
    Fintype.card_le_of_surjective evalLin hsurj
  simp only [Fintype.card_fun, Fintype.card_coe, ZMod.card] at hcard_le
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard_le

/-- Cardinality of `lowDegBasis m r` equals `∑_{i=0}^r C(m, i)`. -/
theorem card_lowDegBasis (m r : Nat) :
    (lowDegBasis m r).card = ∑ i ∈ Finset.range (r + 1), m.choose i := by
  classical
  have hbij : lowDegBasis m r =
      (Finset.range (r + 1)).biUnion (fun i => Finset.powersetCard i (Finset.univ : Finset (Fin m))) := by
    ext T
    simp only [lowDegBasis, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · intro hT; exact ⟨T.card, Nat.lt_succ_of_le hT, rfl⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hbij, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T hTi hTj
    have h1 := (Finset.mem_powersetCard.mp hTi).2
    have h2 := (Finset.mem_powersetCard.mp hTj).2
    exact hij (h1.symm.trans h2)

/-- Elementary `1 - x ≥ exp(-2x)` for `0 ≤ x ≤ 1/2`. -/
theorem exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : (1 : ℝ) ≤ (1 + 2 * x) * (1 - x) := by nlinarith
  have hpos : (0 : ℝ) < 1 + 2 * x := by linarith
  have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by
    linarith [Real.add_one_le_exp (2 * x)]
  have hinv1 : (Real.exp (2 * x))⁻¹ ≤ (1 + 2 * x)⁻¹ :=
    inv_anti₀ hpos hexp
  have hinv2 : (1 + 2 * x)⁻¹ ≤ 1 - x := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    exact h1
  calc Real.exp (-2 * x) = Real.exp (-(2 * x)) := by ring_nf
    _ = (Real.exp (2 * x))⁻¹ := Real.exp_neg (2 * x)
    _ ≤ (1 + 2 * x)⁻¹ := hinv1
    _ ≤ 1 - x := hinv2

/-- Upper-half monotonicity of binomial coefficients: for `k + 1 ≤ i`,
`C(2k + 1, i + 1) ≤ C(2k + 1, i)`. -/
theorem choose_succ_le_of_ge (k i : Nat) (hi : k + 1 ≤ i) :
    (2 * k + 1).choose (i + 1) ≤ (2 * k + 1).choose i := by
  by_cases hle : i + 1 ≤ 2 * k + 1
  · have hmul : (2 * k + 1).choose (i + 1) * (i + 1) = (2 * k + 1).choose i * (2 * k + 1 - i) := by
      have h := Nat.choose_succ_right_eq (2 * k + 1) i
      linarith
    have hlt : 2 * k + 1 - i ≤ i + 1 := by omega
    have h1 : (2 * k + 1).choose (i + 1) * (i + 1) ≤ (2 * k + 1).choose i * (i + 1) := by
      calc (2 * k + 1).choose (i + 1) * (i + 1)
          = (2 * k + 1).choose i * (2 * k + 1 - i) := hmul
        _ ≤ (2 * k + 1).choose i * (i + 1) := Nat.mul_le_mul_left _ hlt
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos i)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

theorem choose_anti_of_ge (k : Nat) {i j : Nat} (hi : k + 1 ≤ i) (hij : i ≤ j) :
    (2 * k + 1).choose j ≤ (2 * k + 1).choose i := by
  induction hij with
  | refl => exact le_rfl
  | @step b hle ih => exact (choose_succ_le_of_ge k b (hi.trans hle)).trans ih

/-- Upper-half sum of binomial coefficients for odd `m = 2k + 1`:
`∑_{i=k+1}^{2k+1} C(2k + 1, i) = 2^{2k}`. -/
theorem sum_choose_upper_half (k : Nat) :
    (∑ i ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose i) = 2 ^ (2 * k) := by
  have htot : (∑ i ∈ Finset.range (2 * k + 2), (2 * k + 1).choose i) = 2 ^ (2 * k + 1) :=
    Nat.sum_range_choose (2 * k + 1)
  have hsplit : Finset.range (2 * k + 2) =
      Finset.range (k + 1) ∪ Finset.Icc (k + 1) (2 * k + 1) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Icc (k + 1) (2 * k + 1)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2
    omega
  have hsymm : (∑ i ∈ Finset.range (k + 1), (2 * k + 1).choose i) =
      ∑ i ∈ Finset.Icc (k + 1) (2 * k + 1), (2 * k + 1).choose i := by
    refine Finset.sum_nbij (fun i => 2 * k + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_range] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      refine ⟨2 * k + 1 - j, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      exact (Nat.choose_symm (by omega)).symm
  rw [hsplit, Finset.sum_union hdisj, hsymm] at htot
  have hpow : 2 ^ (2 * k + 1) = 2 ^ (2 * k) + 2 ^ (2 * k) := by ring
  omega

/-- Ratio lower bound between `C(2k + 1, k + 2D)` and `C(2k + 1, k + 1)` when
`k ≥ 127` and `D ≤ √(2k + 1)`. -/
theorem choose_ratio_ge_exp_neg32 {k D : Nat} (hk : 127 ≤ k) (hDpos : 1 ≤ D)
    (hD : (D : ℝ) ≤ ((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) :
    Real.exp (-32) * ((2 * k + 1).choose (k + 1) : ℝ) ≤
      ((2 * k + 1).choose (k + 2 * D) : ℝ) := by
  have hm_eq : ((2 * k + 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
  have hDsq : (D : ℝ) ^ 2 ≤ 2 * (k : ℝ) + 1 := by
    have hnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    have hsq := mul_self_le_mul_self hnn hD
    have hrpow : (((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) *
        (((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) = ((2 * k + 1 : Nat) : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 * k + 1 : Nat) : ℝ))]
      norm_num
    rw [hrpow, hm_eq] at hsq
    nlinarith
  have h2D_le_k : 2 * D ≤ k := by
    have hreal : (2 * (D : ℝ)) ≤ (k : ℝ) := by
      have hkR : (127 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    exact_mod_cast hreal
  set x : ℝ := (4 * (D : ℝ)) / ((k : ℝ) + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hkR : (127 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    nlinarith
  have hstep : ∀ j : Nat, j < 2 * D - 1 →
      Real.exp (-2 * x) * ((2 * k + 1).choose (k + 1 + j) : ℝ) ≤
        ((2 * k + 1).choose (k + 1 + (j + 1)) : ℝ) := by
    intro j hj
    have hmulNat : (2 * k + 1).choose (k + 1 + j + 1) * (k + 1 + j + 1) =
        (2 * k + 1).choose (k + 1 + j) * (2 * k + 1 - (k + 1 + j)) := by
      have h := Nat.choose_succ_right_eq (2 * k + 1) (k + 1 + j)
      linarith
    have hsub : 2 * k + 1 - (k + 1 + j) = k - j := by omega
    have hle_jk : j ≤ k := by omega
    have hmulR : ((2 * k + 1).choose (k + 1 + (j + 1)) : ℝ) * ((k : ℝ) + 2 + (j : ℝ)) =
        ((2 * k + 1).choose (k + 1 + j) : ℝ) * ((k : ℝ) - (j : ℝ)) := by
      have h1 : ((2 * k + 1).choose (k + 1 + j + 1) * (k + 1 + j + 1) : ℝ) =
          ((2 * k + 1).choose (k + 1 + j) * (k - j) : ℝ) := by
        exact_mod_cast (hsub ▸ hmulNat)
      have hidx : k + 1 + (j + 1) = k + 1 + j + 1 := by omega
      rw [hidx]
      linarith
    have hden_pos : (0 : ℝ) < (k : ℝ) + 2 + (j : ℝ) := by positivity
    have h1mx : 1 - x ≤ ((k : ℝ) - (j : ℝ)) / ((k : ℝ) + 2 + (j : ℝ)) := by
      rw [le_div_iff₀ hden_pos]
      have hjR : (j : ℝ) + 1 ≤ 2 * (D : ℝ) := by
        have : j + 1 ≤ 2 * D := by omega
        exact_mod_cast this
      have hxmul : x * ((k : ℝ) + 1) = 4 * (D : ℝ) :=
        div_mul_cancel₀ _ (by positivity : ((k : ℝ) + 1) ≠ 0)
      have hxj : x * ((k : ℝ) + 2 + (j : ℝ)) ≥ 4 * (D : ℝ) := by
        have : (k : ℝ) + 1 ≤ (k : ℝ) + 2 + (j : ℝ) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this hx0]
      nlinarith
    have hexp_le : Real.exp (-2 * x) ≤ ((k : ℝ) - (j : ℝ)) / ((k : ℝ) + 2 + (j : ℝ)) :=
      (exp_neg_two_mul_le_one_sub hx0 hx1).trans h1mx
    have hchoose_nn : (0 : ℝ) ≤ ((2 * k + 1).choose (k + 1 + j) : ℝ) := Nat.cast_nonneg _
    have hmul_le := mul_le_mul_of_nonneg_right hexp_le hchoose_nn
    rw [div_mul_eq_mul_div, mul_comm ((k : ℝ) - (j : ℝ)), ← hmulR,
      mul_div_cancel_right₀ _ (ne_of_gt hden_pos)] at hmul_le
    exact hmul_le
  have hind : ∀ r : Nat, r ≤ 2 * D - 1 →
      Real.exp (-2 * (r : ℝ) * x) * ((2 * k + 1).choose (k + 1) : ℝ) ≤
        ((2 * k + 1).choose (k + 1 + r) : ℝ) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hr
      have h1 := ih (Nat.le_of_succ_le hr)
      have h2 := hstep r (by omega)
      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-2 * x))
      have hcomb : Real.exp (-2 * x) * (Real.exp (-2 * (r : ℝ) * x) *
          ((2 * k + 1).choose (k + 1) : ℝ)) =
          Real.exp (-2 * ((r + 1 : Nat) : ℝ) * x) * ((2 * k + 1).choose (k + 1) : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast; ring
      rw [hcomb] at h3
      exact h3.trans h2
  have hfinal := hind (2 * D - 1) le_rfl
  have hidx : k + 1 + (2 * D - 1) = k + 2 * D := by omega
  rw [hidx] at hfinal
  have hexp_bound : (-32 : ℝ) ≤ -2 * ((2 * D - 1 : Nat) : ℝ) * x := by
    have h2D1 : ((2 * D - 1 : Nat) : ℝ) ≤ 2 * (D : ℝ) := by
      have : 2 * D - 1 ≤ 2 * D := Nat.sub_le _ _
      exact_mod_cast this
    have hmul1 : 2 * ((2 * D - 1 : Nat) : ℝ) * x ≤ 4 * (D : ℝ) * x := by
      nlinarith
    have hmul2 : 4 * (D : ℝ) * x ≤ 32 := by
      have hval : 4 * (D : ℝ) * x = (16 * (D : ℝ) ^ 2) / ((k : ℝ) + 1) := by
        simp only [x]; ring
      rw [hval, div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      nlinarith
    linarith
  have hmono : Real.exp (-32) ≤ Real.exp (-2 * ((2 * D - 1 : Nat) : ℝ) * x) :=
    Real.exp_le_exp.mpr hexp_bound
  exact (mul_le_mul_of_nonneg_right hmono (Nat.cast_nonneg _)).trans hfinal

/-- Universal positive constant for the binomial tail lower bound at `k + √m + 1`. -/
noncomputable def smolenskyTailConst : ℝ :=
  1 / (2 * (Real.exp 32 + 1))

theorem smolenskyTailConst_pos : 0 < smolenskyTailConst := by
  unfold smolenskyTailConst
  positivity

/-- DISCHARGED: for odd `m = 2k + 1 ≥ 255` and `D ≤ √m`, the upper binomial tail
above `k + D` is at least `smolenskyTailConst > 0`. -/
theorem binom_tail_ge_const {k D : Nat} (hk : 127 ≤ k)
    (hD : (D : ℝ) ≤ ((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) :
    smolenskyTailConst ≤
      ((∑ i ∈ Finset.Icc (k + D + 1) (2 * k + 1), (2 * k + 1).choose i : Nat) : ℝ) /
        (2 : ℝ) ^ (2 * k + 1) := by
  by_cases hD0 : D = 0
  · subst hD0
    rw [Nat.add_zero, sum_choose_upper_half]
    have hratio : ((2 ^ (2 * k) : Nat) : ℝ) / (2 : ℝ) ^ (2 * k + 1) = 1 / 2 := by
      push_cast
      rw [pow_succ]
      have hpos : (2 : ℝ) ^ (2 * k) ≠ 0 := by positivity
      field_simp [hpos]
    rw [hratio]
    unfold smolenskyTailConst
    have hexp : (0 : ℝ) < Real.exp 32 := Real.exp_pos 32
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · have hDpos : 1 ≤ D := Nat.pos_of_ne_zero hD0
    have hratio := choose_ratio_ge_exp_neg32 hk hDpos hD
    have h2D_le_k : 2 * D ≤ k := by
      have hm_eq : ((2 * k + 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg D) hD
      have hrpow : (((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) *
          (((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) = ((2 * k + 1 : Nat) : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 * k + 1 : Nat) : ℝ))]
        norm_num
      rw [hrpow, hm_eq] at hsq
      have hkR : (127 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hreal : (2 * (D : ℝ)) ≤ (k : ℝ) := by nlinarith
      exact_mod_cast hreal
    set T : Nat := ∑ i ∈ Finset.Icc (k + D + 1) (2 * k + 1), (2 * k + 1).choose i
    set Mid : Nat := ∑ i ∈ Finset.Icc (k + 1) (k + D), (2 * k + 1).choose i
    have hsplit : 2 ^ (2 * k) = Mid + T := by
      rw [← sum_choose_upper_half k]
      have hunion : Finset.Icc (k + 1) (2 * k + 1) =
          Finset.Icc (k + 1) (k + D) ∪ Finset.Icc (k + D + 1) (2 * k + 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (k + 1) (k + D)) (Finset.Icc (k + D + 1) (2 * k + 1)) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hMid_le : Mid ≤ D * (2 * k + 1).choose (k + 1) := by
      calc Mid = ∑ i ∈ Finset.Icc (k + 1) (k + D), (2 * k + 1).choose i := rfl
        _ ≤ ∑ _i ∈ Finset.Icc (k + 1) (k + D), (2 * k + 1).choose (k + 1) := by
            apply Finset.sum_le_sum
            intro i hi
            exact choose_anti_of_ge k le_rfl (Finset.mem_Icc.mp hi).1
        _ = (Finset.Icc (k + 1) (k + D)).card * (2 * k + 1).choose (k + 1) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = D * (2 * k + 1).choose (k + 1) := by
            rw [Nat.card_Icc]; congr 1; omega
    have hT_ge : D * (2 * k + 1).choose (k + 2 * D) ≤ T := by
      have hsub : Finset.Icc (k + D + 1) (k + 2 * D) ⊆ Finset.Icc (k + D + 1) (2 * k + 1) := by
        intro i hi
        simp only [Finset.mem_Icc] at hi ⊢; omega
      calc D * (2 * k + 1).choose (k + 2 * D)
          = (Finset.Icc (k + D + 1) (k + 2 * D)).card * (2 * k + 1).choose (k + 2 * D) := by
            rw [Nat.card_Icc]; congr 1; omega
        _ = ∑ _i ∈ Finset.Icc (k + D + 1) (k + 2 * D), (2 * k + 1).choose (k + 2 * D) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ i ∈ Finset.Icc (k + D + 1) (k + 2 * D), (2 * k + 1).choose i := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' := Finset.mem_Icc.mp hi
            exact choose_anti_of_ge k (by omega) hi'.2
        _ ≤ T := Finset.sum_le_sum_of_subset hsub
    have hMid_R : (Mid : ℝ) ≤ (D : ℝ) * ((2 * k + 1).choose (k + 1) : ℝ) := by
      exact_mod_cast hMid_le
    have hT_R : (D : ℝ) * ((2 * k + 1).choose (k + 2 * D) : ℝ) ≤ (T : ℝ) := by
      exact_mod_cast hT_ge
    have hM_le_eT : (D : ℝ) * ((2 * k + 1).choose (k + 1) : ℝ) ≤ Real.exp 32 * (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg D)
      have h2 : Real.exp (-32) * ((D : ℝ) * ((2 * k + 1).choose (k + 1) : ℝ)) ≤ (T : ℝ) := by
        calc Real.exp (-32) * ((D : ℝ) * ((2 * k + 1).choose (k + 1) : ℝ))
            = (D : ℝ) * (Real.exp (-32) * ((2 * k + 1).choose (k + 1) : ℝ)) := by ring
          _ ≤ (D : ℝ) * ((2 * k + 1).choose (k + 2 * D) : ℝ) := h1
          _ ≤ (T : ℝ) := hT_R
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg 32)
      rw [← mul_assoc, ← Real.exp_add] at h3
      simpa using h3
    have hpow_le : (2 : ℝ) ^ (2 * k) ≤ (Real.exp 32 + 1) * (T : ℝ) := by
      have hspR : (2 : ℝ) ^ (2 * k) = (Mid : ℝ) + (T : ℝ) := by exact_mod_cast hsplit
      linarith
    have hpow_le2 : (2 : ℝ) ^ (2 * k + 1) ≤ (2 * (Real.exp 32 + 1)) * (T : ℝ) := by
      rw [pow_succ]; linarith
    unfold smolenskyTailConst
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Bit `t - 1` of `oneHotSumBits (2^t - 1)` is `MAJ_{2^t - 1}` (for `t ≥ 2`). -/
theorem oneHotSumBits_maj {t : Nat} (ht2 : 2 ≤ t)
    (x : Fin (2 * (2 ^ (t - 1) - 1) + 1) → Bool)
    (htlt : t - 1 < (2 * (2 ^ (t - 1) - 1) + 1) + 1) :
    oneHotSumBits (2 * (2 ^ (t - 1) - 1) + 1) x ⟨t - 1, htlt⟩ =
      majBit (2 ^ (t - 1) - 1) x := by
  unfold oneHotSumBits majBit
  have hpow_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hm_eq : 2 * (2 ^ (t - 1) - 1) + 1 = 2 ^ t - 1 := by
    have : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  have hsum_eq : (∑ i : Fin (2 * (2 ^ (t - 1) - 1) + 1), (if x i then (1 : Nat) else 0)) =
      (suppVec x).card := by
    unfold suppVec
    rw [Finset.card_filter]
  rw [hsum_eq]
  have hcard_le : (suppVec x).card ≤ 2 * (2 ^ (t - 1) - 1) + 1 := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_univ (suppVec x))
  have hthr : (2 ^ (t - 1) - 1) + 1 = 2 ^ (t - 1) := by omega
  by_cases h : (2 ^ (t - 1) - 1) + 1 ≤ (suppVec x).card
  · simp only [h, ↓reduceIte]
    have hge : 2 ^ (t - 1) ≤ (suppVec x).card := by omega
    have hlt : (suppVec x).card < 2 * 2 ^ (t - 1) := by omega
    have hdiv : (suppVec x).card / 2 ^ (t - 1) = 1 := by
      have h1 : 1 ≤ (suppVec x).card / 2 ^ (t - 1) :=
        (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have h2 : (suppVec x).card / 2 ^ (t - 1) < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      omega
    rw [hdiv]
    simp
  · simp only [h, ↓reduceIte]
    have hlt : (suppVec x).card < 2 ^ (t - 1) := by omega
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
    simp

/-- DISCHARGED (REFUTATION): mint_25's `MissingLemma_AlmanWilliams1hotSUMPointwise`
is FALSE as stated — its literal `D ≤ m^{1/2}` degree bound (dropping the `Õ`
from Alman-Williams 2015's `O(√(m log(1/δ)))`) violates Smolensky's (1993)
degree lower bound for `MAJ_m` over `ZMod 2` at `m = 2^t - 1`. -/
theorem not_missingLemma_AlmanWilliams1hotSUMPointwise :
    ¬ Mint25.MissingLemma_AlmanWilliams1hotSUMPointwise := by
  classical
  rintro ⟨errProb, herr, hev⟩
  rw [eventually_atTop] at hev
  obtain ⟨M0, hM0⟩ := hev
  have hpow : Tendsto (fun t : Nat => 2 ^ t - 1) atTop atTop := by
    refine Filter.tendsto_atTop.mpr (fun B => ?_)
    have h1 := Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)) (B + 1)
    filter_upwards [h1] with t ht
    omega
  have hlt : ∀ᶠ t in atTop, errProb (2 ^ t - 1) < smolenskyTailConst :=
    hpow.eventually (herr.eventually (Iio_mem_nhds smolenskyTailConst_pos))
  have hgeM : ∀ᶠ t in atTop, M0 ≤ 2 ^ t - 1 := hpow.eventually_ge_atTop M0
  have hge8 : ∀ᶠ t in atTop, 8 ≤ t := eventually_ge_atTop 8
  obtain ⟨t, ht_err, ht_M, ht8⟩ := (hlt.and (hgeM.and hge8)).exists
  set k : Nat := 2 ^ (t - 1) - 1
  have hk127 : 127 ≤ k := by
    have h1 : 2 ^ 7 ≤ 2 ^ (t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm_eq : 2 ^ t - 1 = 2 * k + 1 := by
    have h1 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    omega
  have hM' : M0 ≤ 2 * k + 1 := hm_eq ▸ ht_M
  obtain ⟨D, Rr, hRr, P, hdeg, hD, hcol⟩ := hM0 (2 * k + 1) hM'
  have htlt : t - 1 < (2 * k + 1) + 1 := by
    have := Nat.lt_two_pow_self (n := t - 1)
    omega
  -- Pointwise agreement on the full cube for bit t - 1 (= MAJ)
  let w0 : Spec (Finset.univ : Finset (Fin (2 * k + 1))) := fun _ => false
  have hpt : ∀ x : Fin (2 * k + 1) → Bool,
      (1 - errProb (2 * k + 1)) * (Rr : ℝ) ≤
        (((Finset.univ : Finset (Fin Rr)).filter
          (fun r => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x)).card : ℝ) := by
    intro x
    have hx := hcol Finset.univ w0 x (by simp [Column])
    have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
    rw [le_div_iff₀ hRrR] at hx
    refine hx.trans ?_
    have hsub : (Finset.univ : Finset (Fin Rr)).filter
          (fun r => (fun k_1 => (P r k_1).eval (oneHotVec x)) = oneHotSumBits (2 * k + 1) x) ⊆
        (Finset.univ : Finset (Fin Rr)).filter
          (fun r => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      refine ⟨hr.1, ?_⟩
      have h1 := congrFun hr.2 ⟨t - 1, htlt⟩
      rw [oneHotSumBits_maj (by omega) x htlt] at h1
      exact h1
    exact_mod_cast Finset.card_le_card hsub
  -- Sum over all x : Fin (2k + 1) → Bool and apply pigeonhole over r : Fin Rr
  have hsum_x : (1 - errProb (2 * k + 1)) * (Rr : ℝ) * (2 : ℝ) ^ (2 * k + 1) ≤
      ∑ r : Fin Rr,
        (((Finset.univ : Finset (Fin (2 * k + 1) → Bool)).filter
          (fun x => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x)).card : ℝ) := by
    have hcard_cube : (Fintype.card (Fin (2 * k + 1) → Bool) : ℝ) = (2 : ℝ) ^ (2 * k + 1) := by
      simp [Fintype.card_bool, Fintype.card_fin]
    calc (1 - errProb (2 * k + 1)) * (Rr : ℝ) * (2 : ℝ) ^ (2 * k + 1)
        = ∑ _x : Fin (2 * k + 1) → Bool, (1 - errProb (2 * k + 1)) * (Rr : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_cube]; ring
      _ ≤ ∑ x : Fin (2 * k + 1) → Bool,
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x)).card : ℝ) :=
          Finset.sum_le_sum (fun x _ => hpt x)
      _ = ∑ r : Fin Rr,
            (((Finset.univ : Finset (Fin (2 * k + 1) → Bool)).filter
              (fun x => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x)).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum]
          rw [Finset.sum_comm]
  -- Upper bound each r-summand by Smolensky's theorem
  have hsmol : ∀ r : Fin Rr,
      (((Finset.univ : Finset (Fin (2 * k + 1) → Bool)).filter
        (fun x => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x)).card : ℝ) ≤
      ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) := by
    intro r
    exact_mod_cast smolensky_maj_card_le
      (polyGate_eval_mem_lowDeg (P r ⟨t - 1, htlt⟩) (hdeg r ⟨t - 1, htlt⟩))
  have hbound : (1 - errProb (2 * k + 1)) * (Rr : ℝ) * (2 : ℝ) ^ (2 * k + 1) ≤
      (Rr : ℝ) * ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) := by
    calc (1 - errProb (2 * k + 1)) * (Rr : ℝ) * (2 : ℝ) ^ (2 * k + 1)
        ≤ ∑ r : Fin Rr,
            (((Finset.univ : Finset (Fin (2 * k + 1) → Bool)).filter
              (fun x => (P r ⟨t - 1, htlt⟩).eval (oneHotVec x) = majBit k x)).card : ℝ) := hsum_x
      _ ≤ ∑ _r : Fin Rr, ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) :=
          Finset.sum_le_sum (fun r _ => hsmol r)
      _ = (Rr : ℝ) * ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have h1 : (1 - errProb (2 * k + 1)) * (2 : ℝ) ^ (2 * k + 1) ≤
      ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) := by
    have h2 : (Rr : ℝ) * ((1 - errProb (2 * k + 1)) * (2 : ℝ) ^ (2 * k + 1)) ≤
        (Rr : ℝ) * ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) := by linarith
    exact le_of_mul_le_mul_left h2 hRrR
  -- Complement identity: lowDegBasis card + tail = 2^(2k+1)
  have hcompl : (lowDegBasis (2 * k + 1) (k + D)).card +
      (∑ i ∈ Finset.Icc (k + D + 1) (2 * k + 1), (2 * k + 1).choose i) = 2 ^ (2 * k + 1) := by
    rw [card_lowDegBasis]
    have hDle : k + D ≤ 2 * k + 1 := by
      have hm_eq' : ((2 * k + 1 : Nat) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
      have hsq := mul_self_le_mul_self (Nat.cast_nonneg D) hD
      have hrpow : (((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) *
          (((2 * k + 1 : Nat) : ℝ) ^ ((1 : ℝ) / 2)) = ((2 * k + 1 : Nat) : ℝ) := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < ((2 * k + 1 : Nat) : ℝ))]
        norm_num
      rw [hrpow, hm_eq'] at hsq
      have hkR : (127 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk127
      have hreal : (D : ℝ) ≤ (k : ℝ) := by nlinarith
      have hDk : D ≤ k := by exact_mod_cast hreal
      omega
    have hunion : Finset.range (2 * k + 2) =
        Finset.range (k + D + 1) ∪ Finset.Icc (k + D + 1) (2 * k + 1) := by
      ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.range (k + D + 1)) (Finset.Icc (k + D + 1) (2 * k + 1)) := by
      rw [Finset.disjoint_left]
      intro i h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
    rw [← Finset.sum_union hdisj, ← hunion]
    exact Nat.sum_range_choose (2 * k + 1)
  have hcomplR : ((lowDegBasis (2 * k + 1) (k + D)).card : ℝ) +
      ((∑ i ∈ Finset.Icc (k + D + 1) (2 * k + 1), (2 * k + 1).choose i : Nat) : ℝ) =
      (2 : ℝ) ^ (2 * k + 1) := by
    exact_mod_cast hcompl
  have htail := binom_tail_ge_const hk127 hD
  have htail_mul : smolenskyTailConst * (2 : ℝ) ^ (2 * k + 1) ≤
      ((∑ i ∈ Finset.Icc (k + D + 1) (2 * k + 1), (2 * k + 1).choose i : Nat) : ℝ) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1))).mp htail
  have herr_ge : smolenskyTailConst ≤ errProb (2 * k + 1) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 1) := by positivity
    nlinarith
  rw [hm_eq] at ht_err
  linarith

/-! ## Stage 67b: `PolyF2Gate` ring algebra and Razborov-Smolensky (1987) OR
probabilistic polynomial over `ZMod 2` -/

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by
  fin_cases a <;> rfl

theorem zmod2_natCast_eq_ite (n : Nat) :
    (n : ZMod 2) = (if n % 2 = 1 then (1 : ZMod 2) else 0) := by
  have h : (n : ZMod 2) = ((n % 2 : Nat) : ZMod 2) := by
    rw [ZMod.natCast_mod]
  rw [h]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by norm_num)
  interval_cases (n % 2) <;> decide

theorem prod_union_zmod2 {ι : Type*} [DecidableEq ι] (s t : Finset ι) (v : ι → ZMod 2) :
    (∏ i ∈ s, v i) * (∏ i ∈ t, v i) = ∏ i ∈ s ∪ t, v i := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, ← mul_assoc, mul_comm _ (v a), mul_assoc, ih]
    by_cases has : a ∈ s ∪ t
    · have hunion : s ∪ insert a t = s ∪ t := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Finset.mem_union.mp has
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
      rw [hunion, ← Finset.mul_prod_erase (s ∪ t) v has, ← mul_assoc, zmod2_mul_self]
    · have hunion : s ∪ insert a t = insert a (s ∪ t) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [hunion, Finset.prod_insert has]

/-- Constant-0 `PolyF2Gate`. -/
def gateZero {ι : Type*} : PolyF2Gate ι := ⟨∅⟩

/-- Constant-1 `PolyF2Gate`. -/
def gateOne {ι : Type*} : PolyF2Gate ι := ⟨{∅}⟩

/-- Single-variable `PolyF2Gate`. -/
def gateVar {ι : Type*} (a : ι) : PolyF2Gate ι := ⟨{{a}}⟩

/-- Addition (XOR) of two `PolyF2Gate`s over `ZMod 2`. -/
def gateAdd {ι : Type*} [DecidableEq ι] (P Q : PolyF2Gate ι) : PolyF2Gate ι :=
  ⟨symmDiff P.mons Q.mons⟩

/-- Multiplication of two `PolyF2Gate`s over `ZMod 2` (multilinearized via
`v i * v i = v i`). -/
def gateMul {ι : Type*} [DecidableEq ι] (P Q : PolyF2Gate ι) : PolyF2Gate ι :=
  ⟨((P.mons ×ˢ Q.mons).image (fun p => p.1 ∪ p.2)).filter
    (fun u => ((P.mons ×ˢ Q.mons).filter (fun p => p.1 ∪ p.2 = u)).card % 2 = 1)⟩

theorem eval_gateZero {ι : Type*} (v : ι → ZMod 2) :
    (gateZero : PolyF2Gate ι).eval v = 0 := by
  simp [gateZero, PolyF2Gate.eval]

theorem eval_gateOne {ι : Type*} (v : ι → ZMod 2) :
    (gateOne : PolyF2Gate ι).eval v = 1 := by
  simp [gateOne, PolyF2Gate.eval]

theorem eval_gateVar {ι : Type*} (a : ι) (v : ι → ZMod 2) :
    (gateVar a).eval v = v a := by
  simp [gateVar, PolyF2Gate.eval]

theorem deg_gateZero {ι : Type*} (D : Nat) :
    (gateZero : PolyF2Gate ι).DegreeBound D := by
  intro s hs; exact absurd hs (Finset.notMem_empty s)

theorem deg_gateOne {ι : Type*} (D : Nat) :
    (gateOne : PolyF2Gate ι).DegreeBound D := by
  intro s hs
  simp only [gateOne, Finset.mem_singleton] at hs
  subst hs; simp

theorem deg_gateVar {ι : Type*} (a : ι) {D : Nat} (hD : 1 ≤ D) :
    (gateVar a).DegreeBound D := by
  intro s hs
  simp only [gateVar, Finset.mem_singleton] at hs
  subst hs; simpa using hD

theorem eval_gateAdd {ι : Type*} [DecidableEq ι] (P Q : PolyF2Gate ι) (v : ι → ZMod 2) :
    (gateAdd P Q).eval v = P.eval v + Q.eval v := by
  unfold gateAdd PolyF2Gate.eval
  set f : Finset ι → ZMod 2 := fun s => ∏ i ∈ s, v i
  have hsd : symmDiff P.mons Q.mons = (P.mons \ Q.mons) ∪ (Q.mons \ P.mons) :=
    Finset.symmDiff_def P.mons Q.mons
  have hdisj : Disjoint (P.mons \ Q.mons) (Q.mons \ P.mons) :=
    Finset.disjoint_left.mpr (fun s h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1)
  have hP : ∑ s ∈ P.mons, f s =
      (∑ s ∈ P.mons \ Q.mons, f s) + (∑ s ∈ P.mons ∩ Q.mons, f s) := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter P.mons Q.mons), Finset.sdiff_union_inter]
  have hQ : ∑ s ∈ Q.mons, f s =
      (∑ s ∈ Q.mons \ P.mons, f s) + (∑ s ∈ P.mons ∩ Q.mons, f s) := by
    rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter Q.mons P.mons),
      Finset.inter_comm, Finset.sdiff_union_inter]
  rw [hsd, Finset.sum_union hdisj, hP, hQ]
  have hzero : (∑ s ∈ P.mons ∩ Q.mons, f s) + (∑ s ∈ P.mons ∩ Q.mons, f s) = 0 :=
    CharTwo.add_self_eq_zero _
  calc (∑ s ∈ P.mons \ Q.mons, f s) + (∑ s ∈ Q.mons \ P.mons, f s)
      = (∑ s ∈ P.mons \ Q.mons, f s) + (∑ s ∈ Q.mons \ P.mons, f s) + 0 := by rw [add_zero]
    _ = (∑ s ∈ P.mons \ Q.mons, f s) + (∑ s ∈ Q.mons \ P.mons, f s) +
          ((∑ s ∈ P.mons ∩ Q.mons, f s) + (∑ s ∈ P.mons ∩ Q.mons, f s)) := by rw [hzero]
    _ = ((∑ s ∈ P.mons \ Q.mons, f s) + (∑ s ∈ P.mons ∩ Q.mons, f s)) +
          ((∑ s ∈ Q.mons \ P.mons, f s) + (∑ s ∈ P.mons ∩ Q.mons, f s)) := by ring

theorem deg_gateAdd {ι : Type*} [DecidableEq ι] {P Q : PolyF2Gate ι} {d₁ d₂ : Nat}
    (hP : P.DegreeBound d₁) (hQ : Q.DegreeBound d₂) :
    (gateAdd P Q).DegreeBound (max d₁ d₂) := by
  intro s hs
  rw [gateAdd, Finset.mem_symmDiff] at hs
  rcases hs with ⟨h1, _⟩ | ⟨h2, _⟩
  · exact (hP s h1).trans (le_max_left _ _)
  · exact (hQ s h2).trans (le_max_right _ _)

theorem eval_gateMul {ι : Type*} [DecidableEq ι] (P Q : PolyF2Gate ι) (v : ι → ZMod 2) :
    (gateMul P Q).eval v = P.eval v * Q.eval v := by
  unfold gateMul PolyF2Gate.eval
  set prod := P.mons ×ˢ Q.mons
  set img := prod.image (fun p => p.1 ∪ p.2)
  have h1 : (∑ s ∈ P.mons, ∏ i ∈ s, v i) * (∑ t ∈ Q.mons, ∏ i ∈ t, v i) =
      ∑ p ∈ prod, ∏ i ∈ p.1 ∪ p.2, v i := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    exact prod_union_zmod2 p.1 p.2 v
  rw [h1]
  have hfib : (∑ p ∈ prod, ∏ i ∈ p.1 ∪ p.2, v i) =
      ∑ u ∈ img, ∑ p ∈ prod.filter (fun p => p.1 ∪ p.2 = u), ∏ i ∈ p.1 ∪ p.2, v i := by
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp)]
  rw [hfib]
  have h2 : (∑ u ∈ img, ∑ p ∈ prod.filter (fun p => p.1 ∪ p.2 = u), ∏ i ∈ p.1 ∪ p.2, v i) =
      ∑ u ∈ img, (if (prod.filter (fun p => p.1 ∪ p.2 = u)).card % 2 = 1
        then ∏ i ∈ u, v i else 0) := by
    apply Finset.sum_congr rfl
    intro u _
    have hcongr : (∑ p ∈ prod.filter (fun p => p.1 ∪ p.2 = u), ∏ i ∈ p.1 ∪ p.2, v i) =
        ∑ _p ∈ prod.filter (fun p => p.1 ∪ p.2 = u), ∏ i ∈ u, v i := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, zmod2_natCast_eq_ite]
    split_ifs <;> simp
  rw [h2, Finset.sum_filter]

theorem deg_gateMul {ι : Type*} [DecidableEq ι] {P Q : PolyF2Gate ι} {d₁ d₂ : Nat}
    (hP : P.DegreeBound d₁) (hQ : Q.DegreeBound d₂) :
    (gateMul P Q).DegreeBound (d₁ + d₂) := by
  intro u hu
  simp only [gateMul, Finset.mem_filter, Finset.mem_image, Finset.mem_product] at hu
  rcases hu.1 with ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
  exact (Finset.card_union_le s t).trans (Nat.add_le_add (hP s hs) (hQ t ht))

/-- Finite sum of `PolyF2Gate`s indexed by `Fin k`. -/
def gateFinSum {ι : Type*} [DecidableEq ι] : {k : Nat} → (Fin k → PolyF2Gate ι) → PolyF2Gate ι
  | 0, _ => gateZero
  | _ + 1, f => gateAdd (gateFinSum (f ∘ Fin.castSucc)) (f (Fin.last _))

theorem eval_gateFinSum {ι : Type*} [DecidableEq ι] {k : Nat} (f : Fin k → PolyF2Gate ι)
    (v : ι → ZMod 2) :
    (gateFinSum f).eval v = ∑ i : Fin k, (f i).eval v := by
  induction k with
  | zero => simp [gateFinSum, eval_gateZero]
  | succ k ih =>
    simp only [gateFinSum, eval_gateAdd, ih, Function.comp_apply, Fin.sum_univ_castSucc]

theorem deg_gateFinSum {ι : Type*} [DecidableEq ι] {k D : Nat} {f : Fin k → PolyF2Gate ι}
    (hf : ∀ i, (f i).DegreeBound D) :
    (gateFinSum f).DegreeBound D := by
  induction k with
  | zero => exact deg_gateZero D
  | succ k ih =>
    unfold gateFinSum
    have h1 := deg_gateAdd (ih (f := f ∘ Fin.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last k))
    simpa only [max_self] using h1

/-- Finite product of `PolyF2Gate`s indexed by `Fin k`. -/
def gateFinProd {ι : Type*} [DecidableEq ι] : {k : Nat} → (Fin k → PolyF2Gate ι) → PolyF2Gate ι
  | 0, _ => gateOne
  | _ + 1, f => gateMul (gateFinProd (f ∘ Fin.castSucc)) (f (Fin.last _))

theorem eval_gateFinProd {ι : Type*} [DecidableEq ι] {k : Nat} (f : Fin k → PolyF2Gate ι)
    (v : ι → ZMod 2) :
    (gateFinProd f).eval v = ∏ i : Fin k, (f i).eval v := by
  induction k with
  | zero => simp [gateFinProd, eval_gateOne]
  | succ k ih =>
    simp only [gateFinProd, eval_gateMul, ih, Function.comp_apply, Fin.prod_univ_castSucc]

theorem deg_gateFinProd {ι : Type*} [DecidableEq ι] {k D : Nat} {f : Fin k → PolyF2Gate ι}
    (hf : ∀ i, (f i).DegreeBound D) :
    (gateFinProd f).DegreeBound (k * D) := by
  induction k with
  | zero =>
    unfold gateFinProd
    simpa using deg_gateOne 0
  | succ k ih =>
    unfold gateFinProd
    have h1 := deg_gateMul (ih (fun i => hf i.castSucc)) (hf (Fin.last k))
    have hmul : k * D + D = (k + 1) * D := by ring
    rwa [hmul] at h1

/-- `OR` of `m` Boolean variables, valued in `ZMod 2`. -/
def orBit {m : Nat} (x : Fin m → Bool) : ZMod 2 :=
  if ∃ i, x i = true then 1 else 0

/-- Linear form `∑_{i : s i = true} x_i` as a degree-`1` `PolyF2Gate`. -/
def rsLinGate {m : Nat} (s : Fin m → Bool) : PolyF2Gate (Fin m × Fin 2) :=
  gateFinSum (fun i : Fin m => if s i then gateVar (i, 1) else gateZero)

theorem deg_rsLinGate {m : Nat} (s : Fin m → Bool) :
    (rsLinGate s).DegreeBound 1 := by
  apply deg_gateFinSum
  intro i
  split_ifs
  · exact deg_gateVar (i, 1) le_rfl
  · exact deg_gateZero 1

theorem eval_rsLinGate {m : Nat} (s x : Fin m → Bool) :
    (rsLinGate s).eval (oneHotVec x) =
      ∑ i : Fin m, (if s i then (if x i then (1 : ZMod 2) else 0) else 0) := by
  unfold rsLinGate
  rw [eval_gateFinSum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : s i = true <;> by_cases hx : x i = true <;>
    simp [hs, hx, eval_gateVar, eval_gateZero, oneHotVec]

/-- Razborov-Smolensky (1987) degree-`k` probabilistic polynomial gate for `OR_m`:
`1 + ∏_{t < k} (1 + ∑_{i ∈ S_t} x_i)` over `ZMod 2`. -/
def rsORGate {m k : Nat} (r : Fin k → (Fin m → Bool)) : PolyF2Gate (Fin m × Fin 2) :=
  gateAdd gateOne (gateFinProd (fun t : Fin k => gateAdd gateOne (rsLinGate (r t))))

theorem deg_rsORGate {m k : Nat} (r : Fin k → (Fin m → Bool)) :
    (rsORGate r).DegreeBound k := by
  unfold rsORGate
  have hprod : (gateFinProd (fun t : Fin k => gateAdd gateOne (rsLinGate (r t)))).DegreeBound (k * 1) := by
    apply deg_gateFinProd
    intro t
    have h := deg_gateAdd (deg_gateOne 1) (deg_rsLinGate (r t))
    simpa only [max_self] using h
  rw [mul_one] at hprod
  have h := deg_gateAdd (deg_gateOne k) hprod
  simpa only [max_self] using h

theorem eval_rsORGate {m k : Nat} (r : Fin k → (Fin m → Bool)) (x : Fin m → Bool) :
    (rsORGate r).eval (oneHotVec x) =
      1 + ∏ t : Fin k, (1 + (rsLinGate (r t)).eval (oneHotVec x)) := by
  unfold rsORGate
  rw [eval_gateAdd, eval_gateOne, eval_gateFinProd]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  rw [eval_gateAdd, eval_gateOne]

/-- For any nonzero `x : Fin m → Bool`, exactly half of `s : Fin m → Bool` have
`(rsLinGate s).eval (oneHotVec x) = 0`. -/
theorem card_rsLinGate_eq_zero {m : Nat} {x : Fin m → Bool} (hx : ∃ j0, x j0 = true) :
    2 * ((Finset.univ : Finset (Fin m → Bool)).filter
      (fun s => (rsLinGate s).eval (oneHotVec x) = 0)).card = 2 ^ m := by
  classical
  obtain ⟨j0, hj0⟩ := hx
  set Z0 := (Finset.univ : Finset (Fin m → Bool)).filter
    (fun s => (rsLinGate s).eval (oneHotVec x) = 0)
  set Z1 := (Finset.univ : Finset (Fin m → Bool)).filter
    (fun s => (rsLinGate s).eval (oneHotVec x) = 1)
  have hflip_eval : ∀ s : Fin m → Bool,
      (rsLinGate (Function.update s j0 (!s j0))).eval (oneHotVec x) =
        (rsLinGate s).eval (oneHotVec x) + 1 := by
    intro s
    rw [eval_rsLinGate, eval_rsLinGate]
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun i => if Function.update s j0 (!s j0) i then (if x i then (1 : ZMod 2) else 0) else 0)
      (Finset.mem_univ j0)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun i => if s i then (if x i then (1 : ZMod 2) else 0) else 0)
      (Finset.mem_univ j0)
    rw [← hsplit1, ← hsplit2]
    have hrest : ∑ i ∈ Finset.univ.erase j0,
          (if Function.update s j0 (!s j0) i then (if x i then (1 : ZMod 2) else 0) else 0) =
        ∑ i ∈ Finset.univ.erase j0,
          (if s i then (if x i then (1 : ZMod 2) else 0) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ j0 := (Finset.mem_erase.mp hi).1
      rw [Function.update_of_ne hne]
    rw [hrest, Function.update_self, hj0]
    cases hs : s j0
    · simp [add_comm]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, zero_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_right_comm, h11, zero_add]
  have hcard_eq : Z0.card = Z1.card := by
    refine Finset.card_bij (fun s _ => Function.update s j0 (!s j0)) ?_ ?_ ?_
    · intro s hs
      have h0 : (rsLinGate s).eval (oneHotVec x) = 0 := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_eval s, h0, zero_add]
    · intro a _ b _ hab
      have hinv := congrArg (fun f => Function.update f j0 (!f j0)) hab
      simpa [flip_involutive] using hinv
    · intro s hs
      have h1 : (rsLinGate s).eval (oneHotVec x) = 1 := (Finset.mem_filter.mp hs).2
      refine ⟨Function.update s j0 (!s j0), ?_, flip_involutive j0 s⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hflip_eval s, h1]
      decide
  have hdisj : Disjoint Z0 Z1 := by
    rw [Finset.disjoint_left]
    intro s h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    rw [e0] at e1
    exact zero_ne_one e1
  have hunion : Z0 ∪ Z1 = Finset.univ := by
    ext s
    simp only [Z0, Z1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    generalize hv : (rsLinGate s).eval (oneHotVec x) = v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htot : Z0.card + Z1.card = 2 ^ m := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  omega

/-- DISCHARGED (Razborov-Smolensky 1987): for every `m, k` and every `x : Fin m → Bool`,
`rsORGate` is a degree-`k` probabilistic `F₂`-polynomial computing `OR_m(x)` with
pointwise error at most `(1/2)^k`. -/
theorem razborovSmolensky_OR (m k : Nat) (x : Fin m → Bool) :
    (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤
      (((Finset.univ : Finset (Fin k → (Fin m → Bool))).filter
        (fun r => (rsORGate r).eval (oneHotVec x) = orBit x)).card : ℝ) /
      (Fintype.card (Fin k → (Fin m → Bool)) : ℝ) := by
  classical
  have hcard_all : Fintype.card (Fin k → (Fin m → Bool)) = (2 ^ m) ^ k := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin k → (Fin m → Bool)) : ℝ) := by
    rw [hcard_all]; positivity
  by_cases hx : ∃ j0, x j0 = true
  · have hor : orBit x = 1 := by simp [orBit, hx]
    set Z0 : Finset (Fin m → Bool) := (Finset.univ : Finset (Fin m → Bool)).filter
      (fun s => (rsLinGate s).eval (oneHotVec x) = 0)
    set Bad : Finset (Fin k → (Fin m → Bool)) :=
      Finset.univ.filter (fun r => (rsORGate r).eval (oneHotVec x) ≠ 1)
    set Good : Finset (Fin k → (Fin m → Bool)) :=
      Finset.univ.filter (fun r => (rsORGate r).eval (oneHotVec x) = 1)
    have hBad_eq : Bad = Fintype.piFinset (fun _ : Fin k => Z0) := by
      ext r
      simp only [Bad, Z0, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eval_rsORGate]
      constructor
      · intro hne t
        have hprod1 : (∏ s : Fin k, (1 + (rsLinGate (r s)).eval (oneHotVec x))) = 1 := by
          generalize hp : (∏ s : Fin k, (1 + (rsLinGate (r s)).eval (oneHotVec x))) = p at hne ⊢
          fin_cases p
          · exfalso; exact hne (by decide)
          · rfl
        have ht : 1 + (rsLinGate (r t)).eval (oneHotVec x) = 1 := by
          by_contra hnt
          have ht0 : 1 + (rsLinGate (r t)).eval (oneHotVec x) = 0 := by
            generalize hv : (1 + (rsLinGate (r t)).eval (oneHotVec x)) = v at hnt ⊢
            fin_cases v
            · rfl
            · exact absurd rfl hnt
          have h0 : (∏ s : Fin k, (1 + (rsLinGate (r s)).eval (oneHotVec x))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ t) ht0
          rw [h0] at hprod1
          exact zero_ne_one hprod1
        generalize hv : (rsLinGate (r t)).eval (oneHotVec x) = v at ht ⊢
        fin_cases v
        · rfl
        · exfalso; exact absurd ht (by decide)
      · intro hall
        have hprod1 : (∏ s : Fin k, (1 + (rsLinGate (r s)).eval (oneHotVec x))) = 1 := by
          apply Finset.prod_eq_one
          intro s _
          rw [hall s, add_zero]
        rw [hprod1]
        decide
    have hBad_card : Bad.card = Z0.card ^ k := by
      rw [hBad_eq, Fintype.card_piFinset_const]
    have hBad_mul : 2 ^ k * Bad.card = (2 ^ m) ^ k := by
      rw [hBad_card, ← mul_pow, card_rsLinGate_eq_zero hx]
    have hcompl : Good.card + Bad.card = (2 ^ m) ^ k := by
      rw [← hcard_all, ← Finset.card_univ]
      exact Finset.card_filter_add_card_filter_not _
    rw [hor]
    change (1 : ℝ) - (1 / 2 : ℝ) ^ k ≤ (Good.card : ℝ) / (Fintype.card (Fin k → (Fin m → Bool)) : ℝ)
    rw [hcard_all]
    have hBad_R : (Bad.card : ℝ) = ((2 ^ m : Nat) : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      have h1 : (2 : ℝ) ^ k * (Bad.card : ℝ) = ((2 ^ m : Nat) : ℝ) ^ k := by
        exact_mod_cast hBad_mul
      have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc (Bad.card : ℝ) = ((2 ^ m : Nat) : ℝ) ^ k / (2 : ℝ) ^ k := by
            rw [eq_div_iff h2, mul_comm]; exact h1
        _ = ((2 ^ m : Nat) : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
            rw [one_div, inv_pow, div_eq_mul_inv]
    have hGood_R : (Good.card : ℝ) = ((2 ^ m : Nat) : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) := by
      have h1 : (Good.card : ℝ) + (Bad.card : ℝ) = ((2 ^ m : Nat) : ℝ) ^ k := by
        exact_mod_cast hcompl
      linarith
    have hden_ne : (((2 ^ m : Nat) ^ k : Nat) : ℝ) ≠ 0 := by positivity
    rw [show (((2 ^ m) ^ k : Nat) : ℝ) = ((2 ^ m : Nat) : ℝ) ^ k by push_cast; rfl]
    rw [hGood_R, mul_div_cancel_left₀ _ (by positivity)]
  · have hor : orBit x = 0 := by simp [orBit, hx]
    have hall_good : (Finset.univ : Finset (Fin k → (Fin m → Bool))).filter
        (fun r => (rsORGate r).eval (oneHotVec x) = orBit x) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro r _
      rw [hor, eval_rsORGate]
      have hlin0 : ∀ t : Fin k, (rsLinGate (r t)).eval (oneHotVec x) = 0 := by
        intro t
        rw [eval_rsLinGate]
        apply Finset.sum_eq_zero
        intro i _
        have hxi : x i = false := by
          cases h : x i
          · rfl
          · exfalso; exact hx ⟨i, h⟩
        simp [hxi]
      have hprod1 : (∏ t : Fin k, (1 + (rsLinGate (r t)).eval (oneHotVec x))) = 1 := by
        apply Finset.prod_eq_one
        intro t _
        rw [hlin0 t, add_zero]
      rw [hprod1]
      decide
    rw [hall_good, Finset.card_univ, div_self (ne_of_gt hcard_pos)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
    linarith

/-! ## Stage 67c: Corrected paper-faithful `1hotSUM` engine (`Õ(√m)`) and
genuine reduction to bounded-output-weight `AlmanWilliamsPointwise` -/

/-- NAMED (corrected paper-faithful Alman-Williams 2015 / CTW Lemma 5.1 engine;
NOT proved, no instance claimed; reduce-loop CAPPED here). Same pointwise
statement as mint_25's `MissingLemma_AlmanWilliams1hotSUMPointwise` (refuted
above), with the literal `D ≤ m^{1/2}` replaced by `D ≤ m^{1/2 + γ}` (`γ > 0`),
matching the slides' `Õ(√m)` and Alman-Williams 2015's `O(√(m log(1/δ)))` and
consistent with Smolensky's (1993) lower bound. -/
def MissingLemma_AlmanWilliams1hotSUMPointwiseTilde (γ : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (D Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2)),
        (∀ r k, (P r k).DegreeBound D) ∧
        (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
        ∀ x : Fin m → Bool,
          (1 : ℝ) - errProb m ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (fun k => (P r k).eval (oneHotVec x)) =
                oneHotSumBits m x)).card : ℝ) / (Rr : ℝ)

/-- Output-gate weight bound for a `ThrThr2` circuit (`∀ j, |outW j| ≤ W0`). -/
def BoundedOutWeight {n h : Nat} (W0 : Nat) (C : ThrThr2 n h) : Prop :=
  ∀ j : Fin h, Int.natAbs (C.outW j) ≤ W0

/-- Output-gate weight bound for an `XorThrThr2` circuit (both sides). -/
def BoundedOutWeightCircuit {n h : Nat} (C : XorThrThr2 n h) (W0 : Nat) : Prop :=
  BoundedOutWeight W0 C.left ∧ BoundedOutWeight W0 C.right

/-- Pointwise transform-target engine for circuits with bounded output-gate
weights `W0 : Nat` (universal `W0`, paper-faithful). -/
def MissingLemma_AlmanWilliamsPointwiseOutBounded (ε : ℝ) (W0 : Nat) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
      BoundedOutWeightCircuit C W0 →
      ∃ (D Rr Aa : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
        (achoice : (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa),
        (∀ r a i, (P r a i).DegreeBound D) ∧
        (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
        ∀ (I : Finset (Fin n)) (w : Spec I),
          GoodColumn C I (extendSpec w) (boundBSeq ε n) →
          ∀ x ∈ Column n I (extendSpec w),
            (1 : ℝ) - errProb n ≤
              (((Finset.univ : Finset (Fin Rr)).filter
                (fun r => ∀ i : Fin 3,
                  (P r (achoice I w r) i).eval
                      (oneHotVec ((transform C).hiddenBits x)) =
                    ((transform C).poly i).eval
                      (oneHotVec ((transform C).hiddenBits x)))).card : ℝ) /
                (Rr : ℝ)

/-- Evaluate a literal substitution map `f : ι → Option (Option ι')` on `v : ι' → ZMod 2`:
`none ↦ 0`, `some none ↦ 1`, `some (some b) ↦ v b`. -/
def evalLitMap {ι ι' : Type*} (f : ι → Option (Option ι')) (v : ι' → ZMod 2) : ι → ZMod 2 :=
  fun a => match f a with
    | none => 0
    | some none => 1
    | some (some b) => v b

/-- Substitute variables of a monomial `s : Finset ι` under `f`: returns `none` if
some variable maps to `0`, otherwise `some` of the image finset of variables. -/
def substMono {ι ι' : Type*} [DecidableEq ι'] (f : ι → Option (Option ι'))
    (s : Finset ι) : Option (Finset ι') :=
  if ∃ a ∈ s, f a = none then none
  else some (s.biUnion (fun a => match f a with
    | some (some b) => {b}
    | _ => ∅))

theorem eval_substMono {ι ι' : Type*} [DecidableEq ι'] (f : ι → Option (Option ι'))
    (s : Finset ι) (v : ι' → ZMod 2) :
    (∏ a ∈ s, evalLitMap f v a) =
      match substMono f s with
      | none => 0
      | some t => ∏ b ∈ t, v b := by
  classical
  unfold substMono
  split_ifs with hzero
  · obtain ⟨a, ha, hfa⟩ := hzero
    exact Finset.prod_eq_zero ha (by simp [evalLitMap, hfa])
  · push Not at hzero
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hzs : ∀ x ∈ s, f x ≠ none := fun x hx => hzero x (Finset.mem_insert_of_mem hx)
      have hza : f a ≠ none := hzero a (Finset.mem_insert_self a s)
      rw [Finset.prod_insert ha, ih hzs, Finset.biUnion_insert]
      cases hfa : f a with
      | none => exact absurd hfa hza
      | some opt =>
        cases opt with
        | none =>
          simp [evalLitMap, hfa]
        | some b =>
          simp only [evalLitMap, hfa, Finset.singleton_union]
          by_cases hb : b ∈ s.biUnion (fun x => match f x with | some (some b') => {b'} | _ => ∅)
          · rw [Finset.insert_eq_of_mem hb,
              ← Finset.mul_prod_erase _ v hb, ← mul_assoc, zmod2_mul_self]
          · rw [Finset.prod_insert hb]

theorem card_substMono_le {ι ι' : Type*} [DecidableEq ι'] (f : ι → Option (Option ι'))
    {s : Finset ι} {t : Finset ι'} (h : substMono f s = some t) :
    t.card ≤ s.card := by
  classical
  unfold substMono at h
  split_ifs at h with hzero
  cases h
  calc (s.biUnion (fun a => match f a with | some (some b) => {b} | _ => ∅)).card
      ≤ ∑ a ∈ s, (match f a with | some (some b) => ({b} : Finset ι') | _ => ∅).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ s, 1 := by
        apply Finset.sum_le_sum
        intro a _
        cases f a with
        | none => simp
        | some opt => cases opt <;> simp
    _ = s.card := by simp

/-- Degree-preserving literal/constant substitution on a `PolyF2Gate`. -/
noncomputable def gateSubstLit {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (f : ι → Option (Option ι')) (G : PolyF2Gate ι) : PolyF2Gate ι' :=
  letI := Classical.decEq (Option (Finset ι'))
  let alive := G.mons.filter (fun s => (substMono f s).isSome)
  let imgs := alive.biUnion (fun s => match substMono f s with | some t => {t} | none => ∅)
  ⟨imgs.filter (fun t => (G.mons.filter (fun s => substMono f s = some t)).card % 2 = 1)⟩

theorem eval_gateSubstLit {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (f : ι → Option (Option ι')) (G : PolyF2Gate ι) (v : ι' → ZMod 2) :
    (gateSubstLit f G).eval v = G.eval (evalLitMap f v) := by
  classical
  unfold gateSubstLit PolyF2Gate.eval
  dsimp only
  set alive := G.mons.filter (fun s => (substMono f s).isSome)
  set imgs := alive.biUnion (fun s => match substMono f s with | some t => {t} | none => ∅)
  have hG : (∑ s ∈ G.mons, ∏ a ∈ s, evalLitMap f v a) =
      ∑ s ∈ alive, ∏ a ∈ s, evalLitMap f v a := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s _
    rw [eval_substMono]
    cases substMono f s <;> simp
  rw [hG]
  have hfib : (∑ s ∈ alive, ∏ a ∈ s, evalLitMap f v a) =
      ∑ t ∈ imgs, ∑ s ∈ alive.filter (fun s => substMono f s = some t),
        ∏ a ∈ s, evalLitMap f v a := by
    have hmap : ∀ s ∈ alive, (match substMono f s with | some t => t | none => ∅) ∈ imgs := by
      intro s hs
      have hsome : (substMono f s).isSome := (Finset.mem_filter.mp hs).2
      cases hst : substMono f s with
      | none => rw [hst] at hsome; simp at hsome
      | some t =>
        exact Finset.mem_biUnion.mpr ⟨s, hs, by simp [hst]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s
    simp only [Finset.mem_filter, alive]
    constructor
    · rintro ⟨⟨hs, hsome⟩, heq⟩
      cases hst : substMono f s with
      | none => rw [hst] at hsome; simp at hsome
      | some t' =>
        simp only [hst] at heq
        exact ⟨⟨hs, by simp⟩, by rw [heq]⟩
    · rintro ⟨⟨hs, hsome⟩, heq⟩
      exact ⟨⟨hs, hsome⟩, by simp [heq]⟩
  rw [hfib]
  have h2 : (∑ t ∈ imgs, ∑ s ∈ alive.filter (fun s => substMono f s = some t),
        ∏ a ∈ s, evalLitMap f v a) =
      ∑ t ∈ imgs, (if (G.mons.filter (fun s => substMono f s = some t)).card % 2 = 1
        then ∏ b ∈ t, v b else 0) := by
    apply Finset.sum_congr rfl
    intro t _
    have hfilt_eq : alive.filter (fun s => substMono f s = some t) =
        G.mons.filter (fun s => substMono f s = some t) := by
      ext s
      simp only [alive, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hs, _⟩, heq⟩; exact ⟨hs, heq⟩
      · rintro ⟨hs, heq⟩; exact ⟨⟨hs, by simp [heq]⟩, heq⟩
    rw [hfilt_eq]
    have hcongr : (∑ s ∈ G.mons.filter (fun s => substMono f s = some t),
          ∏ a ∈ s, evalLitMap f v a) =
        ∑ _s ∈ G.mons.filter (fun s => substMono f s = some t), ∏ b ∈ t, v b := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [eval_substMono, (Finset.mem_filter.mp hs).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, zmod2_natCast_eq_ite]
    split_ifs <;> simp
  rw [h2, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  have hfeq : (G.mons.filter (fun s => substMono f s = some t)).card =
      (G.mons.filter (fun s => substMono f s = some t)).card := rfl
  congr 1
  congr 1
  congr 1
  congr 1
  ext s
  simp

theorem deg_gateSubstLit {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (f : ι → Option (Option ι')) {G : PolyF2Gate ι} {D : Nat} (hdeg : G.DegreeBound D) :
    (gateSubstLit f G).DegreeBound D := by
  classical
  intro t ht
  simp only [gateSubstLit, Finset.mem_filter, Finset.mem_biUnion] at ht
  rcases ht.1 with ⟨s, hs_alive, ht_mem⟩
  have hs : s ∈ G.mons := hs_alive.1
  cases hst : substMono f s with
  | none =>
    simp [hst] at ht_mem
  | some t' =>
    simp only [hst, Finset.mem_singleton] at ht_mem
    subst ht_mem
    exact (card_substMono_le f hst).trans (hdeg s hs)

/-- Compose an arbitrary Boolean function `F : (Fin L → Bool) → Bool` with `L`
`PolyF2Gate`s by exact indicator interpolation (degree `≤ L * D`). -/
noncomputable def gateComposeBoolFn {ι : Type*} [DecidableEq ι] (L : Nat)
    (F : (Fin L → Bool) → Bool) (Q : Fin L → PolyF2Gate ι) : PolyF2Gate ι :=
  let e := Fintype.equivFin (Fin L → Bool)
  gateFinSum (fun idx : Fin (Fintype.card (Fin L → Bool)) =>
    let a := e.symm idx
    if F a then
      gateFinProd (fun k : Fin L => if a k then Q k else gateAdd gateOne (Q k))
    else gateZero)

theorem eval_gateComposeBoolFn {ι : Type*} [DecidableEq ι] (L : Nat)
    (F : (Fin L → Bool) → Bool) (Q : Fin L → PolyF2Gate ι) (v : ι → ZMod 2) :
    (gateComposeBoolFn L F Q).eval v =
      (if F (fun k => decide ((Q k).eval v = 1)) then (1 : ZMod 2) else 0) := by
  classical
  unfold gateComposeBoolFn
  rw [eval_gateFinSum]
  set e := Fintype.equivFin (Fin L → Bool)
  set target : Fin L → Bool := fun k => decide ((Q k).eval v = 1)
  have hterm : ∀ idx : Fin (Fintype.card (Fin L → Bool)),
      (if F (e.symm idx) then
        gateFinProd (fun k : Fin L => if e.symm idx k then Q k else gateAdd gateOne (Q k))
      else gateZero).eval v =
      if e.symm idx = target then (if F target then (1 : ZMod 2) else 0) else 0 := by
    intro idx
    set a := e.symm idx
    by_cases hFa : F a = true
    · simp only [hFa, ↓reduceIte, eval_gateFinProd]
      by_cases hat : a = target
      · rw [hat] at hFa ⊢
        simp only [hFa, ↓reduceIte]
        apply Finset.prod_eq_one
        intro k _
        by_cases hqk : (Q k).eval v = 1
        · simp [target, hqk]
        · have hqk0 : (Q k).eval v = 0 := by
            generalize hv : (Q k).eval v = val at hqk ⊢
            fin_cases val
            · rfl
            · exact absurd rfl hqk
          simp [target, eval_gateAdd, eval_gateOne, hqk0]
      · simp only [hat, ↓reduceIte]
        have hex : ∃ k : Fin L, a k ≠ target k := by
          by_contra hall
          push Not at hall
          exact hat (funext hall)
        obtain ⟨k, hk⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ k)
        by_cases hqk : (Q k).eval v = 1
        · have htk : target k = true := by simp [target, hqk]
          have hak : a k = false := by
            cases h : a k
            · rfl
            · exfalso; exact hk (h.trans htk.symm)
          simp [hak, eval_gateAdd, eval_gateOne, hqk]
          decide
        · have hqk0 : (Q k).eval v = 0 := by
            generalize hv : (Q k).eval v = val at hqk ⊢
            fin_cases val
            · rfl
            · exact absurd rfl hqk
          have htk : target k = false := by simp [target, hqk]
          have hak : a k = true := by
            cases h : a k
            · exfalso; exact hk (h.trans htk.symm)
            · rfl
          simp [hak, hqk0]
    · simp only [hFa, Bool.false_eq_true, ↓reduceIte, eval_gateZero]
      by_cases hat : a = target
      · rw [hat] at hFa
        simp [hat, hFa]
      · simp [hat]
  have hsum : (∑ idx : Fin (Fintype.card (Fin L → Bool)),
        (if F (e.symm idx) then
          gateFinProd (fun k : Fin L => if e.symm idx k then Q k else gateAdd gateOne (Q k))
        else gateZero).eval v) =
      ∑ idx : Fin (Fintype.card (Fin L → Bool)),
        if e.symm idx = target then (if F target then (1 : ZMod 2) else 0) else 0 :=
    Finset.sum_congr rfl (fun idx _ => hterm idx)
  rw [hsum, Finset.sum_eq_single (e target)]
  · simp
  · intro idx _ hne
    have hne' : e.symm idx ≠ target := fun h => hne (by rw [← h, Equiv.apply_symm_apply])
    simp [hne']
  · intro habs; exact absurd (Finset.mem_univ _) habs

theorem deg_gateComposeBoolFn {ι : Type*} [DecidableEq ι] {L D : Nat}
    (F : (Fin L → Bool) → Bool) {Q : Fin L → PolyF2Gate ι}
    (hQ : ∀ k, (Q k).DegreeBound D) :
    (gateComposeBoolFn L F Q).DegreeBound (L * D) := by
  unfold gateComposeBoolFn
  apply deg_gateFinSum
  intro idx
  dsimp only
  split_ifs
  · apply deg_gateFinProd
    intro k
    split_ifs
    · exact hQ k
    · have h := deg_gateAdd (deg_gateOne D) (hQ k)
      simpa only [max_self] using h
  · exact deg_gateZero (L * D)

/-- Reconstruct a natural number from its `L` binary bits. -/
def bitsToNat {L : Nat} (b : Fin L → Bool) : Nat :=
  ∑ k : Fin L, if b k then 2 ^ k.val else 0

theorem bitsToNat_of_lt_two_pow : ∀ {L N : Nat}, N < 2 ^ L →
    bitsToNat (fun k : Fin L => decide ((N / 2 ^ k.val) % 2 = 1)) = N
  | 0, N, hN => by
    simp only [pow_zero] at hN
    simp [bitsToNat]; omega
  | L + 1, N, hN => by
    unfold bitsToNat
    rw [Fin.sum_univ_succ]
    have hdiv_lt : N / 2 < 2 ^ L := by
      rw [pow_succ'] at hN; omega
    have ih := bitsToNat_of_lt_two_pow (L := L) (N := N / 2) hdiv_lt
    unfold bitsToNat at ih
    have hshift : (∑ k : Fin L,
          if decide ((N / 2 ^ (k.succ).val) % 2 = 1) then 2 ^ (k.succ).val else 0) =
        2 * (∑ k : Fin L,
          if decide (((N / 2) / 2 ^ k.val) % 2 = 1) then 2 ^ k.val else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hpow : 2 ^ (k.succ).val = 2 * 2 ^ k.val := by
        simp only [Fin.val_succ, pow_succ']
      have hdiv : N / 2 ^ (k.succ).val = (N / 2) / 2 ^ k.val := by
        rw [hpow, Nat.div_div_eq_div_mul]
      rw [hdiv, hpow]
      split_ifs <;> ring
    rw [hshift, ih]
    simp only [Fin.val_zero, pow_zero, Nat.div_one]
    have hmod : N % 2 < 2 := Nat.mod_lt N (by norm_num)
    interval_cases h : N % 2 <;> simp <;> omega

theorem bitsToNat_oneHotSumBits {m L : Nat} (y : Fin m → Bool)
    (hmL : m < 2 ^ L) (hLle : L ≤ m + 1) :
    bitsToNat (fun k : Fin L =>
      decide (oneHotSumBits m y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hLle⟩ = 1)) =
      ∑ i : Fin m, (if y i then (1 : Nat) else 0) := by
  set N : Nat := ∑ i : Fin m, (if y i then (1 : Nat) else 0)
  have hNle : N ≤ m := by
    calc N = (Finset.univ.filter (fun i : Fin m => y i = true)).card := by
          rw [Finset.card_filter]
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hNlt : N < 2 ^ L := Nat.lt_of_le_of_lt hNle hmL
  have hbit_eq : (fun k : Fin L =>
      decide (oneHotSumBits m y ⟨k.val, Nat.lt_of_lt_of_le k.isLt hLle⟩ = 1)) =
      (fun k : Fin L => decide ((N / 2 ^ k.val) % 2 = 1)) := by
    funext k
    unfold oneHotSumBits
    change decide ((((N / 2 ^ k.val) % 2 : Nat) : ZMod 2) = 1) =
      decide ((N / 2 ^ k.val) % 2 = 1)
    have hmod : (N / 2 ^ k.val) % 2 < 2 := Nat.mod_lt _ (by norm_num)
    interval_cases ((N / 2 ^ k.val) % 2) <;> decide
  rw [hbit_eq]
  exact bitsToNat_of_lt_two_pow hNlt

/-- Column reduction of a bounded-output-weight `ThrThr2` gate on a `B`-good
column to an unweighted sum of `B * W0` literal slots (each slot is either
constant `false`, a hidden bit `b_j`, or a negated hidden bit `!b_j`). -/
theorem exists_column_slot_reduction {n h B W0 : Nat} (C : ThrThr2 n h)
    (hW : BoundedOutWeight W0 C) (I : Finset (Fin n)) (w : Spec I)
    (hB : nonConstHiddenCount C I (extendSpec w) ≤ B) :
    ∃ (constPart : Int) (slotLit : Fin (B * W0) → Option (Fin h × Bool)),
      ∀ x ∈ Column n I (extendSpec w),
        (∑ j : Fin h, C.outW j * (if (C.hidden j).eval x then (1 : Int) else 0)) =
          constPart + ∑ u : Fin (B * W0),
            (if (match slotLit u with
              | none => false
              | some (j, true) => (C.hidden j).eval x
              | some (j, false) => !((C.hidden j).eval x)) then (1 : Int) else 0) := by
  classical
  set col := Column n I (extendSpec w)
  set S : Finset (Fin h) :=
    Finset.univ.filter (fun j => GateNonConstOnColumn (C.hidden j) col)
  have hScard : S.card ≤ B := hB
  let emb : S ↪ Fin B :=
    (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb (by simpa [Fintype.card_coe] using hScard))
  let eProd : Fin B × Fin W0 ≃ Fin (B * W0) := finProdFinEquiv
  let slotLit : Fin (B * W0) → Option (Fin h × Bool) := fun u =>
    let p := eProd.symm u
    if h : ∃ j : S, emb j = p.1 then
      let j := Classical.choose h
      if p.2.val < Int.natAbs (C.outW j.1) then
        some (j.1, decide (0 ≤ C.outW j.1))
      else none
    else none
  let constPart : Int :=
    (∑ j ∈ Finset.univ \ S, C.outW j * (if (C.hidden j).eval (extendSpec w) then (1 : Int) else 0)) +
    (∑ j ∈ S, if 0 ≤ C.outW j then (0 : Int) else C.outW j)
  refine ⟨constPart, slotLit, ?_⟩
  intro x hx
  have hx0 : extendSpec w ∈ col := by simp [col, Column]
  have hconst : ∀ j ∈ Finset.univ \ S, (C.hidden j).eval x = (C.hidden j).eval (extendSpec w) := by
    intro j hj
    have hnot : ¬ GateNonConstOnColumn (C.hidden j) col := by
      have hns : j ∉ S := (Finset.mem_sdiff.mp hj).2
      simpa [S] using hns
    by_contra hne
    exact hnot ⟨x, hx, extendSpec w, hx0, hne⟩
  have hsplit : (∑ j : Fin h, C.outW j * (if (C.hidden j).eval x then (1 : Int) else 0)) =
      (∑ j ∈ Finset.univ \ S, C.outW j * (if (C.hidden j).eval (extendSpec w) then (1 : Int) else 0)) +
      (∑ j ∈ S, C.outW j * (if (C.hidden j).eval x then (1 : Int) else 0)) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hconst j hj]
  rw [hsplit]
  have hslot_sum : (∑ u : Fin (B * W0),
        (if (match slotLit u with
          | none => false
          | some (j, true) => (C.hidden j).eval x
          | some (j, false) => !((C.hidden j).eval x)) then (1 : Int) else 0)) =
      ∑ j ∈ S, (Int.natAbs (C.outW j) : Int) *
        (if (if 0 ≤ C.outW j then (C.hidden j).eval x else !((C.hidden j).eval x))
          then (1 : Int) else 0) := by
    rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
    have hinner : ∀ b : Fin B,
        (∑ t : Fin W0,
          (if (match slotLit (eProd (b, t)) with
            | none => false
            | some (j, true) => (C.hidden j).eval x
            | some (j, false) => !((C.hidden j).eval x)) then (1 : Int) else 0)) =
        if h : ∃ j : S, emb j = b then
          let j := Classical.choose h
          (Int.natAbs (C.outW j.1) : Int) *
            (if (if 0 ≤ C.outW j.1 then (C.hidden j.1).eval x else !((C.hidden j.1).eval x))
              then (1 : Int) else 0)
        else 0 := by
      intro b
      by_cases hb : ∃ j : S, emb j = b
      · simp only [hb, ↓reduceDIte]
        set j := Classical.choose hb
        have hjW : Int.natAbs (C.outW j.1) ≤ W0 := hW j.1
        have hterm : ∀ t : Fin W0,
            (if (match slotLit (eProd (b, t)) with
              | none => false
              | some (j', true) => (C.hidden j').eval x
              | some (j', false) => !((C.hidden j').eval x)) then (1 : Int) else 0) =
            if t.val < Int.natAbs (C.outW j.1) then
              (if (if 0 ≤ C.outW j.1 then (C.hidden j.1).eval x else !((C.hidden j.1).eval x))
                then (1 : Int) else 0)
            else 0 := by
          intro t
          have hsl : slotLit (eProd (b, t)) =
              if t.val < Int.natAbs (C.outW j.1) then
                some (j.1, decide (0 ≤ C.outW j.1))
              else none := by
            simp only [slotLit, Equiv.symm_apply_apply, hb, ↓reduceDIte, j]
          rw [hsl]
          by_cases ht : t.val < Int.natAbs (C.outW j.1)
          · by_cases hw : 0 ≤ C.outW j.1 <;> simp [ht, hw]
          · simp [ht]
        rw [Finset.sum_congr rfl (fun t _ => hterm t), ← Finset.sum_filter, Finset.sum_const,
          nsmul_eq_mul]
        have hcard_t : ((Finset.univ : Finset (Fin W0)).filter
            (fun t => t.val < Int.natAbs (C.outW j.1))).card = Int.natAbs (C.outW j.1) := by
          trans (Finset.range (Int.natAbs (C.outW j.1))).card
          · refine Finset.card_bij (fun (t : Fin W0) _ => t.val) ?_ ?_ ?_
            · intro t ht
              exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
            · intro a _ b _ hab; exact Fin.ext hab
            · intro k hk
              have hk' : k < Int.natAbs (C.outW j.1) := Finset.mem_range.mp hk
              exact ⟨⟨k, Nat.lt_of_lt_of_le hk' hjW⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
          · exact Finset.card_range _
        rw [hcard_t]
      · simp only [hb, ↓reduceDIte]
        apply Finset.sum_eq_zero
        intro t _
        have hsl : slotLit (eProd (b, t)) = none := by
          simp only [slotLit, Equiv.symm_apply_apply, hb, ↓reduceDIte]
        rw [hsl]
        simp
    rw [Finset.sum_congr rfl (fun b _ => hinner b)]
    rw [← Finset.sum_attach S]
    have hfilt : (∑ b : Fin B,
        if h : ∃ j : S, emb j = b then
          let j := Classical.choose h
          (Int.natAbs (C.outW j.1) : Int) *
            (if (if 0 ≤ C.outW j.1 then (C.hidden j.1).eval x else !((C.hidden j.1).eval x))
              then (1 : Int) else 0)
        else 0) =
        ∑ b ∈ (Finset.univ : Finset S).image emb,
          if h : ∃ j : S, emb j = b then
            let j := Classical.choose h
            (Int.natAbs (C.outW j.1) : Int) *
              (if (if 0 ≤ C.outW j.1 then (C.hidden j.1).eval x else !((C.hidden j.1).eval x))
                then (1 : Int) else 0)
          else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      have hno : ¬ ∃ j : S, emb j = b := by
        rintro ⟨j, rfl⟩
        exact hb (Finset.mem_image_of_mem emb (Finset.mem_univ j))
      simp [hno]
    rw [hfilt, Finset.sum_image (fun a _ b _ hab => emb.injective hab)]
    apply Finset.sum_congr rfl
    intro j _
    have hex : ∃ j' : S, emb j' = emb j := ⟨j, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hjeq : Classical.choose hex = j := emb.injective (Classical.choose_spec hex)
    rw [hjeq]
  rw [hslot_sum]
  dsimp only [constPart]
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hw : 0 ≤ C.outW j
  · simp only [hw, ↓reduceIte, zero_add]
    have habs : (Int.natAbs (C.outW j) : Int) = C.outW j := Int.natAbs_of_nonneg hw
    rw [habs]
  · simp only [hw, ↓reduceIte]
    have hw_neg : C.outW j < 0 := not_le.mp hw
    have habs : (Int.natAbs (C.outW j) : Int) = -C.outW j := Int.ofNat_natAbs_of_nonpos (le_of_lt hw_neg)
    rw [habs]
    cases (C.hidden j).eval x <;> simp

/-- Helper: build the literal-substitution map `Fin m × Fin 2 → Option (Option ((Fin h ⊕ Fin h) × Fin 2))`
mapping a one-hot slot vector `oneHotVec (slotEval slotLit x)` onto
`oneHotVec ((transform C).hiddenBits x)`. -/
def slotLitToOneHotMap {h m : Nat} (side : Fin h → Fin h ⊕ Fin h)
    (slotLit : Fin m → Option (Fin h × Bool)) :
    Fin m × Fin 2 → Option (Option ((Fin h ⊕ Fin h) × Fin 2)) :=
  fun p =>
    match slotLit p.1 with
    | none => if p.2 = 1 then none else some none
    | some (j, true) => some (some (side j, p.2))
    | some (j, false) => some (some (side j, if p.2 = 1 then 0 else 1))

theorem evalLitMap_slotLitToOneHotMap_left {n h m : Nat} (C : XorThrThr2 n h)
    (slotLit : Fin m → Option (Fin h × Bool)) (x : Fin n → Bool) :
    evalLitMap (slotLitToOneHotMap Sum.inl slotLit)
        (oneHotVec ((transform C).hiddenBits x)) =
      oneHotVec (fun u : Fin m =>
        match slotLit u with
        | none => false
        | some (j, true) => (C.left.hidden j).eval x
        | some (j, false) => !((C.left.hidden j).eval x)) := by
  funext ⟨u, b⟩
  unfold evalLitMap slotLitToOneHotMap oneHotVec TransformedCircuit.hiddenBits transform
  cases hsu : slotLit u with
  | none =>
    fin_cases b <;> simp [hsu]
  | some p =>
    rcases p with ⟨j, sgn⟩
    cases sgn <;> fin_cases b <;> cases hxj : (C.left.hidden j).eval x <;> simp [hsu, hxj]

theorem evalLitMap_slotLitToOneHotMap_right {n h m : Nat} (C : XorThrThr2 n h)
    (slotLit : Fin m → Option (Fin h × Bool)) (x : Fin n → Bool) :
    evalLitMap (slotLitToOneHotMap Sum.inr slotLit)
        (oneHotVec ((transform C).hiddenBits x)) =
      oneHotVec (fun u : Fin m =>
        match slotLit u with
        | none => false
        | some (j, true) => (C.right.hidden j).eval x
        | some (j, false) => !((C.right.hidden j).eval x)) := by
  funext ⟨u, b⟩
  unfold evalLitMap slotLitToOneHotMap oneHotVec TransformedCircuit.hiddenBits transform
  cases hsu : slotLit u with
  | none =>
    fin_cases b <;> simp [hsu]
  | some p =>
    rcases p with ⟨j, sgn⟩
    cases sgn <;> fin_cases b <;> cases hxj : (C.right.hidden j).eval x <;> simp [hsu, hxj]

/-- Asymptotic growth of `boundBSeq ε n * W0` for `0 < ε < 1` and `1 ≤ W0`. -/
theorem tendsto_boundBSeq_mul {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {W0 : Nat} (hW0 : 1 ≤ W0) :
    Tendsto (fun n : Nat => boundBSeq ε n * W0) atTop atTop := by
  have hexp : (0 : ℝ) < 2 - ε / 2 := by linarith
  have hrpow : Tendsto (fun n : Nat => ((n : ℝ) ^ (2 - ε / 2))) atTop atTop :=
    (tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop
  refine Filter.tendsto_atTop.mpr (fun M => ?_)
  have hev := Filter.tendsto_atTop.mp hrpow ((M : ℝ) + 1)
  filter_upwards [hev] with n hn
  have hB : M ≤ boundBSeq ε n := by
    unfold boundBSeq
    exact Nat.le_floor (by linarith)
  calc M = M * 1 := (Nat.mul_one M).symm
    _ ≤ boundBSeq ε n * W0 := Nat.mul_le_mul hB hW0

/-- Asymptotic degree bound: for `0 < ε < 1`, `1 ≤ W0`, and `0 < γ < ε / 24`,
eventually `2 * Nat.clog 2 (m n + 1) * (m n)^{1/2 + γ} ≤ n^{1 - ε/6}` where
`m n = boundBSeq ε n * W0`. -/
theorem eventually_two_clog_mul_rpow_le {ε γ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ0 : 0 < γ) (hγ : γ < ε / 24) {W0 : Nat} (hW0 : 1 ≤ W0) :
    ∀ᶠ n : Nat in atTop,
      2 * ((Nat.clog 2 (boundBSeq ε n * W0 + 1) : Nat) : ℝ) *
        ((boundBSeq ε n * W0 : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ) ≤
      (n : ℝ) ^ (1 - ε / 6) := by
  set α : ℝ := (2 - ε / 2) * ((1 : ℝ) / 2 + γ)
  have hα_lt : α < 1 - ε / 6 := by
    dsimp only [α]; nlinarith
  set δ : ℝ := (1 - ε / 6) - α
  have hδ : 0 < δ := sub_pos.mpr hα_lt
  have hlog_div : Tendsto (fun n : Nat => Real.log (n : ℝ) / (n : ℝ) ^ δ) atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
    exact h1.comp tendsto_natCast_atTop_atTop
  have hone_div : Tendsto (fun n : Nat => (1 : ℝ) / (n : ℝ) ^ δ) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : Nat => ((n : ℝ) ^ δ)⁻¹) atTop (nhds 0) :=
      ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    simpa [one_div] using h1
  set C0 : ℝ := 2 * ((W0 : ℝ) ^ ((1 : ℝ) / 2 + γ))
  have hC0_pos : 0 < C0 := by
    have hW0R : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hW0
    positivity
  set C1 : ℝ := C0 * (1 + Real.log ((W0 : ℝ) + 1) / Real.log 2)
  set C2 : ℝ := C0 * (2 / Real.log 2)
  have hcomb : Tendsto (fun n : Nat => C1 * ((1 : ℝ) / (n : ℝ) ^ δ) +
      C2 * (Real.log (n : ℝ) / (n : ℝ) ^ δ)) atTop (nhds 0) := by
    have h1 := hone_div.const_mul C1
    have h2 := hlog_div.const_mul C2
    simpa using h1.add h2
  have hev_lt : ∀ᶠ n : Nat in atTop,
      C1 * ((1 : ℝ) / (n : ℝ) ^ δ) + C2 * (Real.log (n : ℝ) / (n : ℝ) ^ δ) < 1 :=
    hcomb.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hev_lt, eventually_ge_atTop 2] with n hn_lt hn2
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hW0R_pos : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hW0
  have hB_le : (boundBSeq ε n : ℝ) ≤ (n : ℝ) ^ (2 - ε / 2) := by
    unfold boundBSeq
    exact Nat.floor_le (by positivity)
  have hm_le : ((boundBSeq ε n * W0 : Nat) : ℝ) ≤ (W0 : ℝ) * (n : ℝ) ^ (2 - ε / 2) := by
    push_cast
    nlinarith [hB_le]
  have hm_rpow : ((boundBSeq ε n * W0 : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ) ≤
      (W0 : ℝ) ^ ((1 : ℝ) / 2 + γ) * (n : ℝ) ^ α := by
    calc ((boundBSeq ε n * W0 : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ)
        ≤ ((W0 : ℝ) * (n : ℝ) ^ (2 - ε / 2)) ^ ((1 : ℝ) / 2 + γ) :=
          Real.rpow_le_rpow (by positivity) hm_le (by linarith)
      _ = (W0 : ℝ) ^ ((1 : ℝ) / 2 + γ) * ((n : ℝ) ^ (2 - ε / 2)) ^ ((1 : ℝ) / 2 + γ) :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = (W0 : ℝ) ^ ((1 : ℝ) / 2 + γ) * (n : ℝ) ^ α := by
          rw [← Real.rpow_mul (by positivity)]
  -- Bound Nat.clog 2 (m + 1) ≤ 1 + (log (W0 + 1) + 2 log n) / log 2
  set L : Nat := Nat.clog 2 (boundBSeq ε n * W0 + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_le : (L : ℝ) ≤ 1 + (Real.log ((W0 : ℝ) + 1) + 2 * Real.log (n : ℝ)) / Real.log 2 := by
    by_cases hL0 : L = 0
    · rw [hL0, Nat.cast_zero]
      have h1 : 0 ≤ Real.log ((W0 : ℝ) + 1) := Real.log_nonneg (by linarith)
      have h2 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hnR_ge1
      have h3 : 0 ≤ (Real.log ((W0 : ℝ) + 1) + 2 * Real.log (n : ℝ)) / Real.log 2 := by positivity
      linarith
    · have hLpos : 1 ≤ L := Nat.pos_of_ne_zero hL0
      have hpow_lt : 2 ^ (L - 1) < boundBSeq ε n * W0 + 1 :=
        (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega : L - 1 < L)
      have hpow_R : (2 : ℝ) ^ (L - 1) ≤ ((boundBSeq ε n * W0 + 1 : Nat) : ℝ) := by
        exact_mod_cast le_of_lt hpow_lt
      have hm1_le : ((boundBSeq ε n * W0 + 1 : Nat) : ℝ) ≤ ((W0 : ℝ) + 1) * (n : ℝ) ^ (2 : Nat) := by
        have hn2_ge : (n : ℝ) ^ (2 - ε / 2) ≤ (n : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR_ge1 (by linarith)
        have hn2_eq : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ (2 : Nat) := by norm_cast
        rw [hn2_eq] at hn2_ge
        have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 : Nat) := one_le_pow₀ hnR_ge1
        push_cast at hm_le ⊢
        nlinarith [hm_le, hn2_ge, hn2_ge1, hW0R_pos]
      have hlog_le : Real.log ((2 : ℝ) ^ (L - 1)) ≤ Real.log (((W0 : ℝ) + 1) * (n : ℝ) ^ (2 : Nat)) :=
        Real.log_le_log (by positivity) (hpow_R.trans hm1_le)
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
      have hcast : ((L - 1 : Nat) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub hLpos, Nat.cast_one]
      rw [hcast] at hlog_le
      have hdiv : (L : ℝ) - 1 ≤ (Real.log ((W0 : ℝ) + 1) + 2 * Real.log (n : ℝ)) / Real.log 2 := by
        rw [le_div_iff₀ hlog2_pos]
        simpa using hlog_le
      linarith
  have hnd_pos : (0 : ℝ) < (n : ℝ) ^ δ := Real.rpow_pos_of_pos hnR_pos δ
  have hC0L : C0 * (L : ℝ) ≤ (n : ℝ) ^ δ := by
    have h1 : C0 * (L : ℝ) / (n : ℝ) ^ δ ≤
        C1 * ((1 : ℝ) / (n : ℝ) ^ δ) + C2 * (Real.log (n : ℝ) / (n : ℝ) ^ δ) := by
      have hmul := mul_le_mul_of_nonneg_left hL_le (le_of_lt hC0_pos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hnd_pos)
      calc C0 * (L : ℝ) / (n : ℝ) ^ δ
          ≤ C0 * (1 + (Real.log ((W0 : ℝ) + 1) + 2 * Real.log (n : ℝ)) / Real.log 2) / (n : ℝ) ^ δ := hdiv
        _ = C1 * ((1 : ℝ) / (n : ℝ) ^ δ) + C2 * (Real.log (n : ℝ) / (n : ℝ) ^ δ) := by
            simp only [C1, C2]; ring
    have hlt1 : C0 * (L : ℝ) / (n : ℝ) ^ δ ≤ 1 := h1.trans (le_of_lt hn_lt)
    exact (div_le_one hnd_pos).mp hlt1
  calc 2 * (L : ℝ) * ((boundBSeq ε n * W0 : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ)
      ≤ 2 * (L : ℝ) * ((W0 : ℝ) ^ ((1 : ℝ) / 2 + γ) * (n : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hm_rpow (by positivity)
    _ = (C0 * (L : ℝ)) * (n : ℝ) ^ α := by simp only [C0]; ring
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ α :=
        mul_le_mul_of_nonneg_right hC0L (by positivity)
    _ = (n : ℝ) ^ (δ + α) := (Real.rpow_add hnR_pos δ α).symm
    _ = (n : ℝ) ^ (1 - ε / 6) := by congr 1; dsimp only [δ]; ring

/-- DISCHARGED (GENUINE REDUCTION): for every `0 < ε < 1`, universal
output-weight bound `W0 : Nat`, and `0 < γ < ε / 24`, the corrected
paper-faithful `1hotSUM` engine `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ`
implies `MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`. -/
theorem almanWilliamsPointwiseOutBounded_of_1hotSUMTilde {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat)
    (h1hot : MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) :
    MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0 := by
  classical
  by_cases hW0 : W0 = 0
  · -- Trivial case W0 = 0: all output weights are 0, so outPredL and outPredR are constant!
    subst hW0
    refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn h C _ hCW
    let P0 : Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) := fun i =>
      if i = 0 then (if C.left.outT ≤ 0 then gateOne else gateZero)
      else if i = 1 then (if C.right.outT ≤ 0 then gateOne else gateZero)
      else (if C.left.outT ≤ 0 ∧ C.right.outT ≤ 0 then gateOne else gateZero)
    refine ⟨0, 1, 1, Nat.zero_lt_one, fun _ _ i => P0 i, fun _ _ _ => ⟨0, Nat.zero_lt_one⟩,
      ?_, ?_, ?_⟩
    · intro _ _ i
      dsimp only [P0]
      split_ifs <;> first | exact deg_gateOne 0 | exact deg_gateZero 0
    · simp only [Nat.cast_zero]
      positivity
    · intro I w _ x _
      have hL0 : ∀ j : Fin h, C.left.outW j = 0 := fun j =>
        Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hCW.1 j))
      have hR0 : ∀ j : Fin h, C.right.outW j = 0 := fun j =>
        Int.natAbs_eq_zero.mp (Nat.le_zero.mp (hCW.2 j))
      have hmatch : ∀ i : Fin 3,
          (P0 i).eval (oneHotVec ((transform C).hiddenBits x)) =
            ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x)) := by
        intro i
        fin_cases i
        · change (if C.left.outT ≤ 0 then gateOne else gateZero).eval _ =
              (indicatorPoly (outPredL C)).eval (oneHotVec ((transform C).hiddenBits x))
          rw [eval_indicatorPoly_oneHot]
          unfold outPredL
          simp only [hL0, zero_mul, Finset.sum_const_zero]
          by_cases hT : C.left.outT ≤ 0 <;> simp [hT, eval_gateOne, eval_gateZero]
        · change (if C.right.outT ≤ 0 then gateOne else gateZero).eval _ =
              (indicatorPoly (outPredR C)).eval (oneHotVec ((transform C).hiddenBits x))
          rw [eval_indicatorPoly_oneHot]
          unfold outPredR
          simp only [hR0, zero_mul, Finset.sum_const_zero]
          by_cases hT : C.right.outT ≤ 0 <;> simp [hT, eval_gateOne, eval_gateZero]
        · change (if C.left.outT ≤ 0 ∧ C.right.outT ≤ 0 then gateOne else gateZero).eval _ =
              (indicatorPoly (fun b => outPredL C b ∧ outPredR C b)).eval
                (oneHotVec ((transform C).hiddenBits x))
          rw [eval_indicatorPoly_oneHot]
          unfold outPredL outPredR
          simp only [hL0, hR0, zero_mul, Finset.sum_const_zero]
          by_cases hT : C.left.outT ≤ 0 ∧ C.right.outT ≤ 0 <;> simp [hT, eval_gateOne, eval_gateZero]
      have hfilt : (Finset.univ : Finset (Fin 1)).filter
          (fun _ => ∀ i : Fin 3,
            (P0 i).eval (oneHotVec ((transform C).hiddenBits x)) =
              ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x))) = Finset.univ :=
        Finset.filter_true_of_mem (fun _ _ => hmatch)
      rw [hfilt]
      simp
  · have hW0pos : 1 ≤ W0 := Nat.pos_of_ne_zero hW0
    obtain ⟨errProb, herr, hev⟩ := h1hot
    have hm_tend : Tendsto (fun n : Nat => boundBSeq ε n * W0) atTop atTop :=
      tendsto_boundBSeq_mul hε0 hε1 hW0pos
    refine ⟨fun n => 2 * errProb (boundBSeq ε n * W0), ?_, ?_⟩
    · have h1 := (herr.comp hm_tend).const_mul 2
      simpa using h1
    · have hev_m : ∀ᶠ n : Nat in atTop,
          ∃ (D Rr : Nat) (_hRr : 0 < Rr)
            (P : Fin Rr → Fin (boundBSeq ε n * W0 + 1) →
              PolyF2Gate (Fin (boundBSeq ε n * W0) × Fin 2)),
            (∀ r k, (P r k).DegreeBound D) ∧
            (D : ℝ) ≤ ((boundBSeq ε n * W0 : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ) ∧
            ∀ y : Fin (boundBSeq ε n * W0) → Bool,
              (1 : ℝ) - errProb (boundBSeq ε n * W0) ≤
                (((Finset.univ : Finset (Fin Rr)).filter
                  (fun r => (fun k => (P r k).eval (oneHotVec y)) =
                    oneHotSumBits (boundBSeq ε n * W0) y)).card : ℝ) / (Rr : ℝ) :=
        hm_tend.eventually hev
      have hev_deg := eventually_two_clog_mul_rpow_le hε0 hε1 hγ0 hγ hW0pos
      filter_upwards [hev_m, hev_deg] with n hn_m hn_deg
      intro h C _ hCW
      set m : Nat := boundBSeq ε n * W0
      obtain ⟨D0, Rr, hRr, P1hot, hdeg0, hD0, hpt0⟩ := hn_m
      set L : Nat := Nat.clog 2 (m + 1)
      have hm_lt_pow : m < 2 ^ L := by
        have hle : m + 1 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
        omega
      have hL_le : L ≤ m + 1 := by
        rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
        exact le_of_lt (Nat.lt_two_pow_self (n := m + 1))
      -- Index `a : Fin Aa` enumerates all pairs `(I, w) : Σ I : Finset (Fin n), Spec I`
      let SpecPair := Σ I : Finset (Fin n), Spec I
      let eSpec : SpecPair ≃ Fin (Fintype.card SpecPair) := Fintype.equivFin SpecPair
      let Aa : Nat := Fintype.card SpecPair
      -- For each pair `p = ⟨I, w⟩`, if `GoodColumn`, extract left & right slot reductions
      let buildGate : Fin Rr → SpecPair → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
        fun r p i =>
          if hg : GoodColumn C p.1 (extendSpec p.2) (boundBSeq ε n) then
            have hBL : nonConstHiddenCount C.left p.1 (extendSpec p.2) ≤ boundBSeq ε n :=
              le_trans (Nat.le_add_right _ _) hg
            have hBR : nonConstHiddenCount C.right p.1 (extendSpec p.2) ≤ boundBSeq ε n :=
              le_trans (Nat.le_add_left _ _) hg
            let exL := exists_column_slot_reduction C.left hCW.1 p.1 p.2 hBL
            let constL := Classical.choose exL
            let slotL := Classical.choose (Classical.choose_spec exL)
            let exR := exists_column_slot_reduction C.right hCW.2 p.1 p.2 hBR
            let constR := Classical.choose exR
            let slotR := Classical.choose (Classical.choose_spec exR)
            let QL : Fin L → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) := fun k =>
              gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)
            let QR : Fin L → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) := fun k =>
              gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)
            let gateL : PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
              gateComposeBoolFn L (fun bits => decide (C.left.outT ≤ constL + (bitsToNat bits : Int))) QL
            let gateR : PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2) :=
              gateComposeBoolFn L (fun bits => decide (C.right.outT ≤ constR + (bitsToNat bits : Int))) QR
            if i = 0 then gateL
            else if i = 1 then gateR
            else gateMul gateL gateR
          else gateZero
      refine ⟨2 * (L * D0), Rr, Aa, hRr,
        fun r a i => buildGate r (eSpec.symm a) i,
        fun I w _ => eSpec ⟨I, w⟩, ?_, ?_, ?_⟩
      · -- Degree bound ≤ 2 * (L * D0)
        intro r a i
        dsimp only [buildGate]
        by_cases hg : GoodColumn C (eSpec.symm a).1 (extendSpec (eSpec.symm a).2) (boundBSeq ε n)
        · simp only [hg, ↓reduceDIte]
          have hBL : nonConstHiddenCount C.left (eSpec.symm a).1 (extendSpec (eSpec.symm a).2) ≤ boundBSeq ε n :=
            le_trans (Nat.le_add_right _ _) hg
          have hBR : nonConstHiddenCount C.right (eSpec.symm a).1 (extendSpec (eSpec.symm a).2) ≤ boundBSeq ε n :=
            le_trans (Nat.le_add_left _ _) hg
          let exL := exists_column_slot_reduction C.left hCW.1 (eSpec.symm a).1 (eSpec.symm a).2 hBL
          let slotL := Classical.choose (Classical.choose_spec exL)
          let exR := exists_column_slot_reduction C.right hCW.2 (eSpec.symm a).1 (eSpec.symm a).2 hBR
          let slotR := Classical.choose (Classical.choose_spec exR)
          have hQL : ∀ k : Fin L,
              (gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)).DegreeBound D0 :=
            fun k => deg_gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
              (hdeg0 r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)
          have hQR : ∀ k : Fin L,
              (gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)).DegreeBound D0 :=
            fun k => deg_gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
              (hdeg0 r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)
          have hGL : (gateComposeBoolFn L
              (fun bits => decide (C.left.outT ≤ Classical.choose exL + (bitsToNat bits : Int)))
              (fun k => gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩))).DegreeBound (L * D0) :=
            deg_gateComposeBoolFn _ hQL
          have hGR : (gateComposeBoolFn L
              (fun bits => decide (C.right.outT ≤ Classical.choose exR + (bitsToNat bits : Int)))
              (fun k => gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩))).DegreeBound (L * D0) :=
            deg_gateComposeBoolFn _ hQR
          by_cases hi0 : i = 0
          · simp only [hi0, ↓reduceIte]
            intro s hs; exact (hGL s hs).trans (by omega)
          · simp only [hi0, ↓reduceIte]
            by_cases hi1 : i = 1
            · simp only [hi1, ↓reduceIte]
              intro s hs; exact (hGR s hs).trans (by omega)
            · simp only [hi1, ↓reduceIte]
              have hmul := deg_gateMul hGL hGR
              have heq : L * D0 + L * D0 = 2 * (L * D0) := by ring
              rwa [heq] at hmul
        · simp only [hg, ↓reduceDIte]
          exact deg_gateZero _
      · -- Asymptotic degree bound: 2 * (L * D0) ≤ n^(1 - ε/6)
        have h1 : ((2 * (L * D0) : Nat) : ℝ) = 2 * (L : ℝ) * (D0 : ℝ) := by
          push_cast; ring
        rw [h1]
        calc 2 * (L : ℝ) * (D0 : ℝ)
            ≤ 2 * (L : ℝ) * ((m : Nat) : ℝ) ^ ((1 : ℝ) / 2 + γ) :=
              mul_le_mul_of_nonneg_left hD0 (by positivity)
          _ ≤ (n : ℝ) ^ (1 - ε / 6) := hn_deg
      · -- Pointwise accuracy via union bound over left & right 1hotSUM
        intro I w hg x hx
        have hBL : nonConstHiddenCount C.left I (extendSpec w) ≤ boundBSeq ε n :=
          le_trans (Nat.le_add_right _ _) hg
        have hBR : nonConstHiddenCount C.right I (extendSpec w) ≤ boundBSeq ε n :=
          le_trans (Nat.le_add_left _ _) hg
        set exL := exists_column_slot_reduction C.left hCW.1 I w hBL
        set constL := Classical.choose exL
        set slotL := Classical.choose (Classical.choose_spec exL)
        have hspecL := Classical.choose_spec (Classical.choose_spec exL)
        set exR := exists_column_slot_reduction C.right hCW.2 I w hBR
        set constR := Classical.choose exR
        set slotR := Classical.choose (Classical.choose_spec exR)
        have hspecR := Classical.choose_spec (Classical.choose_spec exR)
        let yL : Fin m → Bool := fun u =>
          match slotL u with
          | none => false
          | some (j, true) => (C.left.hidden j).eval x
          | some (j, false) => !((C.left.hidden j).eval x)
        let yR : Fin m → Bool := fun u =>
          match slotR u with
          | none => false
          | some (j, true) => (C.right.hidden j).eval x
          | some (j, false) => !((C.right.hidden j).eval x)
        set GoodL : Finset (Fin Rr) := Finset.univ.filter
          (fun r => (fun k => (P1hot r k).eval (oneHotVec yL)) = oneHotSumBits m yL)
        set GoodR : Finset (Fin Rr) := Finset.univ.filter
          (fun r => (fun k => (P1hot r k).eval (oneHotVec yR)) = oneHotSumBits m yR)
        have hGoodL : (1 : ℝ) - errProb m ≤ (GoodL.card : ℝ) / (Rr : ℝ) := by
          simpa [GoodL, m] using hpt0 yL
        have hGoodR : (1 : ℝ) - errProb m ≤ (GoodR.card : ℝ) / (Rr : ℝ) := by
          simpa [GoodR, m] using hpt0 yR
        set GoodAll : Finset (Fin Rr) := Finset.univ.filter (fun r => ∀ i : Fin 3,
          (buildGate r (eSpec.symm (eSpec ⟨I, w⟩)) i).eval
              (oneHotVec ((transform C).hiddenBits x)) =
            ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x)))
        have hsub : GoodL ∩ GoodR ⊆ GoodAll := by
          intro r hr
          rw [Finset.mem_inter] at hr
          have hrL : (fun k => (P1hot r k).eval (oneHotVec yL)) = oneHotSumBits m yL :=
            (Finset.mem_filter.mp hr.1).2
          have hrR : (fun k => (P1hot r k).eval (oneHotVec yR)) = oneHotSumBits m yR :=
            (Finset.mem_filter.mp hr.2).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ r, ?_⟩
          have hsumL_int : (∑ j : Fin h, C.left.outW j *
                (if (C.left.hidden j).eval x then (1 : Int) else 0)) =
              constL + ((∑ u : Fin m, (if yL u then (1 : Nat) else 0) : Nat) : Int) := by
            rw [hspecL x hx]; push_cast; rfl
          have hsumR_int : (∑ j : Fin h, C.right.outW j *
                (if (C.right.hidden j).eval x then (1 : Int) else 0)) =
              constR + ((∑ u : Fin m, (if yR u then (1 : Nat) else 0) : Nat) : Int) := by
            rw [hspecR x hx]; push_cast; rfl
          -- Evaluate GL and GR at oneHotVec ((transform C).hiddenBits x)
          have hevalL : (gateComposeBoolFn L
              (fun bits => decide (C.left.outT ≤ constL + (bitsToNat bits : Int)))
              (fun k => gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩))).eval
              (oneHotVec ((transform C).hiddenBits x)) =
              (if outPredL C ((transform C).hiddenBits x) then (1 : ZMod 2) else 0) := by
            rw [eval_gateComposeBoolFn]
            have hbits : (fun k : Fin L =>
                decide ((gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                  (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)).eval
                  (oneHotVec ((transform C).hiddenBits x)) = 1)) =
                (fun k : Fin L =>
                  decide (oneHotSumBits m yL ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩ = 1)) := by
              funext k
              rw [eval_gateSubstLit, evalLitMap_slotLitToOneHotMap_left]
              have hk := congrFun hrL ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩
              dsimp only [yL] at hk ⊢
              rw [hk]
            rw [hbits, bitsToNat_oneHotSumBits yL hm_lt_pow hL_le, ← hsumL_int]
            unfold outPredL TransformedCircuit.hiddenBits transform
            simp only [Sum.elim_inl, decide_eq_true_eq]
            exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
          have hevalR : (gateComposeBoolFn L
              (fun bits => decide (C.right.outT ≤ constR + (bitsToNat bits : Int)))
              (fun k => gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩))).eval
              (oneHotVec ((transform C).hiddenBits x)) =
              (if outPredR C ((transform C).hiddenBits x) then (1 : ZMod 2) else 0) := by
            rw [eval_gateComposeBoolFn]
            have hbits : (fun k : Fin L =>
                decide ((gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                  (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)).eval
                  (oneHotVec ((transform C).hiddenBits x)) = 1)) =
                (fun k : Fin L =>
                  decide (oneHotSumBits m yR ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩ = 1)) := by
              funext k
              rw [eval_gateSubstLit, evalLitMap_slotLitToOneHotMap_right]
              have hk := congrFun hrR ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩
              dsimp only [yR] at hk ⊢
              rw [hk]
            rw [hbits, bitsToNat_oneHotSumBits yR hm_lt_pow hL_le, ← hsumR_int]
            unfold outPredR TransformedCircuit.hiddenBits transform
            simp only [Sum.elim_inr, decide_eq_true_eq]
            exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
          intro i
          rw [Equiv.symm_apply_apply]
          dsimp only [buildGate]
          simp only [hg, ↓reduceDIte]
          fin_cases i
          · change (gateComposeBoolFn L
              (fun bits => decide (C.left.outT ≤ constL + (bitsToNat bits : Int)))
              (fun k => gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩))).eval
                (oneHotVec ((transform C).hiddenBits x)) =
              (indicatorPoly (outPredL C)).eval (oneHotVec ((transform C).hiddenBits x))
            rw [eval_indicatorPoly_oneHot]
            exact hevalL
          · change (gateComposeBoolFn L
              (fun bits => decide (C.right.outT ≤ constR + (bitsToNat bits : Int)))
              (fun k => gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩))).eval
                (oneHotVec ((transform C).hiddenBits x)) =
              (indicatorPoly (outPredR C)).eval (oneHotVec ((transform C).hiddenBits x))
            rw [eval_indicatorPoly_oneHot]
            exact hevalR
          · change (gateMul
              (gateComposeBoolFn L
                (fun bits => decide (C.left.outT ≤ constL + (bitsToNat bits : Int)))
                (fun k => gateSubstLit (slotLitToOneHotMap Sum.inl slotL)
                  (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)))
              (gateComposeBoolFn L
                (fun bits => decide (C.right.outT ≤ constR + (bitsToNat bits : Int)))
                (fun k => gateSubstLit (slotLitToOneHotMap Sum.inr slotR)
                  (P1hot r ⟨k.val, Nat.lt_of_lt_of_le k.isLt hL_le⟩)))).eval
                (oneHotVec ((transform C).hiddenBits x)) =
              (indicatorPoly (fun b => outPredL C b ∧ outPredR C b)).eval
                (oneHotVec ((transform C).hiddenBits x))
            rw [eval_gateMul, hevalL, hevalR, eval_indicatorPoly_oneHot]
            by_cases hL : outPredL C ((transform C).hiddenBits x) <;>
              by_cases hR : outPredR C ((transform C).hiddenBits x) <;>
              simp only [hL, hR, and_self, and_false, false_and, ↓reduceIte,
                mul_one, mul_zero]
        -- Union bound: |GoodL ∩ GoodR| ≥ |GoodL| + |GoodR| - Rr
        have hinter : GoodL.card + GoodR.card ≤ Rr + (GoodL ∩ GoodR).card := by
          have hunion_le : (GoodL ∪ GoodR).card ≤ Rr := by
            calc (GoodL ∪ GoodR).card ≤ (Finset.univ : Finset (Fin Rr)).card :=
                  Finset.card_le_univ _
              _ = Rr := by simp
          have hadd := Finset.card_union_add_card_inter GoodL GoodR
          omega
        have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
        have hcard_le : ((GoodL ∩ GoodR).card : ℝ) ≤ (GoodAll.card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hinterR : (GoodL.card : ℝ) + (GoodR.card : ℝ) ≤
            (Rr : ℝ) + ((GoodL ∩ GoodR).card : ℝ) := by
          exact_mod_cast hinter
        have hGL : (1 - errProb m) * (Rr : ℝ) ≤ (GoodL.card : ℝ) :=
          (le_div_iff₀ hRrR).mp hGoodL
        have hGR : (1 - errProb m) * (Rr : ℝ) ≤ (GoodR.card : ℝ) :=
          (le_div_iff₀ hRrR).mp hGoodR
        rw [le_div_iff₀ hRrR]
        linarith

#print axioms smolensky_maj_card_le
#print axioms binom_tail_ge_const
#print axioms not_missingLemma_AlmanWilliams1hotSUMPointwise
#print axioms razborovSmolensky_OR
#print axioms almanWilliamsPointwiseOutBounded_of_1hotSUMTilde

end Mint27

end FrontierB3bMint
