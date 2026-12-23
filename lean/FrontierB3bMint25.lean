/-
  Tier B (THR-THR) CAPP mint, room frontierb3b_mint_25 (Stage 65).

  PIVOT (per 2026-12-23 update): mint_23 landed (495293e5 / 502e6f24) refuting
  mint_22's engine `MissingLemma_AlmanWilliamsLowDegList` and naming a corrected
  engine `MissingLemma_AlmanWilliams1hotSUM` on `oneHotSumBits` (the bits of the
  integer sum).

  FINDING (kernel-checked below): `MissingLemma_AlmanWilliams1hotSUM`, AS STATED,
  is ALSO FALSE for the same reason.  It still demands a match on the WHOLE
  subcube ("∀ x ∈ Column, … = oneHotSumBits m x"), not pointwise.  But the sum's
  k-th bit  b_k(N) = (N / 2^k) mod 2  has EXACT F₂ degree 2^k (numeric check
  `mint25_anf_check.py`): for `m = 2^t` the top bit `b_t(N) = [N ≥ 2^t]` equals
  `[N = 2^t]`, the AND of all `m` bits, of degree `m`.  So on the full cube
  (`I = univ`, a subcube) a degree-`D` gate with `D ≤ m^{1/2} < m` cannot match
  the top bit (`poly_sum_zero_plain` + `andTarget_sum`), the r-filter is empty,
  the fraction is `0`, and `1 - errProb m ≤ 0` forces `errProb m ≥ 1` eventually
  — contradicting `errProb → 0`.  Hence
  `not_missingLemma_AlmanWilliams1hotSUM`.

  The real gap is the same modelling error, one level deeper: the paper's
  Alman-Williams 2015 / CTW Lemma 5.1 approximation is POINTWISE ("for each
  `x ∈ X`, `Pr_r[match at x] ≥ 1-δ`"), NOT whole-subcube.  Two corrected,
  paper-faithful POINTWISE fields are NAMED here (cited external theorem; the
  reduce-loop is CAPPED):
    * `MissingLemma_AlmanWilliams1hotSUMPointwise` — the pointwise form of
      mint_23's `1hotSUM` engine;
    * `MissingLemma_AlmanWilliamsPointwise` — the pointwise form of the engine
      for the transform's targets (the form that connects to the repo's paper
      statement).
  And the correct reduction `thm52SpecOnly_of_pointwise` (DISCHARGED): the
  pointwise transform-target engine implies the paper-strength
  `MissingLemma_Thm52LowDegreeFamilySpecOnly ε` by Fubini/counting — replacing
  mint_22's whole-column reduction `thm52SpecOnly_of_almanWilliams`, whose
  premise is refuted.  This re-caps the reduce-loop at the correct field.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint25

/-! ## Part 1: mint_23's corrected engine `MissingLemma_AlmanWilliams1hotSUM`
is ALSO refuted (whole-subcube, not pointwise) -/

theorem oneHotVec_update_congr {m : Nat} {x : Fin m → Bool} (j0 : Fin m)
    (p : Fin m × Fin 2) (hp : p.1 ≠ j0) :
    oneHotVec (Function.update x j0 (!x j0)) p = oneHotVec x p := by
  unfold oneHotVec
  rw [Function.update_apply, if_neg hp]

/-- DISCHARGED: a monomial of fewer than `m` one-hot variables sums to `0` over
the full cube (`Fin m → Bool`): some coordinate `j0` is absent from `s`, and the
involution `x ↦ update x j0 (!x j0)` fixes the summand while moving every point. -/
theorem mono_sum_zero_plain {m : Nat} (s : Finset (Fin m × Fin 2)) (hs : s.card < m) :
    (∑ x : Fin m → Bool, ∏ p ∈ s, oneHotVec x p) = 0 := by
  have hcard : (s.image Prod.fst).card ≤ s.card := Finset.card_image_le
  have hne : s.image Prod.fst ≠ (Finset.univ : Finset (Fin m)) := by
    intro h
    have : (s.image Prod.fst).card = m := by
      rw [h, Finset.card_univ, Fintype.card_fin]
    omega
  have hstrict : s.image Prod.fst ⊂ (Finset.univ : Finset (Fin m)) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩
  obtain ⟨j0, _, hj0mem⟩ := Finset.exists_of_ssubset hstrict
  have hj0 : ∀ p ∈ s, p.1 ≠ j0 := by
    intro p hp h
    exact hj0mem (h ▸ Finset.mem_image_of_mem Prod.fst hp)
  refine Finset.sum_ninvolution (s := (Finset.univ : Finset (Fin m → Bool)))
    (f := fun x => ∏ p ∈ s, oneHotVec x p)
    (g := fun x => Function.update x j0 (!x j0)) ?_ ?_ ?_ ?_
  · intro a
    rw [Finset.prod_congr rfl (fun p hp => oneHotVec_update_congr j0 p (hj0 p hp))]
    exact CharTwo.add_self_eq_zero _
  · intro a _ hga
    exact flip_ne j0 a hga
  · intro a
    exact Finset.mem_univ _
  · intro a
    exact flip_involutive j0 a

/-- DISCHARGED: any monomial-list gate of degree `< m` sums to `0` over the full
cube of `Fin m`-one-hot inputs. -/
theorem poly_sum_zero_plain {m : Nat} (G : PolyF2Gate (Fin m × Fin 2))
    {D : Nat} (hdeg : G.DegreeBound D) (hD : D < m) :
    (∑ x : Fin m → Bool, G.eval (oneHotVec x)) = 0 := by
  unfold PolyF2Gate.eval
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun s hs => mono_sum_zero_plain s ((hdeg s hs).trans_lt hD))

theorem sum_ite_eq_card_nat {m : Nat} (x : Fin m → Bool) :
    (∑ j : Fin m, (if x j then (1 : Nat) else 0)) =
      (Finset.univ.filter (fun j => x j = true)).card := by
  rw [Finset.card_filter]

theorem sum_eq_card_iff_all {m : Nat} (x : Fin m → Bool) :
    (∑ j : Fin m, (if x j then (1 : Nat) else 0)) = m ↔ ∀ j, x j = true := by
  rw [sum_ite_eq_card_nat]
  constructor
  · intro h
    have huniv : Finset.univ.filter (fun j => x j = true) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [h, Finset.card_univ, Fintype.card_fin])
    intro j
    exact (Finset.mem_filter.mp (Finset.eq_univ_iff_forall.mp huniv j)).2
  · intro h
    rw [Finset.filter_true_of_mem (fun j _ => h j), Finset.card_univ, Fintype.card_fin]

/-- DISCHARGED: the top bit of `1hotSUM` of `m = 2^t` bits is the AND of all `m`
bits — `oneHotSumBits (2^t) x ⟨t,_⟩ = [∀ j, x j]`. -/
theorem oneHotSumBits_top {t : Nat} (x : Fin (2 ^ t) → Bool) (ht : t < 2 ^ t + 1) :
    oneHotSumBits (2 ^ t) x ⟨t, ht⟩ =
      (if (∀ j, x j = true) then (1 : ZMod 2) else 0) := by
  unfold oneHotSumBits
  have hNle : (∑ i : Fin (2 ^ t), (if x i then (1 : Nat) else 0)) ≤ 2 ^ t := by
    rw [sum_ite_eq_card_nat]
    simpa [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_filter_le (s := (Finset.univ : Finset (Fin (2 ^ t))))
        (p := fun j => x j = true))
  have hbit : ((∑ i : Fin (2 ^ t), (if x i then (1 : Nat) else 0)) / 2 ^ t) % 2 =
      (if (∀ j, x j = true) then (1 : Nat) else 0) := by
    by_cases h : ∀ j, x j = true
    · rw [if_pos h, (sum_eq_card_iff_all x).mpr h]
      simp
    · rw [if_neg h]
      have hlt : (∑ i : Fin (2 ^ t), (if x i then (1 : Nat) else 0)) < 2 ^ t :=
        lt_of_le_of_ne hNle (fun heq => h ((sum_eq_card_iff_all x).mp heq))
      rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  rw [hbit]
  by_cases h : ∀ j, x j = true <;> simp [h]

/-- DISCHARGED (REFUTATION): mint_23's corrected engine
`MissingLemma_AlmanWilliams1hotSUM` is FALSE — its whole-subcube match cannot
hold at degree `≤ m^{1/2}` (at `m = 2^t` the top bit is the AND, degree `m`). -/
theorem not_missingLemma_AlmanWilliams1hotSUM :
    ¬ MissingLemma_AlmanWilliams1hotSUM := by
  rintro ⟨errProb, herr, hev⟩
  rw [eventually_atTop] at hev
  obtain ⟨M0, hM0⟩ := hev
  have hpow : Tendsto (fun t : Nat => 2 ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : Nat) < 2)
  have hlt1 : ∀ᶠ t in atTop, errProb (2 ^ t) < 1 :=
    hpow.eventually (herr.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hge2 : ∀ᶠ t in atTop, 2 ≤ 2 ^ t := hpow.eventually_ge_atTop 2
  have hgeM : ∀ᶠ t in atTop, M0 ≤ 2 ^ t := hpow.eventually_ge_atTop M0
  obtain ⟨t, ht1, ht2, ht3⟩ := (hlt1.and (hgeM.and hge2)).exists
  obtain ⟨D, Rr, hRr, P, hdeg, hD, hcol⟩ := hM0 (2 ^ t) ht2
  have hm1 : (1 : ℝ) < ((2 ^ t : Nat) : ℝ) := by
    exact_mod_cast (by omega : 1 < 2 ^ t)
  have hsqrt_lt : (((2 ^ t : Nat) : ℝ)) ^ ((1 : ℝ) / 2) < ((2 ^ t : Nat) : ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt hm1 (by norm_num)).trans_eq (Real.rpow_one _)
  have hDlt : D < 2 ^ t := by
    have : (D : ℝ) < ((2 ^ t : Nat) : ℝ) := lt_of_le_of_lt hD hsqrt_lt
    exact_mod_cast this
  have ht : t < 2 ^ t + 1 := by
    have := Nat.lt_two_pow_self (n := t)
    omega
  let w0 : Spec (Finset.univ : Finset (Fin (2 ^ t))) := fun _ => false
  have hb := hcol (Finset.univ : Finset (Fin (2 ^ t))) w0
  have hfilter : ((Finset.univ : Finset (Fin Rr)).filter
      (fun r => ∀ x ∈ Column (2 ^ t) Finset.univ (extendSpec w0),
        (fun k => (P r k).eval (oneHotVec x)) = oneHotSumBits (2 ^ t) x)) = ∅ := by
    apply Finset.filter_false_of_mem
    intro r _ hr
    have hsum0 := poly_sum_zero_plain (P r ⟨t, ht⟩) (hdeg r ⟨t, ht⟩) hDlt
    have hall : ∀ x : Fin (2 ^ t) → Bool,
        (P r ⟨t, ht⟩).eval (oneHotVec x) =
          (if (∀ j, x j = true) then (1 : ZMod 2) else 0) := by
      intro x
      have h1 := congrFun (hr x (by simp [Column])) ⟨t, ht⟩
      rw [oneHotSumBits_top x ht] at h1
      exact h1
    have hsum_eq : (∑ x : Fin (2 ^ t) → Bool, (P r ⟨t, ht⟩).eval (oneHotVec x))
        = ∑ x : Fin (2 ^ t) → Bool, (if (∀ j, x j = true) then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl (fun x _ => hall x)
    rw [hsum_eq, andTarget_sum] at hsum0
    exact zero_ne_one hsum0.symm
  rw [hfilter, Finset.card_empty, Nat.cast_zero, zero_div] at hb
  linarith

/-! ## Part 2: the corrected POINTWISE fields (NAMED, cited) -/

/-- NAMED (the paper's ACTUAL engine; NOT proved, no instance claimed). The
Alman-Williams 2015 pointwise list approximation of `1hotSUM` of `m` bits by
degree-`Õ(√m)` `F₂` polynomials: a list `{P_r}` such that, for each assignment
`x` in a subcube (NOT simultaneously), a `≥ 1-errProb` fraction of the list
indices `r` match `oneHotSumBits m` at `x`. This is the pointwise correction of
mint_23's `MissingLemma_AlmanWilliams1hotSUM` (refuted above). -/
def MissingLemma_AlmanWilliams1hotSUMPointwise : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (m : Nat) in atTop,
      ∃ (D Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Fin (m + 1) → PolyF2Gate (Fin m × Fin 2)),
        (∀ r k, (P r k).DegreeBound D) ∧
        (D : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 2) ∧
        ∀ (I : Finset (Fin m)) (w : Spec I),
          ∀ x ∈ Column m I (extendSpec w),
            (1 : ℝ) - errProb m ≤
              (((Finset.univ : Finset (Fin Rr)).filter
                (fun r => (fun k => (P r k).eval (oneHotVec x)) =
                  oneHotSumBits m x)).card : ℝ) / (Rr : ℝ)

/-- NAMED (the paper's engine for the transform's targets, POINTWISE form; NOT
proved, no instance claimed). Same shape as mint_22's refuted
`MissingLemma_AlmanWilliamsLowDegList` but the match is required only
POINTWISE (for each `x` in the good column, `≥ 1-errProb` of `r` match at `x`),
which is what CTW STOC2026 Lemma 5.1 / Alman-Williams 2015 actually states. -/
def MissingLemma_AlmanWilliamsPointwise (ε : ℝ) : Prop :=
  ∃ errProb : Nat → ℝ, Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop, ∀ {h : Nat} (C : XorThrThr2 n h),
      sizeOf C ≤ sizeBoundSeq ε n →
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

/-! ## Part 3: the corrected reduction (DISCHARGED) -/

/-- DISCHARGED (REDUCTION): the pointwise transform-target engine implies the
paper-strength spec-only statement — summing the per-`x` good-`r` counts over the
column gives the joint `(r,x)` fraction `≥ 1-errProb` (Fubini).  Replaces
mint_22's `thm52SpecOnly_of_almanWilliams` (whose whole-column premise is
refuted). -/
theorem thm52SpecOnly_of_pointwise {ε : ℝ}
    (h : MissingLemma_AlmanWilliamsPointwise ε) :
    MissingLemma_Thm52LowDegreeFamilySpecOnly ε := by
  classical
  obtain ⟨errProb, herr, hev⟩ := h
  refine ⟨errProb, herr, ?_⟩
  filter_upwards [hev] with n hn
  intro h C hC
  obtain ⟨D, Rr, Aa, hRr, P, achoice, hdeg, hD, hcol⟩ := hn C hC
  refine ⟨D, Rr, Aa, P, achoice, hdeg, hD, ?_⟩
  intro I w hg
  set S : (Fin n → Bool) → Finset (Fin Rr) := fun x =>
    (Finset.univ : Finset (Fin Rr)).filter (fun r => ∀ i : Fin 3,
      (P r (achoice I w r) i).eval (oneHotVec ((transform C).hiddenBits x)) =
      ((transform C).poly i).eval (oneHotVec ((transform C).hiddenBits x)))
    with hSdef
  have hRrR : (0 : ℝ) < (Rr : ℝ) := by exact_mod_cast hRr
  have hcolR : (0 : ℝ) < ((Column n I (extendSpec w)).card : ℝ) :=
    Nat.cast_pos.mpr (column_nonempty I (extendSpec w)).card_pos
  have hSx : ∀ x ∈ Column n I (extendSpec w),
      (1 - errProb n) * (Rr : ℝ) ≤ ((S x).card : ℝ) := by
    intro x hx
    have hx' := hcol I w hg x hx
    rw [le_div_iff₀ hRrR] at hx'
    simpa only [hSdef] using hx'
  have hcardJ : ((((Finset.univ : Finset (Fin Rr)) ×ˢ Column n I (extendSpec w)).filter
        (fun p => ∀ i : Fin 3,
          (P p.1 (achoice I w p.1) i).eval
              (oneHotVec ((transform C).hiddenBits p.2)) =
            ((transform C).poly i).eval
              (oneHotVec ((transform C).hiddenBits p.2)))).card)
      = ∑ x ∈ Column n I (extendSpec w), (S x).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [hSdef, ← Finset.card_filter]
  rw [hcardJ, le_div_iff₀ (mul_pos hRrR hcolR)]
  calc (1 - errProb n) * ((Rr : ℝ) * ((Column n I (extendSpec w)).card : ℝ))
      = (1 - errProb n) * (Rr : ℝ) * ((Column n I (extendSpec w)).card : ℝ) := by
        ring
    _ = ∑ _x ∈ Column n I (extendSpec w), (1 - errProb n) * (Rr : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ x ∈ Column n I (extendSpec w), ((S x).card : ℝ) :=
        Finset.sum_le_sum hSx
    _ = ((∑ x ∈ Column n I (extendSpec w), (S x).card : ℕ) : ℝ) := by
        push_cast; rfl

#print axioms not_missingLemma_AlmanWilliams1hotSUM
#print axioms poly_sum_zero_plain
#print axioms oneHotSumBits_top
#print axioms thm52SpecOnly_of_pointwise

end Mint25

end FrontierB3bMint
