/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_48
  (`AW15_BinomDetOne` formalization — AW15 Lemma 3.2 det-1 unimodularity,
  the named sub-field isolated by Mint47):

  WHAT THIS FILE DOES / DOES NOT DO.
  Mint47 reduced AW15 Lemma 3.1 (window interpolation) to the single field
  `Mint47.AW15_BinomDetOne`: for every `r k`, the binomial matrix
  `C(k+i, t)` (`Fin r → Fin r → ZMod 2`) has an explicit right inverse
  over `ZMod 2` (over `F₂`, invertible ⟺ `det = 1`, so this is the
  `det = 1` unimodularity of AW15 Lemma 3.2 in the form Mint47 consumes).
  This file discharges that field completely, by induction on the shift
  `k` through the Pascal step

    `C(k+1+i, t) = C(k+i, t) + C(k+i, t-1)`,  i.e.  `M(k+1) = M(k) · U`,

  where `U` is the unit upper-bidiagonal Pascal matrix (1s on the diagonal
  and the superdiagonal), with explicit inverse the all-ones upper
  triangular matrix `U⁻¹` (verification is a two-term sum; characteristic
  2 makes the two 1s cancel off the diagonal).  The base `M(0) = B`,
  `B i t = C(i, t)`, is its own inverse over `ZMod 2`:
  `∑_t C(i,t)·C(t,j) = C(i,j)·2^(i-j)` in `ℕ` (via `Nat.choose_mul` and
  `Nat.sum_range_choose`), which is `1` if `i = j` and `0` otherwise in
  `ZMod 2` (the factor `2^(i-j)` vanishes mod 2 for `i > j`).  Right
  inverses compose (`matMul_assoc`), so by induction every `M(k)` has a
  right inverse, i.e. `Mint47.AW15_BinomDetOne` holds.  Reuse by
  application: `Mint47.mint46_interpEngine_of_detOne` and
  `Mint47.exists_window_poly` are applied to the proved field, closing
  Mint46's `AW15_InterpEngine` and the `E_{L,c,s}` window form
  unconditionally.

  Over `ℤ` the same factorization gives `det M(k) = ±1` (the signed
  binomial inverse of `B` and alternating inverse of `U`); that integer
  statement is not separately formalized here — the `F₂` inverse above
  is exactly the field Mint47 named.  No P=NP / P!=NP claim.

  Verdict: CLOSED.  Kernel: EXIT=0, 0 `sorryAx`, trio axioms.
-/
import FrontierB3bMint47
import Mathlib.Data.Nat.Choose.Sum

namespace FrontierB3bMint

namespace Mint48

/-- Matrix multiplication for `Fin r` matrices over `ZMod 2`. -/
def matMul {r : Nat} (A B : Fin r → Fin r → ZMod 2) : Fin r → Fin r → ZMod 2 :=
  fun i j => ∑ t : Fin r, A i t * B t j

/-- `A` has a right inverse over `ZMod 2` — exactly the shape of
`Mint47.AW15_BinomDetOne` for the binomial matrix. -/
def HasRightInv {r : Nat} (A : Fin r → Fin r → ZMod 2) : Prop :=
  ∃ inv : Fin r → Fin r → ZMod 2,
    ∀ i j, ∑ t : Fin r, A i t * inv t j = (if i = j then (1 : ZMod 2) else 0)

/-- Associativity of `matMul` (double-sum swap). -/
theorem matMul_assoc {r : Nat} (A B C : Fin r → Fin r → ZMod 2) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  show (∑ t : Fin r, (∑ s : Fin r, A i s * B s t) * C t j) =
    ∑ s : Fin r, A i s * (∑ t : Fin r, B s t * C t j)
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Left multiplication by the identity matrix (as a function) is the
identity. -/
theorem matMul_id_left {r : Nat} (X : Fin r → Fin r → ZMod 2) :
    matMul (fun i j => if i = j then (1 : ZMod 2) else 0) X = X := by
  funext i j
  show (∑ t : Fin r, (if i = t then (1 : ZMod 2) else 0) * X t j) = X i j
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    have : i ≠ b := fun h => hb h.symm
    simp [this]
  · simp

/-- Right inverses compose: `A·B` is right-invertible if `A` and `B` are. -/
theorem hasRightInv_mul {r : Nat} {A B : Fin r → Fin r → ZMod 2}
    (hA : HasRightInv A) (hB : HasRightInv B) : HasRightInv (matMul A B) := by
  obtain ⟨invA, hA⟩ := hA
  obtain ⟨invB, hB⟩ := hB
  refine ⟨matMul invB invA, fun i j => ?_⟩
  have hcomp : (∑ t : Fin r, (matMul A B) i t * (matMul invB invA) t j) =
      matMul A (matMul B (matMul invB invA)) i j := by
    rw [← matMul_assoc A B (matMul invB invA)]
    rfl
  rw [hcomp]
  have hmid : matMul B (matMul invB invA) = invA := by
    rw [← matMul_assoc B invB invA]
    have hdel : matMul B invB = fun i j => if i = j then (1 : ZMod 2) else 0 := by
      funext a b
      exact hB a b
    rw [hdel, matMul_id_left]
  rw [hmid]
  exact hA i j

/-! ## The Pascal matrix `U` and its inverse -/

/-- The unit upper-bidiagonal Pascal matrix: `U t s = 1` iff `s = t` or
`s = t+1` (as naturals), else `0`.  Over `ZMod 2` the two 1s are kept
separate as a sum; they never both fire. -/
def pascalU {r : Nat} : Fin r → Fin r → ZMod 2 :=
  fun t s => (if s = t then (1 : ZMod 2) else 0) +
    (if s.val = t.val + 1 then (1 : ZMod 2) else 0)

/-- The all-ones upper triangular matrix, the inverse of `pascalU` over
`ZMod 2`. -/
def pascalUInv {r : Nat} : Fin r → Fin r → ZMod 2 :=
  fun t s => if t.val ≤ s.val then (1 : ZMod 2) else 0

/-- `pascalU` has right inverse `pascalUInv`: the `(i, j)` entry of the
product is `U⁻¹ i j + U⁻¹ (i+1) j`, i.e. `[i ≤ j] + [i+1 ≤ j]` in
`ZMod 2`, which is `1` iff `i = j`. -/
theorem hasRightInv_pascalU {r : Nat} : HasRightInv (pascalU (r := r)) := by
  refine ⟨pascalUInv, fun i j => ?_⟩
  have hsplit : (∑ t : Fin r, pascalU i t * pascalUInv t j) =
      (∑ t : Fin r, (if t = i then (1 : ZMod 2) else 0) * pascalUInv t j) +
      (∑ t : Fin r, (if t.val = i.val + 1 then (1 : ZMod 2) else 0) *
        pascalUInv t j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold pascalU
    ring
  rw [hsplit]
  have hfirst : (∑ t : Fin r, (if t = i then (1 : ZMod 2) else 0) *
      pascalUInv t j) = pascalUInv i j := by
    rw [Finset.sum_eq_single i]
    · simp [pascalUInv]
    · intro b _ hb
      simp [hb]
    · simp
  rw [hfirst]
  have hsecond : (∑ t : Fin r, (if t.val = i.val + 1 then (1 : ZMod 2) else 0) *
        pascalUInv t j) =
      (if h : i.val + 1 < r then pascalUInv ⟨i.val + 1, h⟩ j else 0) := by
    by_cases h : i.val + 1 < r
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨i.val + 1, h⟩]
      · simp
      · intro b _ hb
        have : b.val ≠ i.val + 1 := fun hbv => hb (Fin.ext hbv)
        simp [this]
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro b _
      have : b.val ≠ i.val + 1 := by omega
      simp [this]
  rw [hsecond]
  by_cases hle : i.val ≤ j.val
  · by_cases hle2 : i.val + 1 ≤ j.val
    · have hlt : i.val + 1 < r := lt_of_le_of_lt hle2 j.isLt
      rw [dif_pos hlt]
      have h1 : pascalUInv i j = 1 := by simp [pascalUInv, hle]
      have h2 : pascalUInv ⟨i.val + 1, hlt⟩ j = 1 := by simp [pascalUInv, hle2]
      have hne : i ≠ j := by
        intro heq
        have : i.val = j.val := by rw [heq]
        omega
      rw [h1, h2, if_neg hne]
      decide
    · have h2 : pascalUInv i j = 1 := by simp [pascalUInv, hle]
      have heq : i = j := by
        apply Fin.ext
        omega
      rw [if_pos heq, h2]
      have h0 : (if h : i.val + 1 < r then pascalUInv ⟨i.val + 1, h⟩ j else 0) = 0 := by
        by_cases hh : i.val + 1 < r
        · rw [dif_pos hh]
          simp [pascalUInv, hle2]
        · rw [dif_neg hh]
      rw [h0, add_zero]
  · have hne : i ≠ j := by
      intro heq
      have : i.val = j.val := by rw [heq]
      exact hle this.le
    rw [if_neg hne]
    have h0 : pascalUInv i j = 0 := by simp [pascalUInv, hle]
    rw [h0, zero_add]
    by_cases hh : i.val + 1 < r
    · rw [dif_pos hh]
      simp [pascalUInv]
      omega
    · rw [dif_neg hh]

/-! ## The Pascal step: `M(k+1) = M(k) · U` -/

/-- The Pascal recurrence in matrix form. -/
theorem binomMat_succ {r : Nat} (k : Nat) :
    matMul (Mint47.binomMat r k) pascalU = Mint47.binomMat r (k + 1) := by
  funext i s
  show (∑ t : Fin r, Mint47.binomMat r k i t * pascalU t s) =
    Mint47.binomMat r (k + 1) i s
  have hsplit : (∑ t : Fin r, Mint47.binomMat r k i t * pascalU t s) =
      (∑ t : Fin r, Mint47.binomMat r k i t * (if s = t then (1 : ZMod 2) else 0)) +
      (∑ t : Fin r, Mint47.binomMat r k i t *
        (if s.val = t.val + 1 then (1 : ZMod 2) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    unfold pascalU
    ring
  rw [hsplit]
  have hfirst : (∑ t : Fin r, Mint47.binomMat r k i t *
      (if s = t then (1 : ZMod 2) else 0)) = Mint47.binomMat r k i s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hb
      rw [if_neg (Ne.symm hb), mul_zero]
    · simp
  rw [hfirst]
  have hsecond : (∑ t : Fin r, Mint47.binomMat r k i t *
        (if s.val = t.val + 1 then (1 : ZMod 2) else 0)) =
      (if h : 0 < s.val then
        (((k + i.val).choose (s.val - 1) : Nat) : ZMod 2)
       else 0) := by
    by_cases h : 0 < s.val
    · rw [dif_pos h]
      rw [Finset.sum_eq_single ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩]
      · have hval : s.val - 1 + 1 = s.val := by omega
        show Mint47.binomMat r k i ⟨s.val - 1, _⟩ *
          (if s.val = (⟨s.val - 1, _⟩ : Fin r).val + 1 then (1 : ZMod 2) else 0) = _
        simp [Mint47.binomMat, hval]
      · intro b _ hb
        have : b.val ≠ s.val - 1 := fun hbv => hb (Fin.ext hbv)
        have : s.val ≠ b.val + 1 := by omega
        simp [this]
      · simp
    · rw [dif_neg h]
      apply Finset.sum_eq_zero
      intro b _
      have : s.val ≠ b.val + 1 := by omega
      simp [this]
  rw [hsecond]
  unfold Mint47.binomMat
  by_cases h : 0 < s.val
  · rw [dif_pos h]
    obtain ⟨u, hu⟩ : ∃ u, s.val = u + 1 := ⟨s.val - 1, by omega⟩
    have hpascal : (k + i.val + 1).choose (u + 1) =
        (k + i.val).choose u + (k + i.val).choose (u + 1) :=
      Nat.choose_succ_succ' (k + i.val) u
    have hgoal : (k + 1) + i.val = k + i.val + 1 := by omega
    rw [hu]
    simp only [Nat.add_sub_cancel]
    rw [hgoal, hpascal]
    push_cast
    ring
  · rw [dif_neg h]
    have hs0 : s.val = 0 := by omega
    rw [hs0]
    simp

/-! ## The base matrix `B i t = C(i, t)` is its own inverse over `ZMod 2` -/

/-- Conversion: a sum over `Fin r` of a function of `val` is a range sum. -/
theorem sum_fin_val_eq_range {r : Nat} (g : Nat → ZMod 2) :
    (∑ t : Fin r, g t.val) = ∑ t ∈ Finset.range r, g t := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_castSucc, Finset.sum_range_succ, ← ih]
      congr 1

/-- The `ℕ` identity behind `B · B = I`: `∑_t C(i,t)·C(t,j)` over
`range r`, for `i, j < r`. -/
theorem choose_mul_sum_nat {r i j : Nat} (hi : i < r) (hj : j < r) :
    (∑ t ∈ Finset.range r, i.choose t * t.choose j) =
      if j ≤ i then i.choose j * 2 ^ (i - j) else 0 := by
  by_cases hji : j ≤ i
  · rw [if_pos hji]
    have hrange : (∑ t ∈ Finset.range r, i.choose t * t.choose j) =
        ∑ t ∈ Finset.Ico j (i + 1), i.choose t * t.choose j := by
      have step1 : (∑ t ∈ Finset.range (i + 1), i.choose t * t.choose j) =
          ∑ t ∈ Finset.range r, i.choose t * t.choose j := by
        apply Finset.sum_subset
        · intro t ht
          rw [Finset.mem_range] at ht ⊢
          omega
        · intro t _ ht
          rw [Finset.mem_range] at ht
          push_neg at ht
          rw [Nat.choose_eq_zero_of_lt (by omega : i < t), zero_mul]
      rw [← step1, Finset.range_eq_Ico]
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le j) (by omega : j ≤ i + 1)]
      have h0 : (∑ t ∈ Finset.Ico 0 j, i.choose t * t.choose j) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [Finset.mem_Ico] at ht
        rw [Nat.choose_eq_zero_of_lt ht.2, mul_zero]
      rw [h0, zero_add]
    rw [hrange, Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ u : Nat, i.choose (j + u) * (j + u).choose j =
        i.choose j * (i - j).choose u := by
      intro u
      rw [Nat.choose_mul (by omega : j ≤ j + u), Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl (fun u _ => hterm u), ← Finset.mul_sum]
    have hlen : i + 1 - j = (i - j) + 1 := by omega
    rw [hlen, Nat.sum_range_choose]
  · rw [if_neg hji]
    apply Finset.sum_eq_zero
    intro t _
    by_cases htj : t < j
    · rw [Nat.choose_eq_zero_of_lt htj, mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : i < t), zero_mul]

/-- `B` (the `k = 0` binomial matrix) is its own inverse over `ZMod 2`. -/
theorem hasRightInv_binomBase {r : Nat} :
    HasRightInv (fun i t : Fin r => ((i.val.choose t.val : Nat) : ZMod 2)) := by
  refine ⟨fun i t => ((i.val.choose t.val : Nat) : ZMod 2), fun i j => ?_⟩
  have hcast : ∀ t : Fin r,
      ((i.val.choose t.val : Nat) : ZMod 2) * ((t.val.choose j.val : Nat) : ZMod 2) =
        (((i.val.choose t.val * t.val.choose j.val : Nat)) : ZMod 2) := by
    intro t
    rw [Nat.cast_mul]
  rw [Finset.sum_congr rfl (fun t _ => hcast t)]
  have hsum : (∑ t : Fin r, (((i.val.choose t.val * t.val.choose j.val : Nat)) : ZMod 2)) =
      (((∑ t ∈ Finset.range r, i.val.choose t * t.choose j.val : Nat)) : ZMod 2) := by
    rw [sum_fin_val_eq_range (fun t => ((i.val.choose t * t.choose j.val : Nat) : ZMod 2)),
      Nat.cast_sum]
  rw [hsum, choose_mul_sum_nat i.isLt j.isLt]
  by_cases hji : j.val ≤ i.val
  · rw [if_pos hji]
    by_cases hij : i = j
    · rw [if_pos hij]
      have hval : i.val = j.val := by rw [hij]
      rw [hval, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    · rw [if_neg hij]
      have hd : 0 < i.val - j.val := by
        have : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        omega
      have h2 : (((2 : Nat) ^ (i.val - j.val) : Nat) : ZMod 2) = 0 := by
        rw [Nat.cast_pow, ZMod.natCast_self, zero_pow (by omega : i.val - j.val ≠ 0)]
      rw [Nat.cast_mul, h2, mul_zero]
  · rw [if_neg hji, Nat.cast_zero]
    have hne : i ≠ j := by
      intro heq
      have : i.val = j.val := by rw [heq]
      exact hji this.ge
    rw [if_neg hne]

/-! ## Main theorem: `AW15_BinomDetOne` discharged -/

/-- `AW15_BinomDetOne` (AW15 Lemma 3.2, `det = 1` unimodularity of
`C(k+i, t)` over `F₂`), discharged by induction on `k` from the Pascal
step `M(k+1) = M(k)·U` and the self-inverse base `M(0) = B`. -/
theorem AW15_BinomDetOne_proved : Mint47.AW15_BinomDetOne := by
  intro r k
  have h : ∀ k : Nat, HasRightInv (Mint47.binomMat r k) := by
    intro k
    induction k with
    | zero =>
        have hB : Mint47.binomMat r 0 =
            (fun i t : Fin r => ((i.val.choose t.val : Nat) : ZMod 2)) := by
          funext i t
          simp [Mint47.binomMat]
        rw [hB]
        exact hasRightInv_binomBase
    | succ k ih =>
        have hstep : Mint47.binomMat r (k + 1) =
            matMul (Mint47.binomMat r k) pascalU := (binomMat_succ k).symm
        rw [hstep]
        exact hasRightInv_mul ih hasRightInv_pascalU
  obtain ⟨inv, hinv⟩ := h k
  exact ⟨inv, hinv⟩

/-- Reuse by application: Mint46's `AW15_InterpEngine` (AW15 Lemma 3.1)
is now discharged unconditionally, via Mint47's reduction applied to
the proved det-1 field. -/
theorem interpEngine : Mint46.AW15_InterpEngine :=
  Mint47.mint46_interpEngine_of_detOne AW15_BinomDetOne_proved

/-- Reuse by application: the `E_{L,c,s}` window indicator (degree
`≤ 2w`) is likewise unconditional now. -/
theorem windowPoly {n : Nat} (L : Finset (Fin n)) {c0 w s : Nat} (hw : w ≤ c0)
    (_hs1 : c0 - w ≤ s) (_hs2 : s ≤ c0 + w) :
    Mint47.WindowPoly L c0 w s :=
  Mint47.exists_window_poly AW15_BinomDetOne_proved L hw _hs1 _hs2

/-- Verdict record for Mint48. -/
theorem mint48_verdict : True := by trivial

#print axioms AW15_BinomDetOne_proved
#print axioms interpEngine
#print axioms windowPoly
#print axioms hasRightInv_binomBase
#print axioms hasRightInv_pascalU
#print axioms mint48_verdict

end Mint48

end FrontierB3bMint
