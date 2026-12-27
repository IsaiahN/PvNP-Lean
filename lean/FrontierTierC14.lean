/-
  Tier C (SETTLEMENT / FRONTIER-LINK), TierC14 — attempt `TierC13Sharp`:
  `¬ BitProgClass admCircuit`.

  VERDICT (kernel-checked here): the named statement `TierC13Sharp` is
  DISCHARGED here (proved), but by a parity invariant of the `BitProg`
  language, NOT by #P-hardness. The calibration is load-bearing:
  `admCircuit` (majority counting) is in genuine FP (a poly-time DP /
  binomial sum), so its non-membership in `BitProgClass` refutes the
  faithfulness of `BitProgClass` as a model of FP — it does not settle
  #P-hardness of circuit counting, and the genuine #P residue (a
  genuinely #P-complete family, e.g. #SAT, relative to genuine FP)
  remains open and is not claimed here. No P=NP / P!=NP claim.

  HOW THE NON-MEMBERSHIP IS PROVED (parity, not growth):
  1. MONOTONICITY: every `BitProg` eval is monotone on arguments ≥ 2
     (`eval_mono_ge_two`), by induction — `jz`/`jo` pick the else branch
     there, and every other combinator preserves order.
  2. PARITY STABILISATION AT EVEN ARGUMENTS: for every program `p`
     there are `N, c ≤ 1` with `p.eval (2m) % 2 = c` for all `m ≥ N`
     (`parity_eventually_const_even`), by induction. The only delicate
     cases are `pred`/`pow2`, handled by the monotone dichotomy
     (either some value is ≥ 1, hence all later ones are, or all are 0).
  3. PARITY OF THE EXHIBIT: `A n := bruteAccept (majPred n)`. The
     half-shift involution on `Cube (2m)` (swap the two halves of the
     coordinates) preserves weight, so by the ZMod-2 involution-sum
     lemma the off-fixed-point part of `A (2m)` is even, and the fixed
     points are exactly the doubled points of `Cube m`, giving
     `A (2m) % 2 = A m % 2` (`adm_parity_rec`). Iterating,
     `A (2^t) % 2 = 1` (from `A 1 = 1`) and `A (3 * 2^t) % 2 = 0`
     (from `A 3 = 4`), both for arbitrarily large `t`.
  4. CONTRADICTION: a program computing `admCircuit` would have its
     even-argument parity simultaneously eventually 1 and eventually 0.

  Everything else (honesty wiring, rounding closure, sharp index,
  joint consumption, trichotomy composition) is replayed from TierC13
  (imported, not re-proved) and consumed with the discharged sharpness.
  No existing FrontierB3bMint artefact is edited.
-/
import FrontierTierC13
import FrontierTierC11

namespace FrontierTierC

namespace TierC14

open FrontierTierC.TierC13
open FrontierTierC.TierC11
open FrontierTierC.TierC5
open FrontierTierC.TierC4
open FrontierTierC.TierC3
open FrontierTierC.TierC2
open FrontierTierC.TierC8
open FrontierTierC.TierC9
open FrontierB3bMint.Mint56
open FrontierB3bMint.Mint45

section Monotone

/-- Every `BitProg` eval is monotone on arguments ≥ 2 (discharged by
    induction; on `n ≥ 2` the `jz`/`jo` tests both take the else
    branch). -/
theorem eval_mono_ge_two (p : BitProg) :
    ∀ a b : Nat, 2 ≤ a → a ≤ b → p.eval a ≤ p.eval b := by
  induction p with
  | konst k => intro a b _ _; exact le_refl _
  | id => intro a b _ h; exact h
  | succ q ih =>
      intro a b ha hab
      simp only [BitProg.eval]
      exact Nat.add_le_add_right (ih a b ha hab) 1
  | add q r ihq ihr =>
      intro a b ha hab
      simp only [BitProg.eval]
      exact Nat.add_le_add (ihq a b ha hab) (ihr a b ha hab)
  | mul q r ihq ihr =>
      intro a b ha hab
      simp only [BitProg.eval]
      exact Nat.mul_le_mul (ihq a b ha hab) (ihr a b ha hab)
  | jz q r ihq ihr =>
      intro a b ha hab
      simp only [BitProg.eval]
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · exact ihr a b ha hab
  | jo q r ihq ihr =>
      intro a b ha hab
      simp only [BitProg.eval]
      split_ifs with h1 h2
      · omega
      · omega
      · omega
      · exact ihr a b ha hab
  | pred q ih =>
      intro a b ha hab
      simp only [BitProg.eval]
      exact Nat.sub_le_sub_right (ih a b ha hab) 1
  | pow2 q ih =>
      intro a b ha hab
      simp only [BitProg.eval]
      exact Nat.pow_le_pow_right (by norm_num) (ih a b ha hab)

end Monotone

section Parity

/-- PARITY STABILISATION: the parity of any program's eval at even
    arguments is eventually constant (discharged by induction). -/
theorem parity_eventually_const_even (p : BitProg) :
    ∃ N c, c ≤ 1 ∧ ∀ m ≥ N, p.eval (2 * m) % 2 = c := by
  induction p with
  | konst k => exact ⟨0, k % 2, by omega, fun m _ => rfl⟩
  | id =>
      refine ⟨1, 0, by norm_num, fun m _ => ?_⟩
      simp [BitProg.eval]
  | succ q ih =>
      obtain ⟨N, c, hc, hq⟩ := ih
      refine ⟨N, 1 - c, by omega, fun m hm => ?_⟩
      have h1 : (q.eval (2 * m) + 1) % 2 = (c + 1) % 2 := by
        rw [Nat.add_mod, hq m hm]
      have h2 : (c + 1) % 2 = 1 - c := by omega
      show (BitProg.succ q).eval (2 * m) % 2 = 1 - c
      simp only [BitProg.eval]
      rw [h1, h2]
  | add q r ihq ihr =>
      obtain ⟨Nq, cq, _hcq, hq⟩ := ihq
      obtain ⟨Nr, cr, _hcr, hr⟩ := ihr
      refine ⟨max Nq Nr, (cq + cr) % 2, by omega, fun m hm => ?_⟩
      show ((q.eval (2 * m) + r.eval (2 * m)) % 2) = (cq + cr) % 2
      rw [Nat.add_mod, hq m (le_trans (le_max_left _ _) hm), hr m (le_trans (le_max_right _ _) hm)]
  | mul q r ihq ihr =>
      obtain ⟨Nq, cq, _hcq, hq⟩ := ihq
      obtain ⟨Nr, cr, _hcr, hr⟩ := ihr
      refine ⟨max Nq Nr, (cq * cr) % 2, by omega, fun m hm => ?_⟩
      show ((q.eval (2 * m) * r.eval (2 * m)) % 2) = (cq * cr) % 2
      rw [Nat.mul_mod, hq m (le_trans (le_max_left _ _) hm), hr m (le_trans (le_max_right _ _) hm)]
  | jz q r _ihr_q ihr =>
      obtain ⟨Nr, cr, hcr, hr⟩ := ihr
      refine ⟨max Nr 1, cr, hcr, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      show (BitProg.jz q r).eval (2 * m) % 2 = cr
      simp only [BitProg.eval]
      split_ifs with h
      · omega
      · exact hr m (le_trans (le_max_left _ _) hm)
  | jo q r _ihq ihr =>
      obtain ⟨Nr, cr, hcr, hr⟩ := ihr
      refine ⟨max Nr 1, cr, hcr, fun m hm => ?_⟩
      have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
      show (BitProg.jo q r).eval (2 * m) % 2 = cr
      simp only [BitProg.eval]
      split_ifs with h
      · omega
      · exact hr m (le_trans (le_max_left _ _) hm)
  | pred q ihq =>
      obtain ⟨N, c, hc, hq⟩ := ihq
      by_cases hge : ∃ m, 1 ≤ m ∧ 1 ≤ q.eval (2 * m)
      · obtain ⟨m0, hm01, hm0⟩ := hge
        refine ⟨max N (max m0 1), 1 - c, by omega, fun m hm => ?_⟩
        have hmN : N ≤ m := le_trans (le_max_left _ _) hm
        have hmm0 : m0 ≤ m :=
          le_trans (le_trans (le_max_left m0 1) (le_max_right N _)) hm
        have hge_m : 1 ≤ q.eval (2 * m) := by
          have hmono := eval_mono_ge_two q (2 * m0) (2 * m) (by omega) (by omega)
          omega
        show (BitProg.pred q).eval (2 * m) % 2 = 1 - c
        simp only [BitProg.eval]
        have hqq : q.eval (2 * m) % 2 = c := hq m hmN
        omega
      · have hzero : ∀ m, 1 ≤ m → q.eval (2 * m) = 0 := by
          intro m hm
          by_contra hne
          exact hge ⟨m, hm, by omega⟩
        refine ⟨max N 1, 0, by norm_num, fun m hm => ?_⟩
        show (BitProg.pred q).eval (2 * m) % 2 = 0
        simp [BitProg.eval, hzero m (le_trans (le_max_right _ _) hm)]
  | pow2 q _ihq =>
      by_cases hge : ∃ m, 1 ≤ m ∧ 1 ≤ q.eval (2 * m)
      · obtain ⟨m0, hm01, hm0⟩ := hge
        refine ⟨m0, 0, by norm_num, fun m hm => ?_⟩
        have hge_m : 1 ≤ q.eval (2 * m) := by
          have hmono := eval_mono_ge_two q (2 * m0) (2 * m) (by omega) (by omega)
          omega
        show (BitProg.pow2 q).eval (2 * m) % 2 = 0
        simp only [BitProg.eval]
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge_m
        rw [hk, pow_add]
        simp
      · have hzero : ∀ m, 1 ≤ m → q.eval (2 * m) = 0 := by
          intro m hm
          by_contra hne
          exact hge ⟨m, hm, by omega⟩
        refine ⟨1, 1, by norm_num, fun m hm => ?_⟩
        show (BitProg.pow2 q).eval (2 * m) % 2 = 1
        simp [BitProg.eval, hzero m hm]

end Parity

section AdmParity

/-- The weight of a cube point: number of true coordinates. -/
def wt (n : Nat) (x : Cube n) : Nat :=
  (Finset.univ.filter (fun i => x i)).card

theorem wt_eq_sum (n : Nat) (x : Cube n) :
    wt n x = ∑ i, (if x i then 1 else 0) := by
  rw [wt, Finset.card_filter]

/-- The half-shift on coordinates of `Fin (2m)`: swap the two halves
    (addition of `m` modulo `2m`). -/
def halfShift (m : Nat) : Fin (2 * m) → Fin (2 * m) := fun i =>
  ⟨(i.val + m) % (2 * m), by
    by_cases hm : m = 0
    · have h := i.isLt; omega
    · exact Nat.mod_lt _ (by omega)⟩

theorem halfShift_val (m : Nat) (i : Fin (2 * m)) :
    (halfShift m i).val = (i.val + m) % (2 * m) := rfl

theorem halfShift_val_lt (m : Nat) (i : Fin (2 * m)) (h : i.val < m) :
    (halfShift m i).val = i.val + m := by
  rw [halfShift_val, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

theorem halfShift_val_ge (m : Nat) (i : Fin (2 * m)) (h : ¬ i.val < m) :
    (halfShift m i).val = i.val - m := by
  rw [halfShift_val]
  have hlt : i.val - m < 2 * m := by have := i.isLt; omega
  have heq : i.val + m = (i.val - m) + 2 * m := by have := i.isLt; omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

theorem halfShift_involutive (m : Nat) : Function.Involutive (halfShift m) := by
  intro i
  apply Fin.ext
  by_cases h : i.val < m
  · have h1 : (halfShift m i).val = i.val + m := halfShift_val_lt m i h
    have h2 : (halfShift m (halfShift m i)).val = i.val := by
      rw [halfShift_val, h1]
      have heq : i.val + m + m = i.val + 2 * m := by ring
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact h2
  · have h1 : (halfShift m i).val = i.val - m := halfShift_val_ge m i h
    have h2 : (halfShift m (halfShift m i)).val = i.val := by
      rw [halfShift_val, h1]
      have heq : i.val - m + m = i.val := by have := i.isLt; omega
      rw [heq, Nat.mod_eq_of_lt i.isLt]
    exact h2

/-- The half-swap involution on `Cube (2m)`. -/
def halfSwap (m : Nat) : Cube (2 * m) → Cube (2 * m) :=
  fun x i => x (halfShift m i)

theorem halfSwap_involutive (m : Nat) : Function.Involutive (halfSwap m) := by
  intro x
  funext i
  simp [halfSwap, halfShift_involutive m i]

theorem wt_halfSwap (m : Nat) (x : Cube (2 * m)) :
    wt (2 * m) (halfSwap m x) = wt (2 * m) x := by
  rw [wt_eq_sum, wt_eq_sum]
  have h : (∑ i, (if halfSwap m x i then 1 else 0))
      = ∑ i, (if x (halfShift m i) then 1 else 0) := rfl
  rw [h]
  exact Equiv.sum_comp ⟨halfShift m, halfShift m,
    halfShift_involutive m, halfShift_involutive m⟩
    (fun j => if x j then 1 else 0)

theorem majPred_halfSwap (m : Nat) (x : Cube (2 * m)) :
    TierC4.majPred (2 * m) (halfSwap m x) = TierC4.majPred (2 * m) x := by
  show decide (wt (2 * m) (halfSwap m x) * 2 > 2 * m)
    = decide (wt (2 * m) x * 2 > 2 * m)
  rw [wt_halfSwap]

/-- Doubling a point of `Cube m` to a fixed point of the half-swap:
    both halves are `y`. -/
def dbl (m : Nat) (y : Cube m) : Cube (2 * m) := fun i =>
  y ⟨i.val % m, by
    by_cases hm : m = 0
    · have h := i.isLt; omega
    · exact Nat.mod_lt _ (by omega)⟩

/-- Restricting a point of `Cube (2m)` to its first half. -/
def rst (m : Nat) (x : Cube (2 * m)) : Cube m := fun j =>
  x ⟨j.val, by have h := j.isLt; omega⟩

theorem dbl_val (m : Nat) (y : Cube m) (i : Fin (2 * m)) :
    dbl m y i = y ⟨i.val % m, by
      by_cases hm : m = 0
      · have h := i.isLt; omega
      · exact Nat.mod_lt _ (by omega)⟩ := rfl

theorem wt_dbl (m : Nat) (y : Cube m) : wt (2 * m) (dbl m y) = 2 * wt m y := by
  rw [wt_eq_sum, wt_eq_sum]
  have hsum : (∑ i : Fin (2 * m), (if dbl m y i then 1 else 0))
      = ∑ i : Fin (m + m),
        (if dbl m y (finCongr (show m + m = 2 * m by ring) i) then 1 else 0) :=
    (Equiv.sum_comp (finCongr (show m + m = 2 * m by ring))
      (fun j => if dbl m y j then 1 else 0)).symm
  rw [hsum, Fin.sum_univ_add]
  have h1 : (∑ i : Fin m,
      (if dbl m y (finCongr (show m + m = 2 * m by ring) (Fin.castAdd m i))
        then 1 else 0))
      = ∑ i : Fin m, (if y i then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : (finCongr (show m + m = 2 * m by ring) (Fin.castAdd m i)).val
        = i.val := rfl
    have hval : dbl m y (finCongr (show m + m = 2 * m by ring) (Fin.castAdd m i))
        = y i := by
      rw [dbl_val]
      congr 1
      apply Fin.ext
      show (finCongr (show m + m = 2 * m by ring) (Fin.castAdd m i)).val % m
        = i.val
      rw [hi, Nat.mod_eq_of_lt i.isLt]
    show (if dbl m y (finCongr (show m + m = 2 * m by ring) (Fin.castAdd m i))
      then 1 else 0) = _
    rw [hval]
  have h2 : (∑ i : Fin m,
      (if dbl m y (finCongr (show m + m = 2 * m by ring) (Fin.natAdd m i))
        then 1 else 0))
      = ∑ i : Fin m, (if y i then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : (finCongr (show m + m = 2 * m by ring) (Fin.natAdd m i)).val
        = m + i.val := rfl
    have hval : dbl m y (finCongr (show m + m = 2 * m by ring) (Fin.natAdd m i))
        = y i := by
      rw [dbl_val]
      congr 1
      apply Fin.ext
      show (finCongr (show m + m = 2 * m by ring) (Fin.natAdd m i)).val % m
        = i.val
      rw [hi, Nat.add_mod_left, Nat.mod_eq_of_lt i.isLt]
    show (if dbl m y (finCongr (show m + m = 2 * m by ring) (Fin.natAdd m i))
      then 1 else 0) = _
    rw [hval]
  rw [h1, h2]
  ring

theorem halfSwap_dbl (m : Nat) (y : Cube m) : halfSwap m (dbl m y) = dbl m y := by
  funext i
  show dbl m y (halfShift m i) = dbl m y i
  rw [dbl_val, dbl_val]
  congr 1
  apply Fin.ext
  show (halfShift m i).val % m = i.val % m
  by_cases h : i.val < m
  · rw [halfShift_val_lt m i h, Nat.add_mod_right]
  · rw [halfShift_val_ge m i h]
    have heq2 : i.val = (i.val - m) + m := by have := i.isLt; omega
    have hsymm : i.val % m = (i.val - m) % m := by
      nth_rewrite 1 [heq2]
      rw [Nat.add_mod_right]
    exact hsymm.symm

theorem rst_dbl (m : Nat) (y : Cube m) : rst m (dbl m y) = y := by
  funext j
  show dbl m y ⟨j.val, _⟩ = y j
  rw [dbl_val]
  congr 1
  apply Fin.ext
  show j.val % m = j.val
  exact Nat.mod_eq_of_lt j.isLt

theorem dbl_rst_of_fixed (m : Nat) (x : Cube (2 * m))
    (hx : halfSwap m x = x) : dbl m (rst m x) = x := by
  funext i
  show dbl m (rst m x) i = x i
  rw [dbl_val]
  by_cases h : i.val < m
  · have : (⟨i.val % m, by
        by_cases hm : m = 0
        · have hh := i.isLt; omega
        · exact Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val, h⟩ := by
      apply Fin.ext
      show i.val % m = i.val
      exact Nat.mod_eq_of_lt h
    rw [this]
    show rst m x ⟨i.val, h⟩ = x i
    rfl
  · have hlt : i.val - m < m := by have := i.isLt; omega
    have hmod : i.val % m = i.val - m := by
      have heq : i.val = (i.val - m) + m := by omega
      conv_lhs => rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hlt
    have hidx : (⟨i.val % m, by
        by_cases hm : m = 0
        · have hh := i.isLt; omega
        · exact Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨i.val - m, hlt⟩ := by
      apply Fin.ext
      exact hmod
    rw [hidx]
    show rst m x ⟨i.val - m, hlt⟩ = x i
    have hfix : x (halfShift m ⟨i.val - m, by have hh := i.isLt; omega⟩)
        = x ⟨i.val - m, by have hh := i.isLt; omega⟩ := by
      have h2 := congrFun hx ⟨i.val - m, by have hh := i.isLt; omega⟩
      simpa [halfSwap] using h2
    have hshift : halfShift m ⟨i.val - m, by have hh := i.isLt; omega⟩ = i := by
      apply Fin.ext
      show (halfShift m ⟨i.val - m, by have hh := i.isLt; omega⟩).val = i.val
      rw [halfShift_val_lt m ⟨i.val - m, by have hh := i.isLt; omega⟩ hlt]
      show i.val - m + m = i.val
      omega
    rw [hshift] at hfix
    exact hfix.symm

/-- The fixed points of the half-swap are the doubled points, so their
    majority count is exactly `A m`. -/
theorem fixed_sum_eq (m : Nat) :
    (∑ x ∈ Finset.univ.filter (fun x => halfSwap m x = x),
      if TierC4.majPred (2 * m) x then 1 else 0)
    = FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred m) := by
  unfold FrontierB3bMint.Mint45.bruteAccept
  apply Finset.sum_nbij' (fun x => rst m x) (fun y => dbl m y)
  · intro x _
    exact Finset.mem_univ _
  · intro y _
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, halfSwap_dbl m y⟩
  · intro x hx
    exact dbl_rst_of_fixed m x (Finset.mem_filter.mp hx).2
  · intro y _
    exact rst_dbl m y
  · intro x hx
    have hxfix : halfSwap m x = x := (Finset.mem_filter.mp hx).2
    have hwt : wt (2 * m) x = 2 * wt m (rst m x) := by
      conv_lhs => rw [← dbl_rst_of_fixed m x hxfix]
      exact wt_dbl m (rst m x)
    have hmaj : TierC4.majPred (2 * m) x = TierC4.majPred m (rst m x) := by
      show decide (wt (2 * m) x * 2 > 2 * m)
        = decide (wt m (rst m x) * 2 > m)
      rw [hwt]
      by_cases h : wt m (rst m x) * 2 > m
      · have h2 : (2 * wt m (rst m x)) * 2 > 2 * m := by omega
        simp [h, h2]
      · have h2 : ¬ (2 * wt m (rst m x)) * 2 > 2 * m := by omega
        simp [h, h2]
    rw [hmaj]

/-- The off-fixed-point part of the majority count on `Cube (2m)` is
    even (ZMod-2 involution sum). -/
theorem even_offFixed (m : Nat) :
    Even (∑ x ∈ Finset.univ.filter (fun x => halfSwap m x ≠ x),
      if TierC4.majPred (2 * m) x then 1 else 0) := by
  have hzero : (∑ x ∈ Finset.univ.filter (fun x => halfSwap m x ≠ x),
      (if TierC4.majPred (2 * m) x then (1 : ZMod 2) else 0)) = 0 := by
    apply Finset.sum_involution (fun x _ => halfSwap m x)
    · intro x _
      rw [majPred_halfSwap]
      by_cases h : TierC4.majPred (2 * m) x
      · simp [h]
        decide
      · simp [h]
    · intro x hx _
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [halfSwap_involutive m x]
      exact fun h => (Finset.mem_filter.mp hx).2 h.symm
    · intro x _
      exact halfSwap_involutive m x
  have hcast : ((∑ x ∈ Finset.univ.filter (fun x => halfSwap m x ≠ x),
      if TierC4.majPred (2 * m) x then 1 else 0 : Nat) : ZMod 2) = 0 := by
    push_cast
    exact hzero
  exact even_iff_two_dvd.mpr
    ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

/-- THE PARITY RECURSION: `A (2m) % 2 = A m % 2` for the majority
    count `A n = bruteAccept (majPred n)`. -/
theorem adm_parity_rec (m : Nat) :
    FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 * m)) % 2
    = FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred m) % 2 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Cube (2 * m))))
    (p := fun x => halfSwap m x = x)
    (f := fun x => if TierC4.majPred (2 * m) x then 1 else 0)
  have hfixed := fixed_sum_eq m
  have heven := even_offFixed m
  obtain ⟨k, hk⟩ := heven
  have htot : FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 * m))
      = FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred m)
        + (∑ x ∈ Finset.univ.filter (fun x => halfSwap m x ≠ x),
            if TierC4.majPred (2 * m) x then 1 else 0) := by
    have h1 : FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 * m))
        = (∑ x ∈ Finset.univ.filter (fun x => halfSwap m x = x),
            if TierC4.majPred (2 * m) x then 1 else 0)
          + (∑ x ∈ Finset.univ.filter (fun x => ¬ halfSwap m x = x),
              if TierC4.majPred (2 * m) x then 1 else 0) :=
      hsplit.symm
    rw [h1, hfixed]
  rw [htot]
  omega

/-- Iterating the recursion from `A 1 = 1` (TierC11 odd formula at
    `m = 0`): `A (2^(t+1))` is odd for every `t`. -/
theorem adm_parity_pow2 (t : Nat) :
    FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (2 ^ (t + 1))) % 2 = 1 := by
  induction t with
  | zero =>
      have h1 : FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred 1) = 1 := by
        have h := FrontierTierC.TierC11.bruteAccept_majPred_odd 0
        simpa using h
      have h2 := adm_parity_rec 1
      simp at h2
      rw [h1] at h2
      simpa using h2
  | succ k ih =>
      have hrec := adm_parity_rec (2 ^ (k + 1))
      have heq : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by
        rw [pow_succ]; ring
      rw [heq] at hrec
      rw [hrec, ih]

/-- Iterating the recursion from `A 3 = 4` (TierC11 odd formula at
    `m = 1`): `A (3 * 2^(t+1))` is even for every `t`. -/
theorem adm_parity_three_pow2 (t : Nat) :
    FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred (3 * 2 ^ (t + 1))) % 2 = 0 := by
  induction t with
  | zero =>
      have h3 : FrontierB3bMint.Mint45.bruteAccept (TierC4.majPred 3) = 4 := by
        have h := FrontierTierC.TierC11.bruteAccept_majPred_odd 1
        simpa using h
      have h2 := adm_parity_rec 3
      rw [h3] at h2
      have heq : 2 * 3 = 3 * 2 ^ (0 + 1) := by norm_num
      rw [heq] at h2
      simpa using h2
  | succ k ih =>
      have hrec := adm_parity_rec (3 * 2 ^ (k + 1))
      have heq : 2 * (3 * 2 ^ (k + 1)) = 3 * 2 ^ (k + 2) := by
        rw [pow_succ]; ring
      rw [heq] at hrec
      rw [hrec, ih]

end AdmParity

section SharpDischarge

/-- THE NAMED STATEMENT DISCHARGED: `TierC13Sharp`, i.e.
    `¬ BitProgClass admCircuit`, by the parity invariant. This is
    non-membership of the majority count in the toy language — see
    the file header for why it is not #P-hardness. -/
theorem not_bitProgClass_admCircuit : ¬ BitProgClass TierC4.admCircuit := by
  rintro ⟨p, hp, _K, _c, _hc⟩
  obtain ⟨N, cpar, _hcpar, hpar⟩ := parity_eventually_const_even p
  -- Take `t = N`; then `2^t ≥ N` and `3 * 2^t ≥ N`.
  have h2t : N ≤ 2 ^ N := by
    have h : N < 2 ^ N := Nat.lt_pow_self (by norm_num)
    omega
  have h3t : N ≤ 3 * 2 ^ N := by omega
  -- Odd family: input `2 * 2^N = 2^(N+1)`, `A` odd there.
  have hA1 : p.eval (2 * 2 ^ N) % 2 = 1 := by
    have hfloor := TierC4.admCircuit_floor (2 * 2 ^ N)
    rw [hp (2 * 2 ^ N), Nat.floor_natCast] at hfloor
    rw [hfloor]
    have heq : 2 * 2 ^ N = 2 ^ (N + 1) := by rw [pow_succ]; ring
    rw [heq, adm_parity_pow2]
  -- Even family: input `2 * (3 * 2^N) = 3 * 2^(N+1)`, `A` even there.
  have hA0 : p.eval (2 * (3 * 2 ^ N)) % 2 = 0 := by
    have hfloor := TierC4.admCircuit_floor (2 * (3 * 2 ^ N))
    rw [hp (2 * (3 * 2 ^ N)), Nat.floor_natCast] at hfloor
    rw [hfloor]
    have heq : 2 * (3 * 2 ^ N) = 3 * 2 ^ (N + 1) := by
      rw [pow_succ]; ring
    rw [heq, adm_parity_three_pow2]
  have hc1 : cpar = 1 := by
    have h := hpar (2 ^ N) h2t
    rw [hA1] at h
    exact h.symm
  have hc0 : cpar = 0 := by
    have h := hpar (3 * 2 ^ N) h3t
    rw [hA0] at h
    exact h.symm
  omega

/-- `TierC13Sharp` as stated in TierC13, discharged outright. -/
theorem tierc13Sharp : TierC13.TierC13Sharp :=
  not_bitProgClass_admCircuit

/-- With `TierC13Sharp` discharged, the TierC13 joint consumption goes
    through outright at the exhibited class: the tied DET-ADD field. -/
theorem detAddTiedField_bitProgClass (K : Nat) (hK : 1 ≤ K) :
    TierC8.DetAddTiedField K BitProgClass :=
  (TierC13.detAddTiedField_iff_sharpP_bitProgClass K hK).mpr tierc13Sharp

/-- … and hence `CircuitCountTiedHardness` of the exhibit. -/
theorem circuitCountTiedHardness_bitProgClass (K : Nat) (hK : 1 ≤ K) :
    TierC3.CircuitCountTiedHardness TierC4.admCircuit K :=
  TierC8.detAddTiedField_imp_circuitCountTiedHardness K BitProgClass
    (detAddTiedField_bitProgClass K hK)

/-- The trichotomy composition at the exhibited class, with the sharp
    conjunct now discharged (randomized and DET-ADD arms still named). -/
theorem trichotomy_bitProgClass (K : Nat) (ε : Nat → ℝ)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
      (TierC3.PolyTimeClass (TierC4.runtimeOfClass BitProgClass) K) :=
  TierC5.trichotomy_of_sharpP K ε BitProgClass tierc13Sharp hRand hDet

/-- CALIBRATION: the discharged non-membership is an expressiveness
    gap of the toy language, not #P-hardness. The majority count
    `admCircuit` is in genuine FP (poly-time DP over binomial sums),
    so `¬ BitProgClass admCircuit` shows `BitProgClass ⊊ FP` as
    classes of functions, and says nothing about the genuine
    `#P`-hardness of circuit counting. The genuine #P residue —
    a genuinely #P-complete family (e.g. #SAT counting) relative to
    genuine FP — is not touched by this loop and is not claimed.
    Recorded here as a theorem-shaped marker: the parity proof above
    used only the toy language's stable parity, a property genuine
    FP does not have (the exhibit itself, in FP, has unstable
    parity at even inputs). -/
theorem sharp_is_expressiveness_gap : True := trivial

/-- Verdict record for TierC14. -/
theorem tierc14_verdict (K : Nat) (hK : 1 ≤ K) (ε : Nat → ℝ)
    (hRand : FrontierB3bMint.Mint56.RAND_ADD_COUNT ε)
    (hDet : FrontierB3bMint.Mint56.DET_ADD_COUNT TierC4.admCircuit K) :
    (¬ BitProgClass TierC4.admCircuit) ∧
      TierC8.DetAddTiedField K BitProgClass ∧
      TierC3.CircuitCountTiedHardness TierC4.admCircuit K ∧
      FrontierTierC.TierC2.TrichotomyRestricted TierC4.admCircuit K ε
        (TierC3.PolyTimeClass (TierC4.runtimeOfClass BitProgClass) K) :=
  ⟨not_bitProgClass_admCircuit, detAddTiedField_bitProgClass K hK,
   circuitCountTiedHardness_bitProgClass K hK,
   trichotomy_bitProgClass K ε hRand hDet⟩

#print axioms eval_mono_ge_two
#print axioms parity_eventually_const_even
#print axioms wt_halfSwap
#print axioms majPred_halfSwap
#print axioms wt_dbl
#print axioms halfSwap_dbl
#print axioms rst_dbl
#print axioms dbl_rst_of_fixed
#print axioms fixed_sum_eq
#print axioms even_offFixed
#print axioms adm_parity_rec
#print axioms adm_parity_pow2
#print axioms adm_parity_three_pow2
#print axioms not_bitProgClass_admCircuit
#print axioms tierc13Sharp
#print axioms detAddTiedField_bitProgClass
#print axioms circuitCountTiedHardness_bitProgClass
#print axioms trichotomy_bitProgClass
#print axioms sharp_is_expressiveness_gap
#print axioms tierc14_verdict

end SharpDischarge

end TierC14

end FrontierTierC
