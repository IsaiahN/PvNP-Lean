import LeanReceipts.Block0
import Mathlib.Tactic

open Dual

/-! Probe: syntax and lemma-name checks for the Farkas development. -/

-- 1. the getElem explicit-proof syntax
example (l : List Nat) (i : Nat) (h : i < l.length) : l[i]'h = l[i]'h := rfl

-- 2. finRange_succ_last
example (n : Nat) : List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [Fin.last n] :=
  List.finRange_succ_last

-- 3. Fin.sum_univ_castSucc
example (n : Nat) (f : Fin (n + 1) → ℚ) :
    ∑ i : Fin (n + 1), f i = (∑ i : Fin n, f i.castSucc) + f (Fin.last n) :=
  Fin.sum_univ_castSucc

-- 4. Finset.sum_sub_distrib / mul_sum / sum_eq_zero_iff_of_nonneg
example (s : Finset Nat) (f g : Nat → ℚ) :
    (∑ i ∈ s, (f i - g i)) = (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := Finset.sum_sub_distrib

example (s : Finset Nat) (a : ℚ) (f : Nat → ℚ) :
    (∑ i ∈ s, a * f i) = a * ∑ i ∈ s, f i := Finset.mul_sum _ _ _

example (s : Finset Nat) (f : Nat → ℚ) (hnn : ∀ i ∈ s, 0 ≤ f i) (h0 : ∑ i ∈ s, f i = 0)
    (j : Nat) (hj : j ∈ s) : f j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 j hj

-- 5. List.Zip.of_mem_zip
example (l1 : List Nat) (l2 : List ℚ) (r : Nat × ℚ)
    (h : r ∈ l1.zip l2) : r.1 ∈ l1 ∧ r.2 ∈ l2 := List.Zip.of_mem_zip h

-- 6. List.foldl_map
example (f : Nat → Nat → Nat) (g : String → Nat) (l : List String) (b : Nat) :
    List.foldl f b (l.map g) = List.foldl (fun x y => f x (g y)) b l := List.foldl_map f g l b

-- 7. List.mem_iff_getElem / getElem_mem
example (l : List Nat) (a : Nat) (h : a ∈ l) : ∃ i h', l[i]'h' = a := List.mem_iff_getElem.mp h
example (l : List Nat) (i : Nat) (h : i < l.length) : l[i]'h ∈ l := List.getElem_mem h

-- 8. mul_div_cancel-ish and div_nonneg
example (a b : ℚ) (hb : 0 < b) : (a / b) * b = a := by
  exact mul_div_cancel_right₀ (ne_of_gt hb) a

example (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := div_nonneg ha hb

-- 9. ring with divisions over ℚ
example (α S Q β : ℚ) : ((α - S) / β) * Q + (S / β) * Q = (α / β) * Q := by ring

-- 10. lt_of_not_le
example (x : ℚ) (h : ¬ (x ≤ 0)) : 0 < x := lt_of_not_le h

-- 11. zip cons cons + qcomb-style rfl
example (q : (Nat → ℚ) × List Lit) (tl : List ((Nat → ℚ) × List Lit)) (w : List ℚ) (c : ℚ) :
    (q :: tl).zip (c :: w) = (q, c) :: tl.zip w := rfl

-- 12. Finset.univ.toList + mem
example (n : Nat) (σ : Fin n → Bool) : σ ∈ (Finset.univ (α := Fin n → Bool)).toList :=
  Finset.mem_toList.mpr Finset.mem_univ

-- 13. decide_eq_true_eq
example (P : Prop) [d : Decidable P] (h : decide P = true) : P := decide_eq_true h

-- 14. Finset.sum_add_distrib
example (s : Finset Nat) (f g : Nat → ℚ) :
    (∑ i ∈ s, (f i + g i)) = (∑ i ∈ s, f i) + (∑ i ∈ s, g i) := Finset.sum_add_distrib

-- 15. mul_le_mul_of_nonneg_left
example (a b c : ℚ) (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := mul_le_mul_of_nonneg_left hab hc

-- 16. div' lemmas for the feasibility step
example (x c : ℚ) (hc : 0 < c) (h : x ≤ c * c') : x / c ≤ c' := by
  exact (div_le_iff₀ hc).mp h

-- 17. getElem_cons_succ/zero
example (a : Nat) (l : List Nat) (i : Fin l.length) :
    (a :: l)[i.succ]'(by simp [i.isLt]) = l[i]'i.isLt := by simp

-- 18. List.length_cons / length_map
example (q : (Nat → ℚ) × List Lit) (tl : List ((Nat → ℚ) × List Lit)) (w : List ℚ)
    (hlen : w.length = tl.length) : (0 :: w).length = (q :: tl).length := by
  simp [List.length_cons, hlen]

-- 19. classical dite in a def
open Classical in
noncomputable def probeRep (σ : Nat → Bool) : List Lit :=
  if h : ∃ t : List Lit, ∀ i : Nat, termSat t [true, false] = σ i then h.choose else []

open Classical in
theorem probeRep_spec (σ : Nat → Bool)
    (h : ∃ t : List Lit, ∀ i : Nat, termSat t [true, false] = σ i) :
    ∀ i : Nat, termSat (probeRep σ) [true, false] = σ i := by
  rw [probeRep, dif_pos h]
  exact h.choose_spec.2

-- 20. termSat_len_eq exists in Block2's earlier part? (declared at line 2005) — check via Block0 only:
-- (termSat_len_eq lives in Block2, so NOT available here; skip)

-- 21. Finset.mem_filter
example (n : Nat) (σ : Fin n → Bool) [DecidablePred (fun x : Fin n → Bool => x 0 = true)]
    (h : σ ∈ (Finset.univ.filter fun x : Fin n → Bool => x 0 = true)) : σ 0 = true :=
  (List.mem_filter.mp (by simpa using Finset.mem_toList.mp h)).2 |> fun _ => by
    exact Finset.mem_filter.mp h |>.2

-- 22. List.not_mem_nil
example (x : Nat) (h : x ∈ ([] : List Nat)) : False := by simp at h

-- 23. mul_comm in sums: y j * (r.2 * v j) = r.2 * (y j * v j)
example (y : Nat → ℚ) (r : Nat → ℚ) (c : ℚ) (j : Nat) :
    y j * (c * r j) = c * (y j * r j) := by ring

-- 24. neg_nonneg / mul_neg / mul_nonneg
example (a b : ℚ) (ha : 0 ≤ a) (hb : b ≤ 0) : 0 ≤ a * (-b) := mul_nonneg ha (neg_nonneg.mpr hb)
example (a b : ℚ) : a * (-b) = -(a * b) := mul_neg a b |>.symm

-- 25. Fin.sum_univ_succ
example (n : Nat) (f : Fin (n + 1) → ℚ) :
    ∑ i : Fin (n + 1), f i = f 0 + ∑ i : Fin n, f i.succ := Fin.sum_univ_succ

-- 26. Finset.sum_div
example (s : Finset Nat) (f : Nat → ℚ) (c : ℚ) (hc : c ≠ 0) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  rw [eq_div_iff hc]
  exact Finset.sum_mul _ _ _
