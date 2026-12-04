import Mathlib.Tactic

set_option linter.unusedVariables false

-- 1. log2 monotonicity name
example (m n : Nat) (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := Nat.log2_le_log2 h

-- 2. pow_succ
example (n : Nat) : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
  rw [Nat.pow_succ]
  omega

-- 3. range lemmas + sum
example (g h : Nat → Nat) (n : Nat) :
    ((List.range (n + 1)).map (fun i => g i + h i)).sum
      = ((List.range (n + 1)).map g).sum + ((List.range (n + 1)).map h).sum := by
  simp only [List.range_succ, List.map_append, List.sum_append]
  rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
  simp only [List.sum_nil, List.map_nil]
  omega

-- 4. per-position sum bound by constant
example (f : Nat → Nat) (M n : Nat) (h : ∀ i, i < n → f i ≤ M) :
    ((List.range n).map f).sum ≤ n * M := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.sum_append]
    have h1 : ((List.range n).map f).sum ≤ n * M := ih (fun i hi => h i (by omega))
    have h2 : f n ≤ M := h n (by simp)
    omega

-- 5. nodup length le
example (l : List Nat) (w : Nat) (hn : l.Nodup) (hl : ∀ i ∈ l, i < w) : l.length ≤ w := by
  have h1 := List.subperm_of_subset_nodup hn (fun i hi => List.mem_range.mpr (hl i hi))
  have h2 := h1.length_le
  rw [List.length_range] at h2
  exact h2

-- 6. max lemmas via omega
example (a b : Nat) : b ≤ Nat.max a b := by omega
example (a b : Nat) : a ≤ Nat.max a b := by omega
example (a b w : Nat) (h1 : a ≤ w) (h2 : b ≤ w) : Nat.max a b ≤ w := by omega

-- 7. mul lemmas
example (C s k : Nat) (h : k ≤ s) : C * k ≤ C * s := Nat.mul_le_mul (Nat.le_refl C) h

-- 8. computable log2 values
example : Nat.log2 2 = 1 := by rfl
example : Nat.log2 3 = 1 := by rfl
example : Nat.log2 1 = 0 := by rfl

-- 9. omega with pow atoms
example (W : Nat) (k : Nat) (h : k ≤ W) (hK : 2 ^ k ≤ 2 ^ W) :
    2 ^ k ≤ 2 ^ W + Nat.log2 5 + 1 := by omega

-- 10. two_pow_le_two_pow self-contained
theorem two_pow_le_two_pow (m n : Nat) (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · have h1 := ih (by omega)
      have h2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ]; omega
      omega
    · have : m = n + 1 := by omega
      subst this
      rfl

-- 11. gateCostSum ≥ length style induction
def sum1 : Nat → List Nat → Nat
  | _, [] => 0
  | i, x :: rest => x + sum1 (i + 1) rest

theorem sum1_ge : ∀ (l : List Nat) (i : Nat), l.length ≤ sum1 i l := by
  intro l
  induction l with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    have h := ih (i + 1)
    simp only [sum1, List.length_cons]
    omega
