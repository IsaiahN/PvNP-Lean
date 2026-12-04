import Mathlib.Tactic
import LeanReceipts.BridgeAc0R

set_option linter.unusedVariables false

-- A. log2 monotonicity via log_mono_right + log2_eq_log_two
theorem log2_le_log2' (m n : Nat) (h : m ≤ n) : Nat.log2 m ≤ Nat.log2 n := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  exact Nat.log_mono_right h

-- B. two_pow monotone
theorem two_pow_le_two_pow (m n : Nat) (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rfl
  | succ n ih =>
    rcases Nat.lt_or_ge m (n + 1) with hm | hm
    · have h1 := ih (by omega)
      have h2 : 2 ^ (n + 1) = 2 ^ n * 2 := Nat.pow_succ 2 n
      omega
    · have : m = n + 1 := by omega
      subst this
      rfl

theorem one_le_two_pow (w : Nat) : 1 ≤ 2 ^ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h2 : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
    omega

-- C. nodup length le via Nodup.subperm + subperm_iff
theorem nodup_length_le (l : List Nat) (w : Nat) (hn : l.Nodup) (hl : ∀ i ∈ l, i < w) :
    l.length ≤ w := by
  have hsub := List.Nodup.subperm hn (fun i hi => List.mem_range.mpr (hl i hi))
  obtain ⟨m, hperm, hsubl⟩ := List.subperm_iff.mp hsub
  have h1 : l.length ≤ m.length := hsubl.length_le
  have h2 : m.length = (List.range w).length := hperm.length_eq
  rw [List.length_range] at h2
  omega

-- D. max lemmas
example (a b : Nat) : a ≤ Nat.max a b := Nat.le_max_left a b
example (a b : Nat) : b ≤ Nat.max a b := Nat.le_max_right a b
example (a b w : Nat) (h1 : a ≤ w) (h2 : b ≤ w) : Nat.max a b ≤ w := Nat.max_le.mpr ⟨h1, h2⟩

-- E. recursive-sum machinery (atIdx form, as in BridgeAc0R)
def sum1 : Nat → List Nat → Nat
  | _, [] => 0
  | i, x :: rest => x + sum1 (i + 1) rest

theorem sum1_nil (i : Nat) : sum1 i [] = 0 := rfl
theorem sum1_cons (i x : Nat) (xs : List Nat) : sum1 i (x :: xs) = x + sum1 (i + 1) xs := rfl

theorem sum1_ge : ∀ (l : List Nat) (i : Nat), (∀ x ∈ l, 1 ≤ x) → l.length ≤ sum1 i l := by
  intro l
  induction l with
  | nil => intro i _; rw [sum1_nil]; rfl
  | cons x xs ih =>
    intro i hpos
    rw [sum1_cons]
    simp only [List.length_cons]
    have h := ih (i + 1) (fun y hy => hpos y (by rw [List.mem_cons]; exact Or.inr hy))
    have hposx : 1 ≤ x := hpos x (by simp)
    omega

theorem sum1_le_M : ∀ (l : List Nat) (off M : Nat),
    (∀ k, k < l.length → atIdx l k ≤ M) → sum1 off l ≤ l.length * M := by
  intro l
  induction l with
  | nil => intro off M _; rw [sum1_nil]; simp
  | cons x xs ih =>
    intro off M hbound
    rw [sum1_cons]
    have h1 : atIdx (x :: xs) 0 ≤ M := hbound 0 (by simp)
    have h1' : x ≤ M := by rwa [BridgeAc0R.atIdx_zero] at h1
    have h2 : sum1 (off + 1) xs ≤ xs.length * M := by
      refine ih (off + 1) M (fun k hk => ?_)
      exact hbound (k + 1) (by simp [hk])
    have h3 : (1 + xs.length) * M = xs.length * M + M := by
      rw [Nat.add_comm, Nat.succ_mul]
    omega

-- F. membership on literal 3-list
example (G : Nat) (hG : G ∈ ([1, 1, 1] : List Nat)) : G = 1 := by
  simp only [List.mem_cons] at hG
  rcases hG with hG | hG
  · exact hG
  simp only [List.mem_cons] at hG
  rcases hG with hG | hG
  · exact hG
  simp only [List.mem_cons, List.mem_nil, false_or] at hG
  exact hG

-- G. computable values
example : Nat.log2 2 = 1 := by rfl
example : Nat.log2 3 = 1 := by rfl
example : 2 ^ ([0, 1] : List Nat).length = 4 := by rfl
