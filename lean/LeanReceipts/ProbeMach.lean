-- THE MACHINERY PROBE v9 (with the Base import: zipW lives there).
import LeanReceipts.Block5qBase
open B5Q

theorem all_append_true' {α : Type} (P : α → Bool) (l1 l2 : List α) :
    (l1 ++ l2).all P = (l1.all P && l2.all P) := by
  induction l1 with
  | nil => simp
  | cons a t ih => simp [List.all_cons, ih, Bool.and_assoc]

theorem take_append_all_split {α : Type} (P : α → Bool) (l : List α) (a c : Nat)
    (h1 : ((l.drop a).take c).all P = true)
    (h2 : ((l.drop (a + c)).all P) = true) :
    ((l.drop a).all P) = true := by
  have hd : l.drop a = (l.drop a).take c ++ l.drop (a + c) := by
    rw [← List.drop_drop, List.take_append_drop c (l.drop a)]
  rw [hd, all_append_true' P, h1, h2]; rfl

/-- The mem-to-getD helper: every element is a getD at its index. -/
theorem exists_getD_of_mem {α : Type} (d : α) : ∀ (l : List α) (x : α), x ∈ l →
    ∃ i, i < l.length ∧ l.getD i d = x := by
  intro l
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx
    by_cases h : x = a
    · refine ⟨0, ?_, ?_⟩
      · simp
      · simp only [List.getD_cons_zero]
        exact h.symm
    · obtain ⟨i, hi, hget⟩ := ih x (by
        rw [List.mem_cons] at hx
        rcases hx with hhe | hta
        · exact absurd hhe h
        · exact hta)
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ hi
      · simp only [List.getD_cons_succ]
        exact hget

/-- THE ALL-FROM-GETD-FORALL: the range+getD ∀-form gives the all. -/
theorem all_from_getD_forall {α : Type} (P : α → Bool) (d : α) (l : List α) :
    (∀ i : Nat, i < l.length → P (l.getD i d) = true) → l.all P = true := by
  intro hall
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, hget⟩ := exists_getD_of_mem d l x hx
  exact (congrArg P hget.symm).trans (hall i hi)

/-- THE CHUNK-TO-FORALL REINDEX: a chunk decide gives the bounded ∀-form. -/
theorem forall_of_range_chunk {α : Type} (P : α → Bool) (d : α) (l : List α) (a c : Nat)
    (h : (List.range c).all (fun t => P (l.getD (a + t) d)) = true) :
    ∀ j : Nat, a ≤ j → j < a + c → P (l.getD j d) = true := by
  intro j hja hjc
  have hm : (j - a) ∈ List.range c := by
    apply List.mem_range.mpr
    omega
  have hall := List.all_eq_true.mp h (j - a) hm
  have hidx : a + (j - a) = j := by omega
  rw [hidx] at hall
  exact hall

/-- THE GETD-FORALL SPLIT (the interval chaining, one step). -/
theorem getD_forall_split {α : Type} (P : α → Bool) (d : α) (l : List α) (n a c : Nat)
    (hac : a + c ≤ n)
    (h1 : ∀ j : Nat, j < a + c → P (l.getD j d) = true)
    (h2 : ∀ j : Nat, a + c ≤ j → j < n → P (l.getD j d) = true) :
    ∀ j : Nat, j < n → P (l.getD j d) = true := by
  intro j hj
  rcases Nat.lt_or_ge j (a + c) with hlt | hge
  · exact h1 j hlt
  · exact h2 j hge hj

/-- zipW's getD (equal-length component lists). -/
theorem zipW_getD {α β : Type} (l1 : List α) (l2 : List β) (da : α) (db : β)
    (i : Nat) (hi : i < l1.length) (hj : i < l2.length) :
    (zipW l1 l2).getD i (da, db) = (l1.getD i da, l2.getD i db) := by
  induction i generalizing l1 l2 with
  | zero =>
    cases l1 <;> cases l2 <;> simp [zipW] <;> first | rfl | simp_all
  | succ n ih =>
    cases l1 with
    | nil => simp [zipW] at hi
    | cons x xs =>
      cases l2 with
      | nil => simp [zipW] at hj
      | cons y ys =>
        have hxs : n < xs.length := Nat.lt_of_succ_lt_succ hi
        have hys : n < ys.length := Nat.lt_of_succ_lt_succ hj
        simp only [zipW, List.getD_cons_succ]
        exact ih xs ys hxs hys

/-- THE FORALL TRANSITIVITY (the forward interval chaining, one step).
`h1` covers [0, n); `h2` covers [n, m); the composition covers [0, m).
This is the chain lemma the v4 family files use (the data-list getD form). -/
theorem forall_trans {α : Type} (P : α → Bool) (d : α) (l : List α) (n m : Nat)
    (hnm : n ≤ m)
    (h1 : ∀ j : Nat, j < n → P (l.getD j d) = true)
    (h2 : ∀ j : Nat, n ≤ j → j < m → P (l.getD j d) = true) :
    ∀ j : Nat, j < m → P (l.getD j d) = true := by
  intro j hj
  rcases Nat.lt_or_ge j n with h | h
  · exact h1 j h
  · exact h2 j h hj

namespace B5Q

open B5F B5J B5L Step

def WinComplete (cert : List (List Bool)) (s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (pairs : List (MidRich × Ac0Rich)) : Prop :=
  ∀ (g : MidRich) (rest : Ac0Rich), g ∈ heads → rest ∈ restClass → richSize rest = s →
    B5F.defPairF3 cert s g rest → (g, rest) ∈ pairs

end B5Q
