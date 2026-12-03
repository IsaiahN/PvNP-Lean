import LeanReceipts.Statement
import LeanReceipts.WeakDual
import Mathlib.Tactic

set_option maxHeartbeats 1000000

-- probe 1: decide on Nodup of a concrete bool-list list
example : List.Nodup ([true, false, true] : List Bool) := by decide

-- probe 2: List.all_eq_true direction
example : ∀ a ∈ ([true, false, false] : List (List Bool)), a.length = 2 :=
  fun a ha => by
    have h := List.all_eq_true (p := fun (x : List Bool) => x.length == 2)
      (l := [true, false, false]) rfl
    exact List.all_eq_true.mp h a ha

-- probe 3: membership decide
example : [true, false] ∈ ([true, false, false] : List (List Bool)) := by decide

-- probe 4: or_false / not_mem_nil simp forms
example (p : Nat) (h : p = 1 ∨ p ∈ ([] : List Nat)) : p = 1 := by
  simp only [List.not_mem_nil, or_false] at h
  exact h

-- probe 5: btwnOk-style reduction by rfl on concrete lists
def btwnOkP : List Bool → List Bool → List Bool → Bool
  | [], [], [] => true
  | p :: ps, q :: qs, o :: os => ((o == p || o == q) && btwnOkP ps qs os)
  | _, _, _ => false

example : btwnOkP [true, false] [false, false] [true, false] = true := rfl
example : btwnOkP [false, true] [true, false] [true, false] = true := rfl

-- probe 6: wtMass-style foldl by rfl
def wtMassP (core : List (List Bool)) (wt : List Bool → Nat) : Nat :=
  core.foldl (fun acc a => acc + wt a) 0

example : wtMassP [[true], [false], [false]] (fun _ => 1) = 3 := rfl

-- probe 7: beq_iff_eq / Bool.or_eq_true / Bool.and_eq_true names
example (a b : Bool) (h : (a == b) = true) : a = b := by
  exact beq_iff_eq.mp h
example (a b : Bool) (h : (a || b) = true) : a = true ∨ b = true := by
  exact Bool.or_eq_true.mp h
example (a b : Bool) (h : (a && b) = true) : a = true ∧ b = true := by
  exact Bool.and_eq_true.mp h

-- probe 8: WeakDual names visible unqualified after import
open WeakDual in
example : WeakDualCert [[true]] [] (fun _ => 1) 0 := ⟨by simp, by simp, by simp, by simp, by omega⟩

-- probe 9: mem_append mpr form
example (x : Nat) (h : x ∈ [1, 2]) : x ∈ ([1, 2] ++ [3]) := List.mem_append.mpr (Or.inl h)

-- probe 10: parser computes by rfl
example : satOfBits [true, false, false, false, false, false] = true := rfl
example : satOfBits [false, false, false, false, false, false] = false := rfl

-- probe 11: Bool == on length
example : (([true, false] : List Bool).length == 2) = true := rfl

-- probe 12: rcases on simp-unfolded membership with rfl pattern
example (p : Nat) (hp : p ∈ ([1, 2, 3] : List Nat)) (hpne : p ≠ 2) : p = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | hp
  · rfl
  · rcases hp with rfl | hp
    · exact absurd rfl hpne
    · rcases hp with rfl | hp
      · rfl
      · exact absurd hp (by simp)
