import Mathlib.Tactic

example (P Q : Prop) (h : ¬ (P ∧ Q)) : ¬ P ∨ ¬ Q := by
  by_contra h1
  -- what is h1's type here?
  have h2 : P ∧ Q := by by_contra h3; exact h1 h3
  exact h h2

example (p : Nat → Prop) (h : ¬ ∃ x, p x) (x : Nat) (hx : p x) : False := by
  by_contra hcon
  -- is hcon : ¬ (p x) or something else?
  exact h ⟨x, hx⟩
