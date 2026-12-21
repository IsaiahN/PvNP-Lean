import Mathlib.Tactic

/-!
# Slot (ii) Atom (v1) — named target shape, kernel-build gap

RUN 1607 slot (ii), formalized as a *shape* only. No P vs NP claim, no
circuit lower bound. The `Algorithm` / `algorithmCost` below are explicit
abstractions: this file does NOT assert that real PPT algorithms have
cost `(0,0)`. That existence claim is the named kernel-build gap.

Axioms: audited at the end; target grade is no `sorryAx`, no choice.
-/

set_option autoImplicit false

namespace SlotIIAtom

abbrev Cost := Nat × Nat

def bits (c : Cost) : Nat := c.1
def actions (c : Cost) : Nat := c.2
def costAdd (c d : Cost) : Cost := (c.1 + d.1, c.2 + d.2)
def costZero : Cost := (0, 0)
def costLe (c d : Cost) : Prop := c.1 ≤ d.1 ∧ c.2 ≤ d.2

/-- Q: both currencies fit the (zero) budget. -/
abbrev Q : Cost → Prop := fun c => c.1 = 0 ∧ c.2 = 0

/-- Fixed exhibited violator, cheap: one unit in each currency. -/
def notQ_fixed_f : Cost := (1, 1)

theorem notQ_fixed_f_property : ¬ Q notQ_fixed_f := by
  intro h
  exact Nat.one_ne_zero h.1

structure Algorithm where
  id : Nat

/-- Abstraction standing in for "cost of an algorithm" (v1 placeholder). -/
def algorithmCost (_a : Algorithm) : Cost := (0, 0)

/-- One lambda, one bound variable: the uniform universal-proof shape. -/
theorem universalProof : ∀ A : Algorithm, Q (algorithmCost A) :=
  fun _ => ⟨rfl, rfl⟩

def currencyBits : Cost := (1, 0)
def currencyActions : Cost := (0, 1)

theorem currencyBits_is_boundary : bits currencyBits ≤ 1 := Nat.le_refl 1
theorem currencyActions_is_boundary : actions currencyActions ≤ 1 := Nat.le_refl 1
theorem pair_price : costAdd currencyBits currencyActions = (1, 1) := rfl

/-- Non-producing verifier shape: applies a supplied proof, authors none. -/
theorem verifierCheck (p : ∀ A : Algorithm, Q (algorithmCost A)) (A : Algorithm) :
    Q (algorithmCost A) := p A

def provenanceGate (_c : Cost) : Bool := true

theorem slotII_check1 : ∀ A : Algorithm, Q (algorithmCost A) := universalProof
theorem slotII_check2 : ¬ Q notQ_fixed_f := notQ_fixed_f_property
theorem slotII_check4 : actions currencyActions ≤ 1 := currencyActions_is_boundary
theorem slotII_check5 : ¬ Q notQ_fixed_f ∧ notQ_fixed_f = (1, 1) :=
  ⟨notQ_fixed_f_property, rfl⟩
theorem slotII_check6 : ∀ (p : ∀ A : Algorithm, Q (algorithmCost A)) (A : Algorithm),
    Q (algorithmCost A) := verifierCheck

#print axioms universalProof
#print axioms notQ_fixed_f_property
#print axioms slotII_check5

end SlotIIAtom
