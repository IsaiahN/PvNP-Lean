import Mathlib.Tactic

/-!
# ZkBondSeatToy - a TOY / finite-grade facsimile of the cross-kind bond seat

ROOM DY (thread T4a). This is a TOY facsimile of the F4 shape named in
CL/CO/CQ and banked NAMED NOT EXHIBITED (Runs 1616/1620/1614, 1621, 1656/1657):

  F -> w conversion  +  R1 identity bond Vars(z) = X  +  R2 joining state

The two objects are of DIFFERENT KINDS (SatKind vs FormKind). They do not bond
directly; they join only through a state (Fig 13 :74-76). The facsimile exhibits:

  * a genuine bond at toy scale (non-vacuous landing);
  * OVERLAP IS NOT A STATE (Fig 12 :46-47): two kinds can share their whole
    index set and payload yet no joining state exists (the FILTER-NOT-BOND
    lesson, Run 1655) - the weight is not the conversion of any supplied bond;
  * WHICH BOND HOLDS IS NOT RECOVERABLE FROM THE OPERANDS (Fig 12 :46): two
    distinct joining states join the very same operands, so the state carries
    information the operands do not (Fig 12 :5 "the bond is the rest of the
    information, and it is the half nothing was recording");
  * a NON-PRODUCING verifier that checks a supplied bond proof but has no
    operation that authors one (the FacsimileReceipt pattern, Run 1568).

GRADE: TOY / finite model. This certifies the SHAPE of the bond seat at finite
grade. It is NOT the general-grade cross-kind identity bond, NOT slot (ii),
NOT a P vs NP / P != NP claim, and NOT a circuit lower bound (route ceiling).
The two grades are never merged. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option linter.defProp false

namespace ZkBondSeatToy

/-! ### 0. The two KINDS - different types, so no accidental identification -/

/-- KIND A, the SAT-domain side: a z-object carries its variable payload over
    Vars(z), modelled by the finite index type `Fin 2`. -/
structure SatKind where
  z : Fin 2 → Bool

/-- KIND B, the formula/weight side: carries the variable set X (payload) and
    a weight function w : X -> [0,1] (modelled by Nat at finite grade). -/
structure FormKind where
  X : Fin 2 → Bool
  w : Fin 2 → Nat

/-! ### 1. The F -> w conversion (the fixed, named conversion) -/

/-- THE F->w CONVERSION: true -> 1, false -> 0 at each variable. Fixed, so the
    conversion is part of the grammar, not smuggled into the joining state. -/
def f2w (z : Fin 2 → Bool) : Fin 2 → Nat := fun i => if z i then 1 else 0

/-! ### 2. The joining state - R1 identity bond + R2 joining state -/

/-- THE JOINING STATE. `keep` identifies Vars(z) with X positionwise; `swap`
    identifies them under the transposition of the two variables. It carries
    decidable equality CONSTRUCTIVELY (no Classical.choice). -/
inductive IdBond : Type where
  | keep : IdBond
  | swap : IdBond
deriving DecidableEq

/-- The variable identification effected by a joining state. -/
def bondMap : IdBond → Fin 2 → Fin 2
  | .keep, i => i
  | .swap, i => if i = (0 : Fin 2) then (1 : Fin 2) else 0

/-- The identification is a genuine bijection (involutive). -/
theorem bondMap_involutive (s : IdBond) (i : Fin 2) : bondMap s (bondMap s i) = i := by
  cases s with
  | keep => rfl
  | swap =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
          have hj : j = 0 := by omega
          subst j
          rfl

/-- THE JOINED FACT: the state s joins the SAT object a and the form object b
    when (i) the F->w conversion of a.z equals b.w [F->w conversion], and
    (ii) a.z agrees with b.X under the identity bond Vars(z) = X [R1].
    The state s is the R2 joining state: without a supplied s there is no join. -/
def Joined (s : IdBond) (a : SatKind) (b : FormKind) : Prop :=
  (∀ i, f2w a.z i = b.w i) ∧ (∀ i, a.z i = b.X (bondMap s i))

/-! ### 3. A genuine bond exists at toy scale (non-vacuous landing) -/

def toySat : SatKind := ⟨fun _ => true⟩
def toyForm : FormKind := ⟨fun _ => true, fun _ => 1⟩

theorem toyBond : Joined .keep toySat toyForm := by
  constructor
  · intro i; rfl
  · intro i; rfl

/-! ### 4. OVERLAP IS NOT A STATE (FILTER-NOT-BOND) -/

/-- A form object with the SAME variable set and SAME X payload as toyForm, but
    whose weight is not the F->w conversion of toySat.z. Full overlap of the
    two kinds, yet no joining state can join them. -/
def overlapFake : FormKind := ⟨fun _ => true, fun _ => 0⟩

theorem overlap_not_bond : ¬ ∃ s : IdBond, Joined s toySat overlapFake := by
  rintro ⟨s, h⟩
  have hw := h.1 (0 : Fin 2)
  simp [f2w, toySat, overlapFake] at hw

/-! ### 5. WHICH BOND HOLDS IS NOT RECOVERABLE FROM THE OPERANDS -/

/-- The SAME operands admit two DISTINCT joining states (the payload is
    symmetric under the transposition), so the state is extra structure not
    determined by the operands - Fig 12 :46 verbatim. -/
theorem state_not_from_operands :
    ∃ (a : SatKind) (b : FormKind) (s1 s2 : IdBond),
      s1 ≠ s2 ∧ Joined s1 a b ∧ Joined s2 a b := by
  refine ⟨toySat, toyForm, .keep, .swap, ?_, toyBond, ?_⟩
  · decide
  · constructor
    · intro i; rfl
    · intro i; simp [toySat, toyForm, bondMap]

/-! ### 6. A NON-PRODUCING verifier - checks, never authors -/

/-- The verifier APPLIES a supplied bond proof; it has no operation that builds
    one. For the overlap fake there is no proof to apply (overlap_not_bond). -/
@[reducible] def bondCheck (s : IdBond) (a : SatKind) (b : FormKind)
    (p : Joined s a b) : Joined s a b := p

theorem verifierAccepts : Joined .keep toySat toyForm :=
  bondCheck .keep toySat toyForm toyBond

/-! ### 7. THE CAPSTONE - one receipt, grade stamped TOY -/

theorem bondSeatReceipt :
    (∃ s : IdBond, Joined s toySat toyForm) ∧
    (¬ ∃ s : IdBond, Joined s toySat overlapFake) ∧
    (∃ (a : SatKind) (b : FormKind) (s1 s2 : IdBond),
      s1 ≠ s2 ∧ Joined s1 a b ∧ Joined s2 a b) ∧
    (∀ (s : IdBond) (i : Fin 2), bondMap s (bondMap s i) = i) := by
  exact ⟨⟨.keep, toyBond⟩, overlap_not_bond, state_not_from_operands, bondMap_involutive⟩

/-! ### 8. THE AXIOM AUDIT -/

#print axioms ZkBondSeatToy.bondMap_involutive
#print axioms ZkBondSeatToy.toyBond
#print axioms ZkBondSeatToy.overlap_not_bond
#print axioms ZkBondSeatToy.state_not_from_operands
#print axioms ZkBondSeatToy.verifierAccepts
#print axioms ZkBondSeatToy.bondSeatReceipt

#check ZkBondSeatToy.bondSeatReceipt

end ZkBondSeatToy
