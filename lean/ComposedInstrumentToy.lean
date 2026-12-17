import Mathlib.Tactic
import UniversalToy
import ExtrapolationToy

/-!
# ComposedInstrumentToy — the mint-leg's kernel receipt: a COMPOSED toy instrument

ROOM AH (the mint-leg's receipt). This file composes THREE banked shapes into
ONE finite-model instrument, carrying each member's axiom grade forward (never
averaged, Fig 13 :36-39):

  1. UNIVERSAL PROPERTY OVER A FINITE CLASS — UniversalToy's uniform forall-lambda
     over the 8 oracles of the Flattening toy. The banked object
     `UniversalToy.universalProof : ∀ O : Q3 → Bool, Fall O` is carried forward
     unchanged, and its 8 oracles are reused to index an 8-element class of
     sample masks (the objects of Q).
  2. NON-PRODUCING VERIFIER — the checker that validates a supplied proof object
     but has NO operation that authors one (UniversalToy's verifier seat).
  3. CONCRETE VIOLATING WITNESS — ExtrapolationToy's generalization gap at the
     specific point: at the x = 6-only subsample the learner's true error is 4,
     strictly above the class optimum 2.

CONCRETELY, the four required deliverables:
  - a property `Q` over a finite class of objects (here: subsample masks):
    `Q S := trueErr toyTarget (uniLearner toyTarget S) ≤ 2` — "the universal
    learner achieves the class optimum";
  - a UNIVERSAL proof of Q for every member of the class
    (`qUniversal : ∀ i : Fin 8, Q (honestMask i)`), by ONE `decide` on the
    forall statement (Run 1478 / ExtrapolationToy lesson);
  - a FIXED object `witnessS` (subsample on x = 6 only) whose behavior VIOLATES
    Q (`qViolated : ¬ Q witnessS`), checked concretely by `decide` and matched to
    the banked `ExtrapolationToy.partial_slack_real`;
  - a VERIFIER that checks the violation WITHOUT producing the universal proof:
    `verifierCheckUniversal` only APPLIES a supplied object (no constructor),
    and `verifierCheckViolation` checks the witness by direct computation.

THE COMPOSITION (one instrument, three inherited seats):
  `composedInstrument` packages the universal universal (slot (ii) shape), the
  violation (slot (iii) shape) and the non-producing verifier (slot (viii)
  shape) into one theorem, with the witness proved OUTSIDE the finite class.

GRADE: TOY / finite model only. This certifies the SHAPE of the mint-leg at the
toy grade. It is NOT the general-grade slot (ii) universal proof (R3 stays
OWED), NOT a P = NP / P != NP claim, and NOT a circuit lower bound. The kernel
is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace ComposedInstrumentToy

open UniversalToy
open ExtrapolationToy

/-! ### 0. The banked pieces, carried forward unchanged -/

/-- **SEAT 1 (banked universal object).** The universal forall-lambda over the
8 oracles of UniversalToy is carried forward unchanged: one term uniform in O. -/
theorem bankedUniversalCarried : ∀ O : Q3 → Bool, Fall O :=
  UniversalToy.universalProof

/-- The 8 oracles, enumerated at the constructive index type `Fin 8`; this is
the exact class UniversalToy quantified over, now usable as a finite index. -/
def oracleVec : Fin 8 → (Q3 → Bool) :=
  ![O000, O001, O010, O011, O100, O101, O110, O111]

/-- The finite class of OBJECTS: subsample masks over the domain `Fin 7`, one
per oracle. Position 0 is always revealed; positions 1, 2, 4 carry the oracle's
three bits; positions 3, 5, 6 are always revealed. Every such mask reveals
points 0 and 6, which forces the learner to a genuinely optimal machine. -/
def honestMask (i : Fin 8) : Fin 7 → Bool :=
  let O := oracleVec i
  ![true, O 1, O 2, true, O 0, true, true]

/-! ### 1. The property Q over the finite class of objects -/

/-- **THE PROPERTY Q.** A property of a subsample mask: the universal learner,
using that mask, achieves the class optimum (true error ≤ 2) on `toyTarget`.
Q is stated WITHOUT naming the finite class or the enumeration — the
"statable without naming the class" slot of SHAPE(Q, f). -/
@[reducible] def Q (S : Fin 7 → Bool) : Prop :=
  trueErr toyTarget (uniLearner toyTarget S) ≤ 2

/-! ### 2. THE UNIVERSAL PROOF: Q for every member of the finite class -/

/-- **THE UNIVERSAL PROPERTY, PROVED.** One `decide` discharges the whole
forall over the 8 class members: each `honestMask i` reveals points 0 and 6, so
the learner picks an optimal machine (true error 2 ≤ 2). This is the finite-model
receipt for slot (ii)'s SHAPE, uniform across the class in one term. -/
theorem qUniversal : ∀ i : Fin 8, Q (honestMask i) := by
  decide

/-! ### 3. THE FIXED VIOLATING OBJECT -/

/-- **THE VIOLATING WITNESS.** ExtrapolationToy's x = 6-only subsample — a
fixed object. Its behavior violates Q: the learner picks machine 0 with true
error 4 > 2. This is the concrete generalization gap at a specific point. -/
def violatingObject : Fin 7 → Bool := witnessS

/-- **THE VIOLATION, CHECKED CONCRETELY.** `decide` evaluates the witness
directly: the learner's true error on this subsample is 4, so Q fails. -/
theorem qViolatedConcretely : ¬ Q violatingObject := by
  decide

/-- **THE VIOLATION MATCHES THE BANKED GAP.** The concrete check agrees with
ExtrapolationToy's `partial_slack_real` (`trueErr = 4`), so this receipt's
witness IS the banked generalization gap, not a re-invented object. -/
theorem qViolated : ¬ Q violatingObject := by
  intro h
  unfold Q violatingObject at h
  rw [ExtrapolationToy.partial_slack_real] at h
  omega

/-- **THE WITNESS IS OUTSIDE THE FINITE CLASS.** Every `honestMask i` reveals
point 0 (true), while `witnessS` reveals only point 6 (so it is false at 0).
Hence the violator is outside the universally-certified class: there is no
contradiction between the universal proof and the violation — that is exactly
the natural-proofs/instrument shape, translated to toy scale. -/
theorem witnessOutsideClass : ∀ i : Fin 8, violatingObject ≠ honestMask i := by
  intro i h
  have h0 := congrFun h (0 : Fin 7)
  simp [violatingObject, ExtrapolationToy.witnessS, honestMask] at h0

/-! ### 4. THE NON-PRODUCING VERIFIER -/

/-- **THE VERIFIER (non-producing).** It CHECKS a supplied universal object at
one class member; its only move is application `p i`. It has no operation that
BUILDS such an object (no enumeration, no synthesis), mirroring UniversalToy's
verifier seat. Marked `@[reducible]` so decide/inquiry sees through it. -/
@[reducible] def verifierCheckUniversal
    (p : ∀ i : Fin 8, Q (honestMask i)) (i : Fin 8) : Q (honestMask i) := p i

/-- **THE VERIFIER CHECKS THE VIOLATION WITHOUT THE UNIVERSAL PROOF.** The
violation check touches only the concrete witness and `decide`; it never
references `qUniversal` and constructs no universal object. Marked
`@[reducible]`. -/
@[reducible] def verifierCheckViolation : ¬ Q violatingObject := qViolatedConcretely

/-- The verifier accepts the supplied universal object at every class member. -/
theorem verifierAcceptsUniversal : ∀ i : Fin 8, Q (honestMask i) :=
  fun i => verifierCheckUniversal qUniversal i

/-! ### 5. THE COMPOSED INSTRUMENT (capstone) -/

/-- **THE COMPOSED INSTRUMENT.** The mint-leg's receipt at the toy grade: the
banked universal object (slot (ii) lineage), the universally-proved Q over the
finite class, the fixed violating object outside the class (slot (iii) shape),
the concrete violation, and the non-producing verifier (slot (viii) shape) —
all in one theorem, each member's grade carried forward. -/
theorem composedInstrument :
    (∀ O : Q3 → Bool, Fall O) ∧
    (∀ i : Fin 8, Q (honestMask i)) ∧
    (∀ i : Fin 8, violatingObject ≠ honestMask i) ∧
    (¬ Q violatingObject) :=
  ⟨bankedUniversalCarried, qUniversal, witnessOutsideClass, qViolated⟩

/-- **TOY-GRADE MARKER.** This receipt certifies SHAPE only, at the finite
model. The general-grade slot (ii) universal proof stays the premise R3 (OWED);
no P vs NP claim; no circuit lower bound. -/
theorem toyGradeReceipt :
    (∀ i : Fin 8, Q (honestMask i)) ∧ (¬ Q violatingObject) :=
  ⟨qUniversal, qViolated⟩

/-! ### THE AXIOM AUDIT (every new declaration audited at the file's bottom) -/

#print axioms ComposedInstrumentToy.bankedUniversalCarried
#print axioms ComposedInstrumentToy.oracleVec
#print axioms ComposedInstrumentToy.honestMask
#print axioms ComposedInstrumentToy.Q
#print axioms ComposedInstrumentToy.qUniversal
#print axioms ComposedInstrumentToy.violatingObject
#print axioms ComposedInstrumentToy.qViolatedConcretely
#print axioms ComposedInstrumentToy.qViolated
#print axioms ComposedInstrumentToy.witnessOutsideClass
#print axioms ComposedInstrumentToy.verifierCheckUniversal
#print axioms ComposedInstrumentToy.verifierCheckViolation
#print axioms ComposedInstrumentToy.verifierAcceptsUniversal
#print axioms ComposedInstrumentToy.composedInstrument
#print axioms ComposedInstrumentToy.toyGradeReceipt

#check ComposedInstrumentToy.composedInstrument
#check ComposedInstrumentToy.qUniversal
#check ComposedInstrumentToy.qViolated

end ComposedInstrumentToy
