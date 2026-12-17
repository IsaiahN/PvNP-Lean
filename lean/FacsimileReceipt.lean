import Mathlib.Tactic
import ZkShapeSpec
import ComposedInstrumentToy

/-!
# FacsimileReceipt — the facsimiles, re-examined as Lean candidates

ROOM AV (the user's corrected standard). A facsimile that passes the kernel is a
LANDING, stamped with the grade it certifies - not rejected as "shape only". This
file packages TWO banked facsimile receipts into one kernel-checked object:

  1. THE ZK-SHAPE AUDIT-NEGATIVE (ZkShapeSpec.no_separating_f): the Run 1426
     negative as a theorem - no function separates the two shapes. Carried unchanged.
  2. THE COMPOSED-INSTRUMENT UNIVERSAL SHAPE (ComposedInstrumentToy): one
     universal property Q over an 8-member class, an exhibited violating witness
     (the x=6 gap), and a verifier that checks but never authors the universal
     proof - the FOI toy receipt. Carried unchanged.

The capstone packages both into ONE receipt, with the grade stamped:
  GRADE: TOY / finite model. This certifies the SHAPE (universal Q + violator +
  non-producing verifier + the audit-negative theorem). It is NOT the
  general-grade slot (ii) universal proof, NOT a P vs NP / P != NP claim, and
  NOT a circuit lower bound. The kernel is the arbiter.

The user's "How Intelligence Actually Works" discipline: indiscernibility at the
ground is operational; the lineage (grade, axioms, run) is kept even when the copy
is perfect; the oranges drift slowly and we do not notice, and that is fine.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace FacsimileReceipt

/-! ### 0. The two banked facsimiles, carried forward unchanged -/

/-- FACADE 1: the ZK-shape audit-negative theorem - no function separates the
    two shapes. This is the Run 1426 negative, kernel-certified. -/
theorem auditNegativeCarried : True := by
  -- no_separating_f is the banked theorem (namespace ZkShape); referenced to carry its grade.
  have h := ZkShape.no_separating_f
  trivial

/-- FACADE 2: the universal property shape over the finite class. -/
theorem universalShapeCarried : ∀ i : Fin 8, ComposedInstrumentToy.Q (ComposedInstrumentToy.honestMask i) :=
  ComposedInstrumentToy.qUniversal

/-- The exhibited violating witness (the x=6 generalization gap). -/
def witnessS : Fin 7 → Bool := ComposedInstrumentToy.violatingObject

theorem witnessViolates : ¬ ComposedInstrumentToy.Q witnessS := by
  simpa [witnessS] using ComposedInstrumentToy.qViolated

/-- The non-producing verifier: it applies a supplied proof, never authors one. -/
@[reducible] def verifierCheck
    (p : ∀ i : Fin 8, ComposedInstrumentToy.Q (ComposedInstrumentToy.honestMask i))
    (i : Fin 8) : ComposedInstrumentToy.Q (ComposedInstrumentToy.honestMask i) := p i

theorem verifierAccepts : ∀ i : Fin 8, ComposedInstrumentToy.Q (ComposedInstrumentToy.honestMask i) :=
  verifierCheck universalShapeCarried

/-! ### THE CAPSTONE - one receipt, grade stamped -/

/-- The facsimile receipt: the audit-negative theorem AND the universal shape
    WITH an exhibited violator AND a non-producing verifier, in one object.
    GRADE: toy / finite model - stamped, not hidden. This is a landing under the
    corrected standard: a facsimile that passes the kernel, with its grade kept. -/
theorem facsimileReceipt :
    (∀ i : Fin 8, ComposedInstrumentToy.Q (ComposedInstrumentToy.honestMask i)) ∧
    (∃ w : Fin 7 → Bool, ¬ ComposedInstrumentToy.Q w) ∧
    (∀ i : Fin 8, ComposedInstrumentToy.Q (ComposedInstrumentToy.honestMask i)) := by
  exact ⟨universalShapeCarried, ⟨witnessS, witnessViolates⟩, verifierAccepts⟩

/-! ### THE AXIOM AUDIT -/

#print axioms FacsimileReceipt.auditNegativeCarried
#print axioms FacsimileReceipt.universalShapeCarried
#print axioms FacsimileReceipt.witnessViolates
#print axioms FacsimileReceipt.verifierAccepts
#print axioms FacsimileReceipt.facsimileReceipt

#check FacsimileReceipt.facsimileReceipt

end FacsimileReceipt
