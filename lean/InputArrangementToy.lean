import Mathlib.Tactic
import UniversalToy
import ExtrapolationToy
import ComposedInstrumentToy

/-!
# InputArrangementToy — the input as a REAL arrangement; the minimum viable structure

ROOM AK follow-up (the user's "turn the artifact into Lean" request, refined through
three turns: "the existence of the input as a real thing, as a real arrangement of
the combined required filters"; and "find the minimum viable structure").

This file does NOT prove the general-grade atom and makes NO P vs NP claim. It:

  1. NAMES THE MINIMUM VIABLE STRUCTURE (Fig 13) — the smallest list of conditions
     under which "YES carries a checkable witness; NO carries nothing inside the
     class" is a REAL arrangement, not a counting artifact. Five conditions MV1-MV5.
  2. INSTANTIATES it with the banked finite model — ExtrapolationToy's toyTarget,
     the four affine machines, and ComposedInstrumentToy's eight honest masks.
  3. PROVES the arrangement is real: the YES witness is exhibited and checked; the
     NO side has no class-internal witness; the violating arrangement lies OUTSIDE
     the universally-certified class.
  4. STATES the collision test as a constraint on ORIGIN, not EXISTENCE (Room AK):
     the substrate forbids where the witness comes from, not that it exists.

FALSIFICATION DISCIPLINE (the user's point): a general-grade atom restricted to a
FAITHFUL finite sub-model must still work, so failure at this minimum, on a model
that carries the proven input-side asymmetry, legitimately excludes the candidate
(modus tollens). Success here certifies only the SHAPE at finite grade — never the
general atom (Fig 9 :60: the witness is the selection, the filter is not).

GRADE: TOY / finite model only. The general lift stays R3 / OWED. No lower bound
against any circuit class is attempted or banked. The kernel is the arbiter.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.defProp false

namespace InputArrangementToy

open UniversalToy
open ExtrapolationToy
open ComposedInstrumentToy

/-! ### 0. The concrete model (banked pieces, carried forward unchanged) -/

/-- The domain: the 7 points of ExtrapolationToy. -/
abbrev Domain := Fin 7

/-- The input: the banked target function. -/
abbrev Target := Domain → Bool

/-- The machine class: the 4 affine generators. -/
abbrev Machine := Fin 4

/-- The cost: the true error of a machine against a target (banked). -/
@[reducible] def cost (c : Target) (j : Machine) : Nat := trueErr c j

/-- The optimum: 2, the banked class optimum. -/
@[reducible] def optimum : Nat := 2

/-- The concrete input: the banked toyTarget. -/
def input : Target := toyTarget

/-- The YES witness: machine 1 attains the optimum (banked opt_attained). -/
def yesWitness : Machine := 1

/-- The NO candidate: machine 0 violates the bound (true error 4 > 2). -/
def noCandidate : Machine := 0

/-- The YES check: cost within the optimum. `@[reducible]` and Bool-valued so
    `decide` sees through it (the reducible / decide lessons). -/
@[reducible] def yesCheck (j : Machine) : Bool := decide (cost input j ≤ optimum)

/-! ### 1. MINIMUM VIABLE STRUCTURE — MV1..MV5, each proved on the concrete model -/

/-- **MV1 — the input is a real object.** There is a concrete target function. -/
theorem mv1_input_exists : ∃ c : Target, c = input := ⟨input, rfl⟩

/-- **MV2 — the YES side carries a checkable witness.** Machine 1 passes the
    YES check; the witness is exhibited, not counted. -/
theorem mv2_yes_witness : yesCheck yesWitness = true := by
  decide

/-- **MV3 — the NO side carries no witness inside the class.** Machine 0 fails
    the YES check; there is no class-internal certificate for it. -/
theorem mv3_no_no_witness : yesCheck noCandidate = false := by
  decide

/-- **MV4 — the optimum is real and tight:** attained by machine 1, and no machine
    beats it (banked opt_lower + opt_attained). -/
theorem mv4_attained : ∃ j : Machine, cost input j = optimum := by
  refine ⟨1, ?_⟩
  decide

theorem mv4_lower : ∀ j : Machine, optimum ≤ cost input j := by
  intro j
  simpa [optimum, cost, input] using (opt_lower j)

/-- **MV5 — the violating arrangement is REAL and outside the certified class.**
    The x=6-only subsample is a concrete object, violates Q, and is not one of the
    eight honest masks — this is the "constraint on origin, not existence" cut. -/
def noArrangement : Target := witnessS

theorem mv5_violates : ¬ Q noArrangement := by
  simpa [noArrangement, violatingObject] using qViolated

theorem mv5_origin_external : ∀ i : Fin 8, noArrangement ≠ honestMask i := by
  intro i
  simpa [noArrangement, violatingObject] using (witnessOutsideClass i)

/-! ### 2. The non-producing verifier (carried) -/

/-- The verifier checks a supplied universal object at one class member; its only
    move is application. It has no operation that BUILDS such an object. -/
@[reducible] def verifierCheckUniversal
    (p : ∀ i : Fin 8, Q (honestMask i)) (i : Fin 8) : Q (honestMask i) := p i

theorem verifierAcceptsUniversal : ∀ i : Fin 8, Q (honestMask i) :=
  verifierCheckUniversal qUniversal

/-! ### 3. CAPSTONE — the minimum viable structure is satisfied by one arrangement -/

/-- One concrete object satisfies every minimum-viable condition and the collision
    constraint together. This is the "real arrangement of the combined filters". -/
def realArrangement :
    (∃ c : Target, c = input) ∧
    yesCheck yesWitness = true ∧
    yesCheck noCandidate = false ∧
    (∃ j : Machine, cost input j = optimum) ∧
    (∀ j : Machine, optimum ≤ cost input j) ∧
    (¬ Q noArrangement) ∧
    (∀ i : Fin 8, noArrangement ≠ honestMask i) := by
  exact ⟨mv1_input_exists, mv2_yes_witness, mv3_no_no_witness,
         mv4_attained, mv4_lower, mv5_violates, mv5_origin_external⟩

/-- The collision test, stated as Room AK's finding: the universal property holds
    across the class, the witness violates it and exists, but its ORIGIN is external.
    The substrate forbids where it comes from, not that it is. -/
theorem collisionConstraintOnOriginNotExistence :
    (∀ i : Fin 8, Q (honestMask i)) ∧
    (∃ arr : Target, ¬ Q arr) ∧
    (∀ i : Fin 8, noArrangement ≠ honestMask i) := by
  exact ⟨qUniversal, ⟨noArrangement, mv5_violates⟩, mv5_origin_external⟩

/-! ### THE AXIOM AUDIT -/

#print axioms InputArrangementToy.mv1_input_exists
#print axioms InputArrangementToy.mv2_yes_witness
#print axioms InputArrangementToy.mv3_no_no_witness
#print axioms InputArrangementToy.mv4_attained
#print axioms InputArrangementToy.mv4_lower
#print axioms InputArrangementToy.mv5_violates
#print axioms InputArrangementToy.mv5_origin_external
#print axioms InputArrangementToy.verifierAcceptsUniversal
#print axioms InputArrangementToy.realArrangement
#print axioms InputArrangementToy.collisionConstraintOnOriginNotExistence

#check InputArrangementToy.realArrangement
#check InputArrangementToy.collisionConstraintOnOriginNotExistence

end InputArrangementToy
