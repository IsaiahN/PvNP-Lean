import Mathlib.Tactic

/-!
# InstrumentSchemaToy — ROOM GQ-3 forall-n instrument schema (TOY-SCHEMA)

ONE BUILD at TOY-SCHEMA grade, generalizing the banked Fin-8
`ComposedInstrumentToy` instrument to a forall-n schema. The Fin-8 instance
is CITED, never re-run: this file imports nothing from it and proves its
statements by induction on the parameter, not by a finite `decide` over n.

## FORMALIZATION (named before results; binding parameterization)

- PARAMETER: `n : Nat`, every `n` (including `n = 0`). Domain size
  `domainSize n := n + 2` points, indexed `0, ..., n+1` (so `0` and the last
  point `n+1` are distinct at every `n`).
- SAMPLE CLASS PER n: `Fin (n + 1)`, cardinality `classCard n = n + 1`
  (`classList n := List.finRange (n + 1)`). Member `i` is the `honestMask n i`
  below. This is the kernel-cleanest choice: per-n finite class, list-based
  cardinality (GC-1 precedent; no `Finset`), no `Fin (2^k)` bit-extraction.
- MASKS (objects): `Nat → Bool`, `true` = revealed. Only points `< n + 2`
  are read by the error count.
  - `honestMask n i j := decide (j = 0 ∨ j = n + 1 ∨ j = i.val)` — reveals
    point `0`, the last point, and point `i.val`.
  - `violatorMask n j := decide (j = n + 1)` — reveals ONLY the last point.
- MACHINES / TARGET: `allTrueMachine := fun _ => true` (the target table),
  `allFalseMachine := fun _ => false`. Target = all-true over the domain.
- LEARNER: `learner n M` reads `M 0` once: `true` picks `allTrueMachine`,
  `false` picks `allFalseMachine`.
- ERROR: `err n P := countDisagree P (domainSize n)`, where `countDisagree`
  counts, by recursion on the bound, the points `< bound` where `P` is not
  `true`. `optimum n := err n allTrueMachine` (`= 0`, proved).
- Q PREDICATE PER n: `Qn n M : err n (learner n M) ≤ optimum n` — statable
  without naming the class, exactly the ComposedInstrumentToy shape.
- UNIVERSAL PROPERTY: `qUniversal : ∀ n i, Qn n (honestMask n i)`.
- VIOLATOR: `violatorMask n` with EXACT gap: learner error `n + 2` against
  optimum `0` (`err_learner_violator`, `gap_exact`), and outside the class
  (`witnessOutsideClass`, since it is `false` at `0` where every honest mask
  is `true`).
- VERIFIER SEAT: `verifierCheckUniversal n p i := p i` — applies a SUPPLIED
  universal object `p`; no constructor/authoring operation exists in the
  definition (ComposedInstrumentToy shape). `verifierViolationCheck n` is the
  Bool `decide (optimum n < err n (learner n (violatorMask n)))`: it computes
  the violation and authors no universal object.
- EXACT COSTS (declared encoding, per-coordinate, NEVER summed together):
  - BITS: one bit per mask entry; `bitsPerMask n := domainSize n = n + 2`;
    `bits n := classCard n * bitsPerMask n` (class table)
    `+ bitsPerMask n` (violator mask) `+ bitsPerMask n` (target table).
    Theorem: `bits n = (n + 3) * (n + 2)`.
  - ACTIONS: one `M 0` read for the learner (`actionsLearner n = 1`); one
    point test per domain point for the error count
    (`actionsErr n = countSteps (domainSize n) = n + 2`, `countSteps` recursing
    in lockstep with `countDisagree`); one application per verifier check
    (`actionsPerVerifierCheck n = 1`); checking the whole schema once applies
    the verifier at all `n + 1` class members.
    Theorem: `actions n = 2 * n + 4`.

## GRADE FENCE (G4 shadow, mandatory)

TOY-SCHEMA ONLY. Finite `∀ n` over `Fin (n + 1)` classes is NOT a class
`∀` over all algorithms: schema completeness at toy grade ≠ general atom.
This file fills no general slot (ii); R3 stays OWED. No P = NP / P != NP
claim; no circuit lower bound attempted or banked (route ceiling); two
grades never merged; the kernel is the arbiter. NOT FOUND is never ABSENT.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000
set_option linter.unusedVariables false
set_option linter.defProp false

namespace InstrumentSchemaToy

/-! ### 0. Domain, class, and cost definitions (named before results) -/

def domainSize (n : Nat) : Nat := n + 2

def classList (n : Nat) : List (Fin (n + 1)) := List.finRange (n + 1)

def classCard (n : Nat) : Nat := (classList n).length

def bitsPerMask (n : Nat) : Nat := domainSize n

def bitsClassTable (n : Nat) : Nat := classCard n * bitsPerMask n

/-- BITS(n): class table + violator mask + target table, at 1 bit per mask
entry. Bits are never summed with actions. -/
def bits (n : Nat) : Nat :=
  bitsClassTable n + bitsPerMask n + bitsPerMask n

def countSteps : Nat → Nat
  | 0 => 0
  | k + 1 => countSteps k + 1

def actionsLearner (n : Nat) : Nat := 1

def actionsErr (n : Nat) : Nat := countSteps (domainSize n)

def actionsPerVerifierCheck (n : Nat) : Nat := 1

def actionsUniversal (n : Nat) : Nat :=
  classCard n * actionsPerVerifierCheck n

def actionsViolation (n : Nat) : Nat := actionsLearner n + actionsErr n

/-- ACTIONS(n): one whole-schema check (apply the supplied universal object
at every class member, run the violator learner once, count its error over
the domain). Actions are never summed with bits. -/
def actions (n : Nat) : Nat := actionsUniversal n + actionsViolation n

/-! ### 1. Machines, error count, optimum, learner, Q -/

def allTrueMachine : Nat → Bool := fun _ => true

def allFalseMachine : Nat → Bool := fun _ => false

def countDisagree (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => countDisagree P k + (match P k with | true => 0 | false => 1)

def err (n : Nat) (P : Nat → Bool) : Nat := countDisagree P (domainSize n)

def optimum (n : Nat) : Nat := err n allTrueMachine

def learner (n : Nat) (M : Nat → Bool) : Nat → Bool :=
  match M 0 with
  | true => allTrueMachine
  | false => allFalseMachine

@[reducible] def Qn (n : Nat) (M : Nat → Bool) : Prop :=
  err n (learner n M) ≤ optimum n

/-! ### 2. The honest class and the violator -/

def honestMask (n : Nat) (i : Fin (n + 1)) : Nat → Bool :=
  fun j => decide (j = 0 ∨ j = n + 1 ∨ j = i.val)

def violatorMask (n : Nat) : Nat → Bool :=
  fun j => decide (j = n + 1)

/-! ### 3. Error counts by induction (the ∀n engine) -/

theorem countDisagree_allTrue : ∀ k, countDisagree allTrueMachine k = 0 := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [countDisagree, ih, allTrueMachine]

theorem countDisagree_allFalse : ∀ k, countDisagree allFalseMachine k = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [countDisagree, ih, allFalseMachine]

theorem countSteps_eq : ∀ k, countSteps k = k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [countSteps, ih]

theorem domainSize_eq : ∀ n, domainSize n = n + 2 := fun n => rfl

theorem err_allTrue : ∀ n, err n allTrueMachine = 0 := by
  intro n
  simp [err, countDisagree_allTrue]

theorem err_allFalse : ∀ n, err n allFalseMachine = n + 2 := by
  intro n
  simp [err, domainSize, countDisagree_allFalse]

theorem optimum_eq_zero : ∀ n, optimum n = 0 := by
  intro n
  simp [optimum, err_allTrue]

/-! ### 4. Masks at point 0, learner selection -/

theorem honestMask_zero : ∀ (n : Nat) (i : Fin (n + 1)), honestMask n i 0 = true := by
  intro n i
  rfl

theorem violatorMask_zero : ∀ n, violatorMask n 0 = false := by
  intro n
  rfl

theorem learner_of_true : ∀ (n : Nat) (M : Nat → Bool),
    M 0 = true → learner n M = allTrueMachine := by
  intro n M h
  simp [learner, h]

theorem learner_of_false : ∀ (n : Nat) (M : Nat → Bool),
    M 0 = false → learner n M = allFalseMachine := by
  intro n M h
  simp [learner, h]

theorem err_learner_honest : ∀ (n : Nat) (i : Fin (n + 1)),
    err n (learner n (honestMask n i)) = 0 := by
  intro n i
  rw [learner_of_true n (honestMask n i) (honestMask_zero n i), err_allTrue]

theorem err_learner_violator : ∀ n,
    err n (learner n (violatorMask n)) = n + 2 := by
  intro n
  rw [learner_of_false n (violatorMask n) (violatorMask_zero n), err_allFalse]

/-- **EXACT GAP.** The violator's learner error exceeds the optimum by
exactly `n + 2`, and every honest member's learner error is the optimum. -/
theorem gap_exact : ∀ (n : Nat) (i : Fin (n + 1)),
    err n (learner n (violatorMask n)) = optimum n + (n + 2) ∧
    err n (learner n (honestMask n i)) = optimum n ∧
    err n (learner n (violatorMask n)) -
      err n (learner n (honestMask n i)) = n + 2 := by
  intro n i
  rw [err_learner_violator, optimum_eq_zero, err_learner_honest]
  refine ⟨by simp, by simp, by simp⟩

/-! ### 5. Universal property, violation, outside-class (per n) -/

theorem qUniversal : ∀ (n : Nat) (i : Fin (n + 1)), Qn n (honestMask n i) := by
  intro n i
  show err n (learner n (honestMask n i)) ≤ optimum n
  rw [err_learner_honest, optimum_eq_zero]

theorem qViolated : ∀ n, ¬ Qn n (violatorMask n) := by
  intro n h
  have h' : err n (learner n (violatorMask n)) ≤ optimum n := h
  rw [err_learner_violator, optimum_eq_zero] at h'
  omega

theorem witnessOutsideClass : ∀ (n : Nat) (i : Fin (n + 1)),
    violatorMask n ≠ honestMask n i := by
  intro n i h
  have h0 := congrFun h 0
  rw [violatorMask_zero, honestMask_zero] at h0
  simp at h0

/-! ### 6. Exact costs as theorems -/

theorem classCard_formula : ∀ n, classCard n = n + 1 := by
  intro n
  simp [classCard, classList, List.length_finRange]

theorem bits_formula : ∀ n, bits n = (n + 3) * (n + 2) := by
  intro n
  have hcard : classCard n = n + 1 := classCard_formula n
  unfold bits bitsClassTable bitsPerMask domainSize
  rw [hcard]
  ring

theorem actionsErr_formula : ∀ n, actionsErr n = n + 2 := by
  intro n
  simp [actionsErr, domainSize, countSteps_eq]

theorem actions_formula : ∀ n, actions n = 2 * n + 4 := by
  intro n
  have hcard : classCard n = n + 1 := classCard_formula n
  have herr : actionsErr n = n + 2 := actionsErr_formula n
  unfold actions actionsUniversal actionsViolation actionsLearner
    actionsPerVerifierCheck
  rw [hcard, herr]
  ring

/-! ### 7. The non-producing verifier seat -/

/-- **THE VERIFIER (non-producing).** Applies a supplied universal object at
one class member. Its only move is `p i`; there is no operation in this
definition that builds a universal object. -/
@[reducible] def verifierCheckUniversal (n : Nat)
    (p : ∀ i : Fin (n + 1), Qn n (honestMask n i)) (i : Fin (n + 1)) :
    Qn n (honestMask n i) := p i

theorem verifierCheckUniversal_apply : ∀ (n : Nat)
    (p : ∀ i : Fin (n + 1), Qn n (honestMask n i)) (i : Fin (n + 1)),
    verifierCheckUniversal n p i = p i := fun n p i => rfl

/-- The violation checker: computes the violator's error gap. It authors no
universal object and never references `qUniversal`. -/
def verifierViolationCheck (n : Nat) : Bool :=
  decide (optimum n < err n (learner n (violatorMask n)))

theorem verifierViolationCheck_true : ∀ n, verifierViolationCheck n = true := by
  intro n
  have hlt : optimum n < err n (learner n (violatorMask n)) := by
    rw [optimum_eq_zero, err_learner_violator]
    omega
  simp [verifierViolationCheck, hlt]

theorem verifierAcceptsUniversal : ∀ (n : Nat) (i : Fin (n + 1)),
    Qn n (honestMask n i) :=
  fun n i => verifierCheckUniversal n (qUniversal n) i

/-! ### 8. Capstone: the forall-n instrument schema (TOY-SCHEMA) -/

/-- **THE INSTRUMENT SCHEMA.** For every `n`: the universal property over
the `Fin (n + 1)` honest class, the violator outside it with exact gap
`n + 2` over the optimum, the non-producing verifier, and the exact cost
functions `bits n = (n + 3) * (n + 2)`, `actions n = 2 * n + 4` — all in one
theorem. TOY-SCHEMA grade only (see header G4 shadow). -/
theorem instrumentSchema : ∀ n,
    (∀ i : Fin (n + 1), Qn n (honestMask n i)) ∧
    (¬ Qn n (violatorMask n)) ∧
    (∀ i : Fin (n + 1), violatorMask n ≠ honestMask n i) ∧
    (err n (learner n (violatorMask n)) = optimum n + (n + 2) ∧
      (∀ i : Fin (n + 1), err n (learner n (honestMask n i)) = optimum n)) ∧
    (bits n = (n + 3) * (n + 2) ∧ actions n = 2 * n + 4 ∧
      classCard n = n + 1) ∧
    (∀ (p : ∀ i : Fin (n + 1), Qn n (honestMask n i)) (i : Fin (n + 1)),
      verifierCheckUniversal n p i = p i) ∧
    (verifierViolationCheck n = true) := by
  intro n
  refine ⟨qUniversal n, qViolated n, witnessOutsideClass n, ?_,
    ⟨bits_formula n, actions_formula n, classCard_formula n⟩,
    verifierCheckUniversal_apply n, verifierViolationCheck_true n⟩
  refine ⟨(gap_exact n ⟨0, by omega⟩).1.trans ?_, fun i => ?_⟩
  · rw [optimum_eq_zero]
  · exact (gap_exact n i).2.1

/-- **TOY-SCHEMA MARKER.** The minimal (ii)+(iii) pair at every `n`. Finite
`∀ n` over `Fin (n + 1)` classes ≠ a general class `∀`; no P vs NP claim. -/
theorem toySchemaReceipt : ∀ n,
    (∀ i : Fin (n + 1), Qn n (honestMask n i)) ∧ (¬ Qn n (violatorMask n)) :=
  fun n => ⟨qUniversal n, qViolated n⟩

/-! ### THE AXIOM AUDIT (every declaration audited at the file's bottom) -/

#print axioms domainSize
#print axioms classList
#print axioms classCard
#print axioms bitsPerMask
#print axioms bitsClassTable
#print axioms bits
#print axioms countSteps
#print axioms actionsLearner
#print axioms actionsErr
#print axioms actionsPerVerifierCheck
#print axioms actionsUniversal
#print axioms actionsViolation
#print axioms actions
#print axioms allTrueMachine
#print axioms allFalseMachine
#print axioms countDisagree
#print axioms err
#print axioms optimum
#print axioms learner
#print axioms Qn
#print axioms honestMask
#print axioms violatorMask
#print axioms countDisagree_allTrue
#print axioms countDisagree_allFalse
#print axioms countSteps_eq
#print axioms domainSize_eq
#print axioms err_allTrue
#print axioms err_allFalse
#print axioms optimum_eq_zero
#print axioms honestMask_zero
#print axioms violatorMask_zero
#print axioms learner_of_true
#print axioms learner_of_false
#print axioms err_learner_honest
#print axioms err_learner_violator
#print axioms gap_exact
#print axioms qUniversal
#print axioms qViolated
#print axioms witnessOutsideClass
#print axioms classCard_formula
#print axioms bits_formula
#print axioms actionsErr_formula
#print axioms actions_formula
#print axioms verifierCheckUniversal
#print axioms verifierCheckUniversal_apply
#print axioms verifierViolationCheck
#print axioms verifierViolationCheck_true
#print axioms verifierAcceptsUniversal
#print axioms instrumentSchema
#print axioms toySchemaReceipt

#check @instrumentSchema
#check @qUniversal
#check @qViolated
#check @bits_formula
#check @actions_formula

end InstrumentSchemaToy
