import Mathlib.Tactic

/-!
# Slot (ii) Atom (v2) — parametric core, toy instance, explicit gaps

RUN 1607 slot (ii). This file *expresses* the seven checks simultaneously
and proves every check that is formalizable over abstract data, for an
arbitrary algorithm type and cost function. It does NOT claim:

* that real PPT algorithms instantiate the toy cost function below, or
* anything about P vs NP, or a circuit lower bound.

Those existences are the named kernel-build gap (`KERNEL_BUILD_GAP` below).
Clause 3 (non-natural / non-relativizing / non-algebrizing) is carried as
required data in `FullSlot`, not discharged by the toy instance.
-/

set_option autoImplicit false

namespace SlotIIAtom

/-! ## 0. Two currencies, kept as a pair (never summed) -/

abbrev Cost := Nat × Nat

def bits (c : Cost) : Nat := c.1
def actions (c : Cost) : Nat := c.2

/-- Composition is per-coordinate; there is no scalar sum anywhere. -/
def costAdd (c d : Cost) : Cost := (c.1 + d.1, c.2 + d.2)
def costZero : Cost := (0, 0)

/-- Pareto order on the pair. -/
def costLe (c d : Cost) : Prop := bits c ≤ bits d ∧ actions c ≤ actions d

theorem costLe_refl (c : Cost) : costLe c c := ⟨le_refl _, le_refl _⟩

/-- Scalarizing (adding the coordinates) is unfaithful: `(1,0)` and `(0,1)`
have the same scalar sum but are incomparable in the Pareto order.
This is the concrete content of Run 1493's NO_FAITHFUL_SCALARIZATION
at the pair `(Nat × Nat)`. -/
theorem scalarization_unfaithful :
    bits (1, 0) + actions (1, 0) = bits (0, 1) + actions (0, 1)
      ∧ ¬ costLe (1, 0) (0, 1) ∧ ¬ costLe (0, 1) (1, 0) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [costLe, bits, actions]

/-! ## 1. The core slot, parametric over any algorithm type -/

/-- The formalizable core of slot (ii), for arbitrary `Alg` and `cost`.

`Qb` takes only a `Cost` — it is statable with no reference to slot (i)
(check 2 is true by this type signature). `universalProof` is one term
of the universally quantified type (check 1). `f` is a fixed exhibited
violator with a cheap violation (check 5: both coordinates ≤ 1). -/
structure CoreSlot where
  Alg : Type
  cost : Alg → Cost
  Qb : Cost → Bool
  f : Cost
  universalProof : ∀ A : Alg, Qb (cost A) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1

namespace CoreSlot

variable (S : CoreSlot)

/-- Check 1, general form: one proof term, arbitrary `Alg`, no enumeration. -/
theorem check1_universal : ∀ A : S.Alg, S.Qb (S.cost A) = true :=
  S.universalProof

/-- Check 2: the violator is not-Q, and `Qb` mentions only `Cost`. -/
theorem check2_notQ : S.Qb S.f = false := S.hf_notQ

/-- Check 5 (cheap half): the exhibited violator costs ≤ 1 per currency. -/
theorem check5_cheap : bits S.f ≤ 1 ∧ actions S.f ≤ 1 := S.hf_cheap

/-- Check 5, packaged. -/
theorem check5 : S.Qb S.f = false ∧ bits S.f ≤ 1 ∧ actions S.f ≤ 1 :=
  ⟨S.hf_notQ, S.hf_cheap⟩

/-! ## 2. Non-producing verifier (check 6)

`verifierCheck` only recomputes the decidable predicate `Qb` at the given
algorithm; it never takes a proof term as output-producing data
(`verifierCheck_independent`: acceptance is proof-term independent).
Non-production is therefore true by construction, not by assertion. -/

def verifierCheck (_p : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) : Bool :=
  S.Qb (S.cost A)

theorem verifierCheck_eq (p : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) :
    S.verifierCheck p A = S.Qb (S.cost A) := rfl

/-- Non-production, formal half: the acceptance bit is independent of
which proof term was handed in — the verifier recomputes the decidable
predicate and authors no proof term. -/
theorem verifierCheck_independent
    (p q : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) :
    S.verifierCheck p A = S.verifierCheck q A := rfl

theorem verifierCheck_eq_true_iff
    (p : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) :
    S.verifierCheck p A = true ↔ S.Qb (S.cost A) = true :=
  ⟨fun h => h, fun _ => p A⟩

/-- The verifier accepts the one universal proof at every algorithm. -/
theorem verifier_accepts_universal :
    ∀ A : S.Alg, S.verifierCheck S.universalProof A = true :=
  fun A => S.universalProof A

/-! ## 3. Differing closures (check 7, closure half)

* Provenance closure: the singleton `{S.universalProof}` — strict,
  subsingleton (any two admitted proofs are equal).
* Shadow closure: the set of algorithms the verifier accepts for the
  universal proof — shown below to be *all* of `S.Alg` (non-strict).

Different carriers, different cardinalities: that is the formal content
of "differing closure" available at this grade. -/

def provenanceClosure (p : ∀ A : S.Alg, S.Qb (S.cost A) = true) : Prop :=
  p = S.universalProof

theorem provenanceClosure_subsingleton :
    ∀ p q : ∀ A : S.Alg, S.Qb (S.cost A) = true,
      S.provenanceClosure p → S.provenanceClosure q → p = q := by
  intro p q hp hq
  rw [hp, hq]

def shadowClosure (A : S.Alg) : Prop :=
  S.verifierCheck S.universalProof A = true

theorem shadowClosure_all : ∀ A : S.Alg, S.shadowClosure A :=
  fun A => S.universalProof A

/-- Differing, concretely: any two distinct algorithms both lie in the
shadow closure, while any two provenance-admitted proofs coincide. -/
theorem closures_differ {A B : S.Alg} (_hAB : A ≠ B) :
    S.shadowClosure A ∧ S.shadowClosure B
      ∧ (∀ p q : ∀ A : S.Alg, S.Qb (S.cost A) = true,
          S.provenanceClosure p → S.provenanceClosure q → p = q) :=
  ⟨S.shadowClosure_all A, S.shadowClosure_all B,
   S.provenanceClosure_subsingleton⟩

end CoreSlot

/-! ## 4. Boundary pricing of the two currencies (check 4) -/

def currencyBits : Cost := (1, 0)
def currencyActions : Cost := (0, 1)

theorem currencyBits_boundary : bits currencyBits ≤ 1 := le_refl 1
theorem currencyActions_boundary : actions currencyActions ≤ 1 := le_refl 1
theorem pair_price : costAdd currencyBits currencyActions = (1, 1) := rfl

/-- The boundary is tight: one unit over is outside it. -/
theorem boundary_tight : ¬ costLe (2, 0) (1, 1) ∧ ¬ costLe (0, 2) (1, 1) := by
  constructor <;> simp [costLe, bits, actions]

/-! ## 5. Clause 3 as required data (not discharged here)

`FullSlot` extends the core with the three barrier-avoidance flags as
*fields a general-grade filler must supply*. No instance of `FullSlot`
is constructed in this file, and the toy below is an instance of
`CoreSlot` only. That gap is intentional and named, not hidden. -/

structure FullSlot extends CoreSlot where
  nonNatural : Prop
  nonRelativizing : Prop
  nonAlgebrizing : Prop
  hNonNatural : nonNatural
  hNonRelativizing : nonRelativizing
  hNonAlgebrizing : nonAlgebrizing

namespace FullSlot

variable (S : FullSlot)

/-- All core checks, for a full slot, in one conjunction. -/
theorem all_core_checks :
    (∀ A : S.Alg, S.Qb (S.cost A) = true)
      ∧ S.Qb S.f = false ∧ bits S.f ≤ 1 ∧ actions S.f ≤ 1
      ∧ (∀ A : S.Alg, S.toCoreSlot.verifierCheck S.universalProof A = true) :=
  ⟨S.check1_universal, S.hf_notQ, S.hf_cheap.1, S.hf_cheap.2,
   S.toCoreSlot.verifier_accepts_universal⟩

/-- Clause 3 is present as data on a `FullSlot` (its truth in the world
is the gap, not a theorem here). -/
theorem barrier_data_present :
    S.nonNatural ∧ S.nonRelativizing ∧ S.nonAlgebrizing :=
  ⟨S.hNonNatural, S.hNonRelativizing, S.hNonAlgebrizing⟩

end FullSlot

/-! ## 6. Toy instance of the core — explicitly TOY grade

`Alg := Nat`, constant zero cost, `Qb` = "both coordinates zero",
`f = (1,1)`. This shows `CoreSlot` is not vacuous as a type. It is a
finite-grade illustration only: it is not a general-grade filler, it
says nothing about real PPT algorithms, and it carries no clause-3 data. -/

def toyCore : CoreSlot where
  Alg := Nat
  cost := fun _ => (0, 0)
  Qb := fun c => c.1 == 0 && c.2 == 0
  f := (1, 1)
  universalProof := fun _ => rfl
  hf_notQ := rfl
  hf_cheap := ⟨le_refl 1, le_refl 1⟩

theorem toy_notQ : toyCore.Qb toyCore.f = false := toyCore.hf_notQ
theorem toy_universal : ∀ A : toyCore.Alg, toyCore.Qb (toyCore.cost A) = true :=
  toyCore.universalProof

/-! ## 7. The named gap

KERNEL_BUILD_GAP: an instance of `FullSlot` whose `Alg`/`cost`/`Qb` are
the real PPT class and its real resource costs, with clause-3 fields
discharged. Everything above is conditional on such data (parametric
theorems) or explicitly toy (`toyCore`). No such instance is claimed. -/

/-! ## Axiom audit -/

#print axioms CoreSlot.check1_universal
#print axioms CoreSlot.verifier_accepts_universal
#print axioms CoreSlot.shadowClosure_all
#print axioms CoreSlot.closures_differ
#print axioms scalarization_unfaithful
#print axioms FullSlot.all_core_checks
#print axioms toyCore

end SlotIIAtom
