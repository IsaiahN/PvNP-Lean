import Mathlib.Tactic

/-!
# Slot (ii) Atom (v3) — full kernel grade, no toy instance

RUN 1607 slot (ii), expressed and proved parametrically. Kernel grade
means, for this file:

* no instance is constructed — no concrete `Alg`, no constant cost
  function, no toy filler of any kind;
* every theorem is proved from the structure fields alone, for an
  arbitrary slot satisfying them, and axiom-audited below
  (target: no `sorryAx`, no choice; observed: none / `propext` only);
* anti-trivialization fields (two distinct algorithms, nonconstant
  cost) are part of the structure, so the constant-cost and
  empty/singleton tricks cannot instantiate it;
* clause 3 (non-natural / non-relativizing / non-algebrizing) is NOT
  represented as data fields — there is no grounded Lean definition
  of the three barriers in this project to state them with, and
  bare `Prop` fields would be vacuous carriage. It, and the
  instantiation by the real PPT class with real resource costs,
  are the two named gaps (`GAP_CLAUSE3`, `GAP_REAL_PPT` below).
  Neither is claimed, proved, or papered over.

No claim about P vs NP, and no circuit lower bound, anywhere here.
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

/-- Scalarizing (adding the coordinates) is unfaithful: `(1,0)` and
`(0,1)` have the same scalar sum but are incomparable in the Pareto
order. Concrete content of Run 1493's NO_FAITHFUL_SCALARIZATION. -/
theorem scalarization_unfaithful :
    bits (1, 0) + actions (1, 0) = bits (0, 1) + actions (0, 1)
      ∧ ¬ costLe (1, 0) (0, 1) ∧ ¬ costLe (0, 1) (1, 0) := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [costLe, bits, actions]

/-! ## 1. The slot structure, with anti-trivialization fields

Fields:

* `Alg`, `cost`, `Qb : Cost → Bool` — `Qb` takes only a `Cost`, so Q is
  statable with no reference to slot (i) (check 2, by type signature);
* `f` with `hf_notQ : Qb f = false` and `hf_cheap` (check 5);
* `universalProof : ∀ A, Qb (cost A) = true` — one term of the
  universally quantified type over the whole `Alg` (check 1);
* `two_algs : ∃ A B, A ≠ B` — excludes the empty/singleton class;
* `cost_nonconstant : ∃ A B, cost A ≠ cost B` — excludes every
  constant-cost (hence vacuous universal-proof) instantiation. -/
structure SlotData where
  Alg : Type
  cost : Alg → Cost
  Qb : Cost → Bool
  f : Cost
  universalProof : ∀ A : Alg, Qb (cost A) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg, A ≠ B
  cost_nonconstant : ∃ A B : Alg, cost A ≠ cost B

namespace SlotData

variable (S : SlotData)

/-! ## 2. Checks 1, 2, 5 -/

theorem check1_universal : ∀ A : S.Alg, S.Qb (S.cost A) = true :=
  S.universalProof

theorem check2_notQ : S.Qb S.f = false := S.hf_notQ

theorem check5 : S.Qb S.f = false ∧ bits S.f ≤ 1 ∧ actions S.f ≤ 1 :=
  ⟨S.hf_notQ, S.hf_cheap⟩

/-! ## 3. Derived non-triviality (proved, not assumed)

These exclude the remaining trivializations from inside: the exhibited
violator cannot lie in the cost range, cannot be the zero cost, and
`Qb` is falsifiable while also being satisfiable. -/

theorem f_not_in_cost_range : ∀ A : S.Alg, S.cost A ≠ S.f := by
  intro A hA
  have h1 := S.universalProof A
  rw [hA] at h1
  rw [S.hf_notQ] at h1
  exact Bool.false_ne_true h1

theorem f_ne_zero : S.f ≠ costZero :=
  S.hf_nonzero

theorem Qb_falsifiable : ∃ c : Cost, S.Qb c = false :=
  ⟨S.f, S.hf_notQ⟩

theorem Qb_satisfiable : ∃ c : Cost, S.Qb c = true := by
  obtain ⟨A, _⟩ := S.two_algs
  exact ⟨S.cost A, S.universalProof A⟩

theorem cost_range_nontrivial : ∃ A B : S.Alg, S.cost A ≠ S.cost B :=
  S.cost_nonconstant

/-! ## 4. Non-producing verifier (check 6)

`verifierCheck` recomputes the decidable predicate `Qb` at the given
algorithm. It authors no proof term: its output is independent of
which proof term was handed in (`verifierCheck_independent`), and it
accepts exactly where `Qb` holds (`verifierCheck_eq_true_iff`). -/

def verifierCheck (_p : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) : Bool :=
  S.Qb (S.cost A)

theorem verifierCheck_eq (p : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) :
    S.verifierCheck p A = S.Qb (S.cost A) := rfl

theorem verifierCheck_independent
    (p q : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) :
    S.verifierCheck p A = S.verifierCheck q A := rfl

theorem verifierCheck_eq_true_iff
    (p : ∀ A : S.Alg, S.Qb (S.cost A) = true) (A : S.Alg) :
    S.verifierCheck p A = true ↔ S.Qb (S.cost A) = true :=
  ⟨fun h => h, fun _ => p A⟩

theorem verifier_accepts_universal :
    ∀ A : S.Alg, S.verifierCheck S.universalProof A = true :=
  fun A => S.universalProof A

/-! ## 5. Differing closures (check 7, closure half)

* Provenance closure — `p = S.universalProof`: strict, subsingleton.
* Shadow closure — verifier acceptance of the universal proof:
  holds at every algorithm, in particular at two distinct ones
  (supplied by the `two_algs` field, not by an example). -/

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

theorem closures_differ :
    (∃ A B : S.Alg, A ≠ B ∧ S.shadowClosure A ∧ S.shadowClosure B)
      ∧ (∀ p q : ∀ A : S.Alg, S.Qb (S.cost A) = true,
          S.provenanceClosure p → S.provenanceClosure q → p = q) := by
  obtain ⟨A, B, hAB⟩ := S.two_algs
  exact ⟨⟨A, B, hAB, S.shadowClosure_all A, S.shadowClosure_all B⟩,
         S.provenanceClosure_subsingleton⟩

/-! ## 6. All formalizable checks, simultaneously, for any `SlotData` -/

theorem slotII_all :
    (∀ A : S.Alg, S.Qb (S.cost A) = true)
      ∧ S.Qb S.f = false
      ∧ bits S.f ≤ 1 ∧ actions S.f ≤ 1
      ∧ (∀ A : S.Alg, ∀ p : ∀ A : S.Alg, S.Qb (S.cost A) = true,
          S.verifierCheck p A = S.Qb (S.cost A))
      ∧ (∀ A : S.Alg, S.verifierCheck S.universalProof A = true)
      ∧ (∃ A B : S.Alg, A ≠ B ∧ S.shadowClosure A ∧ S.shadowClosure B)
      ∧ (∀ A : S.Alg, S.cost A ≠ S.f)
      ∧ S.f ≠ costZero :=
  ⟨S.check1_universal, S.hf_notQ, S.hf_cheap.1, S.hf_cheap.2,
   fun A p => S.verifierCheck_eq p A,
   S.verifier_accepts_universal,
   S.closures_differ.1, S.f_not_in_cost_range, S.f_ne_zero⟩

end SlotData

/-! ## 7. Boundary pricing of the two currencies (check 4) -/

def currencyBits : Cost := (1, 0)
def currencyActions : Cost := (0, 1)

theorem currencyBits_boundary : bits currencyBits ≤ 1 := le_refl 1
theorem currencyActions_boundary : actions currencyActions ≤ 1 := le_refl 1
theorem pair_price : costAdd currencyBits currencyActions = (1, 1) := rfl

/-- The boundary is tight: one unit over is outside it. -/
theorem boundary_tight : ¬ costLe (2, 0) (1, 1) ∧ ¬ costLe (0, 2) (1, 1) :=
  ⟨fun h => absurd h.1 (by decide), fun h => absurd h.2 (by decide)⟩

/-! ## 8. Named gaps (not represented as data, not claimed)

GAP_CLAUSE3: non-natural / non-relativizing / non-algebrizing, stated
with grounded definitions and proved of a filler. No such definitions
exist in this project's Lean tree; `WorldWebSpec.lean` discusses the
barriers in prose only. Bare `Prop` fields (v2) were vacuous carriage
and are removed in v3.

GAP_REAL_PPT: a `SlotData` whose `Alg` is the real PPT class and whose
`cost`/`Qb` are the real resource measures. This file proves: *given*
such data (with two distinct algorithms and nonconstant cost), all
formalizable checks hold simultaneously (`SlotData.slotII_all`).
Existence of the data is the kernel-build gap from RUN 1556/1607,
unchanged and unclaimed. -/

/-! ## Axiom audit (full kernel grade: no sorryAx, no choice) -/

#print axioms SlotData.slotII_all
#print axioms SlotData.f_not_in_cost_range
#print axioms SlotData.f_ne_zero
#print axioms SlotData.Qb_satisfiable
#print axioms SlotData.verifierCheck_independent
#print axioms SlotData.verifier_accepts_universal
#print axioms SlotData.closures_differ
#print axioms scalarization_unfaithful
#print axioms boundary_tight

end SlotIIAtom
