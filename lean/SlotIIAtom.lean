import Mathlib.Tactic
import Mathlib.Computability.PartrecCode

/-!
# Slot (ii) Atom (v4) — full kernel grade, no toy instance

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
* clause 3 (non-natural / non-relativizing / non-algebrizing) is
  ported in §9 as concrete predicates over an oracle-parameterized
  behavior model (BGS 1975 / RR 1997 / AW 2009), with breaking-oracle
  witnesses as data (`BarrierFree`) — not bare `Prop` fields;
* the real-PPT instantiation is reduced in §10 to exhibiting one
  `CodeBarrierSlot` over Mathlib codes (`Nat.Partrec.Code × Nat`).

Remaining named sub-gaps, neither claimed nor papered over:
`GAP_CLAUSE3` at TM-transition grade (behavior functions here, not
transition systems; RR constructivity at TM grade), and
`GAP_REAL_PPT` existence itself (the RUN 1556/1607 kernel-build gap).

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

/-! ## 8. Named gaps

GAP_CLAUSE3 (v3 form): non-natural / non-relativizing / non-algebrizing
had no grounded definitions in this project. v4 §9 ports the three
barriers (Baker–Gill–Solovay 1975; Razborov–Rudich 1997;
Aaronson–Wigderson 2009) as concrete predicates over an
oracle-parameterized machine-behavior model, with breaking-oracle
witnesses as data (`BarrierFree`). Remaining sub-gap at that grade:
behavior functions, not TM transition systems.

GAP_REAL_PPT: a filler over the real PPT class with real resource
costs. v4 §10 reduces it to exhibiting one `CodeBarrierSlot` over
Mathlib codes (`Nat.Partrec.Code × Nat`). That existence is the
kernel-build gap from RUN 1556/1607, unchanged and unclaimed.

This file proves: *given* such data, all checks hold simultaneously
(`SlotData.slotII_all`, `CodeBarrierSlot.code_all`). -/

/-! ## 9. Clause 3 ported: relativization, algebrization, natural proofs

Design choice (stated, per the RR caveat that "natural proof" as a
syntactic property of a proof term was never fully formalized even by
Razborov–Rudich): a proof *technique* here is its oracle-parameterized
behavior — the functions `costO` (Boolean oracle access, BGS) and
`costA` (algebraic oracle access, AW) — not its syntax. A technique
relativizes iff its universal verdict survives every Boolean oracle;
it algebrizes iff it survives every algebraic oracle agreeing with a
Boolean oracle on Boolean-valued points; a property is natural
(RR-shaped) iff it is useful (excludes every algorithm cost —
exactly `universalProof`), large (violators arbitrarily far out), and
constructive (`Qb` is `Bool`-valued, hence decidable — RR
constructivity at TM grade is the remaining sub-gap). Barrier
evasion is carried as concrete breaking-witness data, not `Prop`
fields (v2's vacuous carriage is gone). -/

structure OracleSlot where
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
  costO : (Alg → Bool) → Alg → Cost
  costA : (Alg → Int) → Alg → Cost
  costO_empty : ∀ A, costO (fun _ => false) A = cost A
  costA_bool : ∀ (O : Alg → Bool) A,
    costA (fun a => if O a then (1 : Int) else 0) A = costO O A

/-- The underlying `SlotData` of an oracle slot. -/
def OracleSlot.toSlotData (S : OracleSlot) : SlotData where
  Alg := S.Alg
  cost := S.cost
  Qb := S.Qb
  f := S.f
  universalProof := S.universalProof
  hf_notQ := S.hf_notQ
  hf_cheap := S.hf_cheap
  hf_nonzero := S.hf_nonzero
  two_algs := S.two_algs
  cost_nonconstant := S.cost_nonconstant

/-- AW port: what an algebraic oracle is (agreement on Boolean points). -/
def AlgAgreement {Alg : Type} (O : Alg → Bool) (Atild : Alg → Int) : Prop :=
  ∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = (if O a then (1 : Int) else 0)

namespace OracleSlot

variable (S : OracleSlot)

/-- BGS port: the verdict survives every Boolean oracle. -/
def Relativizes : Prop := ∀ (O : S.Alg → Bool) A, S.Qb (S.costO O A) = true

/-- AW port: the verdict survives every algebraic oracle. -/
def Algebrizes : Prop :=
  ∀ (O : S.Alg → Bool) (Atild : S.Alg → Int), AlgAgreement O Atild →
    ∀ A, S.Qb (S.costA Atild A) = true

theorem not_relativizing_of_break
    (h : ∃ (O : S.Alg → Bool) (A : S.Alg), S.Qb (S.costO O A) = false) :
    ¬ S.Relativizes := by
  obtain ⟨O, A, hA⟩ := h
  intro hRel
  have := hRel O A
  rw [hA] at this
  exact Bool.false_ne_true this

theorem not_algebrizing_of_break
    (h : ∃ (O : S.Alg → Bool) (Atild : S.Alg → Int) (A : S.Alg),
      AlgAgreement O Atild ∧ S.Qb (S.costA Atild A) = false) :
    ¬ S.Algebrizes := by
  obtain ⟨O, Atild, A, hagree, hA⟩ := h
  intro hAlg
  have := hAlg O Atild hagree A
  rw [hA] at this
  exact Bool.false_ne_true this

/-- Bool-embedded algebraic access is Boolean access (AW's asymmetry
base case): a relativizing verdict survives Bool-embedded algebraic
oracles definitionally via `costA_bool`. -/
theorem relativizes_bool_embedded (hRel : S.Relativizes) :
    ∀ (O : S.Alg → Bool) A,
      S.Qb (S.costA (fun a => if O a then (1 : Int) else 0) A) = true := by
  intro O A
  rw [S.costA_bool O A]
  exact hRel O A

end OracleSlot

/-! ## 9b. Natural proofs (RR port) over `SlotData` -/

namespace SlotData

variable (S : SlotData)

/-- RR largeness port: violators occur arbitrarily far out. -/
def Large : Prop :=
  ∀ N : Nat, ∃ c : Cost, bits c ≤ N ∧ actions c ≤ N
    ∧ S.Qb c = false ∧ N ≤ bits c + actions c

/-- RR usefulness is exactly the universal proof; constructivity is
`Qb` being `Bool`-valued. Natural := large ∧ useful. -/
def IsNatural : Prop := S.Large ∧ ∀ A : S.Alg, S.Qb (S.cost A) = true

theorem not_natural_of_bounded_violators
    (h : ∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → S.Qb c = true) :
    ¬ S.IsNatural := by
  obtain ⟨N, hN⟩ := h
  intro hNat
  obtain ⟨c, _hb, _ha, hfalse, hge⟩ := hNat.1 N
  have htrue := hN c hge
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

theorem natural_of_large (hLarge : S.Large) : S.IsNatural :=
  ⟨hLarge, S.universalProof⟩

end SlotData

/-! ## 9c. Barrier-free data: breaking witnesses, not `Prop` fields -/

structure BarrierFree (S : OracleSlot) : Prop where
  breakRel : ∃ (O : S.Alg → Bool) (A : S.Alg), S.Qb (S.costO O A) = false
  breakAlg : ∃ (Atild : S.Alg → Int) (A : S.Alg),
    AlgAgreement (fun _ => false) Atild ∧ S.Qb (S.costA Atild A) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → S.Qb c = true

namespace BarrierFree

variable {S : OracleSlot}

theorem not_relativizing (h : BarrierFree S) : ¬ S.Relativizes :=
  S.not_relativizing_of_break h.breakRel

theorem not_algebrizing (h : BarrierFree S) : ¬ S.Algebrizes := by
  obtain ⟨Atild, A, hagree, hbreak⟩ := h.breakAlg
  exact S.not_algebrizing_of_break ⟨fun _ => false, Atild, A, hagree, hbreak⟩

theorem nonNatural (h : BarrierFree S) : ¬ S.toSlotData.IsNatural :=
  S.toSlotData.not_natural_of_bounded_violators h.boundedViolators

/-- All three barrier evasions, simultaneously, from the witness data. -/
theorem all_three (h : BarrierFree S) : ¬ S.Relativizes ∧ ¬ S.Algebrizes
    ∧ ¬ S.toSlotData.IsNatural :=
  ⟨h.not_relativizing, h.not_algebrizing, h.nonNatural⟩

end BarrierFree

/-! ## 10. GAP_REAL_PPT work: the Nat-code oracle-machine model

Algorithms are Mathlib partial-recursive codes paired with inputs:
`Nat.Partrec.Code × Nat`. A code-machine's cost under oracle access is
its behavior function `oracleCost` (Boolean) / `algCost` (algebraic) —
the same design choice as §9, now over a concrete standard code type
instead of an abstract `Alg`. This is a genuine reduction step and
nothing more: `CodeBarrierSlot` existence below is exactly the open
filler over codes. No instance is constructed; the gap is narrowed
to one named structure, not closed. -/

structure CodeSlot where
  oracleCost : ((Nat.Partrec.Code × Nat) → Bool) → (Nat.Partrec.Code × Nat) → Cost
  algCost : ((Nat.Partrec.Code × Nat) → Int) → (Nat.Partrec.Code × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  universalProofCode : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : Nat.Partrec.Code × Nat, p ≠ q
  cost_nonconstant : ∃ p q : Nat.Partrec.Code × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (Nat.Partrec.Code × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p
      = oracleCost O p

/-- Every code slot is an oracle slot over codes (empty-oracle cost). -/
def CodeSlot.toOracleSlot (C : CodeSlot) : OracleSlot where
  Alg := Nat.Partrec.Code × Nat
  cost := C.oracleCost (fun _ => false)
  Qb := C.Qb
  f := C.f
  universalProof := C.universalProofCode
  hf_notQ := C.hf_notQ
  hf_cheap := C.hf_cheap
  hf_nonzero := C.hf_nonzero
  two_algs := C.two_codes
  cost_nonconstant := C.cost_nonconstant
  costO := C.oracleCost
  costA := C.algCost
  costO_empty := fun _ => rfl
  costA_bool := C.costA_bool

structure CodeBarrierSlot extends CodeSlot where
  breakRel : ∃ (O : (Nat.Partrec.Code × Nat) → Bool) (p : Nat.Partrec.Code × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (Nat.Partrec.Code × Nat) → Int) (p : Nat.Partrec.Code × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0) ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

namespace CodeBarrierSlot

variable (C : CodeBarrierSlot)

/-- The three barrier evasions transfer to the code oracle slot. -/
theorem barrierFree : BarrierFree C.toCodeSlot.toOracleSlot where
  breakRel := C.breakRel
  breakAlg := by
    obtain ⟨Atild, p, hagree, hbreak⟩ := C.breakAlg
    exact ⟨Atild, p, hagree, hbreak⟩
  boundedViolators := C.boundedViolators

/-- Everything at once, over codes: universal verdict at the empty
oracle for every code/input, cheap exhibited violator, and all three
barrier evasions. Existence of a `CodeBarrierSlot` is the remaining
open core of GAP_REAL_PPT — stated, not claimed. -/
theorem code_all :
    (∀ p, C.Qb (C.oracleCost (fun _ => false) p) = true)
      ∧ C.Qb C.f = false ∧ bits C.f ≤ 1 ∧ actions C.f ≤ 1
      ∧ ¬ C.toCodeSlot.toOracleSlot.Relativizes
      ∧ ¬ C.toCodeSlot.toOracleSlot.Algebrizes
      ∧ ¬ C.toCodeSlot.toOracleSlot.toSlotData.IsNatural :=
  ⟨C.universalProofCode, C.hf_notQ, C.hf_cheap.1, C.hf_cheap.2,
   C.barrierFree.not_relativizing, C.barrierFree.not_algebrizing,
   C.barrierFree.nonNatural⟩

end CodeBarrierSlot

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
#print axioms OracleSlot.not_relativizing_of_break
#print axioms OracleSlot.not_algebrizing_of_break
#print axioms OracleSlot.relativizes_bool_embedded
#print axioms SlotData.not_natural_of_bounded_violators
#print axioms BarrierFree.all_three
#print axioms CodeBarrierSlot.code_all

end SlotIIAtom
