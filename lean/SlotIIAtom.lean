import Mathlib.Tactic
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.TuringMachine.ToPartrec
import PaperLib.Computability.CountingComplexity.Oracle

/-!
# Slot (ii) Atom (v4) — full kernel grade, no toy instance

RUN 1607 slot (ii), expressed and proved parametrically. Kernel grade
means, for this file:

* no instance is constructed — no concrete `Alg`, no constant cost
  function, no toy filler of any kind;
* every theorem is proved from the structure fields alone, for an
  arbitrary slot satisfying them, and axiom-audited below (0 `sorryAx`
  everywhere; §§0-10 core theorems: no axioms or `propext` only;
  §§11-13 evaluation/transfer lemmas: the project-standard trio
  `[propext, Classical.choice, Quot.sound]`, inherited from the
  equation lemmas of the fuel-recursive evaluator and the FormalPapers
  TM2 bridge);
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

/-! ## 11. TM-transition grade: fuel-bounded oracle evaluation over codes

`OCode` mirrors Mathlib's `Nat.Partrec.Code` constructors and adds one:
`query`, answered by a Boolean oracle `O : Nat → Bool`. `OEvalnQ` mirrors
`Nat.Partrec.Code.evaln` clause for clause, returning `(output, queries)`
so both currencies are measured by the evaluation itself: fuel bound is
the clock, the second component counts oracle queries. This is
code-transition grade (still not tape-TM grade; that step remains named
below). The transfer lemma: codes with no `query` constructor (the image
of `embed`) evaluate independently of the oracle, so §9's behavior
functions restrict correctly to ordinary machine codes. -/

inductive OCode where
  | zero | succ | left | right | query
  | pair (cf cg : OCode)
  | comp (cf cg : OCode)
  | prec (cf cg : OCode)
  | rfind' (cf : OCode)

namespace OCode

def embed : Nat.Partrec.Code → OCode
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .pair cf cg => .pair (embed cf) (embed cg)
  | .comp cf cg => .comp (embed cf) (embed cg)
  | .prec cf cg => .prec (embed cf) (embed cg)
  | .rfind' cf => .rfind' (embed cf)

end OCode

/-- Fuel-bounded oracle evaluation of an `OCode`, returning the output
and the number of oracle queries made. Mirrors `Nat.Partrec.Code.evaln`. -/
def OEvalnQ (O : Nat → Bool) : Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _ => fun _ => Option.none
  | k + 1, .zero => fun n => do
    guard (n ≤ k)
    return (0, 0)
  | k + 1, .succ => fun n => do
    guard (n ≤ k)
    return (Nat.succ n, 0)
  | k + 1, .left => fun n => do
    guard (n ≤ k)
    return (n.unpair.1, 0)
  | k + 1, .right => fun n => do
    guard (n ≤ k)
    return (n.unpair.2, 0)
  | k + 1, .query => fun n => do
    guard (n ≤ k)
    return (if O n then 1 else 0, 1)
  | k + 1, .pair cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx) ← OEvalnQ O (k + 1) cf n
    let (y, qy) ← OEvalnQ O (k + 1) cg n
    return (Nat.pair x y, qx + qy)
  | k + 1, .comp cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx) ← OEvalnQ O (k + 1) cg n
    let (y, qy) ← OEvalnQ O (k + 1) cf x
    return (y, qx + qy)
  | k + 1, .prec cf cg => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m =>
      m.casesOn (OEvalnQ O (k + 1) cf a) fun y => do
        let (_base, qb) ← OEvalnQ O (k + 1) cf a
        let (i, qi) ← OEvalnQ O k (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← OEvalnQ O (k + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | k + 1, .rfind' cf => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m => do
      let (x, qx) ← OEvalnQ O (k + 1) cf (Nat.pair a m)
      if x = 0 then
        return (m, qx)
      else do
        let (res, qr) ← OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

/-- Transfer lemma: query-free codes (the image of `embed`) evaluate
independently of the oracle. This is the TM-grade restriction of §9:
ordinary codes are the oracle-independent machines. -/
theorem embed_eval_independent :
    ∀ (k : Nat) (c : Nat.Partrec.Code) (n : Nat) (O1 O2 : Nat → Bool),
      OEvalnQ O1 k (OCode.embed c) n = OEvalnQ O2 k (OCode.embed c) n := by
  intro k
  induction k with
  | zero => intro c n O1 O2; simp only [OEvalnQ]
  | succ k ihk =>
    intro c
    induction c with
    | zero => intro n O1 O2; simp only [OEvalnQ, OCode.embed]
    | succ => intro n O1 O2; simp only [OEvalnQ, OCode.embed]
    | left => intro n O1 O2; simp only [OEvalnQ, OCode.embed]
    | right => intro n O1 O2; simp only [OEvalnQ, OCode.embed]
    | pair cf cg ihf ihg =>
      intro n O1 O2
      have hf' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cf) m
          = OEvalnQ O2 (k + 1) (OCode.embed cf) m := fun m => ihf m O1 O2
      have hg' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cg) m
          = OEvalnQ O2 (k + 1) (OCode.embed cg) m := fun m => ihg m O1 O2
      simp only [OCode.embed, OEvalnQ, hf', hg']
    | comp cf cg ihf ihg =>
      intro n O1 O2
      have hf' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cf) m
          = OEvalnQ O2 (k + 1) (OCode.embed cf) m := fun m => ihf m O1 O2
      have hg' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cg) m
          = OEvalnQ O2 (k + 1) (OCode.embed cg) m := fun m => ihg m O1 O2
      simp only [OCode.embed, OEvalnQ, hg', hf']
    | prec cf cg ihf ihg =>
      intro n O1 O2
      have hf' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cf) m
          = OEvalnQ O2 (k + 1) (OCode.embed cf) m := fun m => ihf m O1 O2
      have hg' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cg) m
          = OEvalnQ O2 (k + 1) (OCode.embed cg) m := fun m => ihg m O1 O2
      have hprec := ihk (.prec cf cg)
      simp only [OCode.embed] at hprec
      have hp' : ∀ m, OEvalnQ O1 k (OCode.prec (OCode.embed cf) (OCode.embed cg)) m
          = OEvalnQ O2 k (OCode.prec (OCode.embed cf) (OCode.embed cg)) m :=
        fun m => hprec m O1 O2
      simp only [OCode.embed, OEvalnQ, hf', hg', hp']
    | rfind' cf ihf =>
      intro n O1 O2
      have hf' : ∀ m, OEvalnQ O1 (k + 1) (OCode.embed cf) m
          = OEvalnQ O2 (k + 1) (OCode.embed cf) m := fun m => ihf m O1 O2
      have hrfind := ihk (.rfind' cf)
      simp only [OCode.embed] at hrfind
      have hr' : ∀ m, OEvalnQ O1 k (OCode.rfind' (OCode.embed cf)) m
          = OEvalnQ O2 k (OCode.rfind' (OCode.embed cf)) m :=
        fun m => hrfind m O1 O2
      simp only [OCode.embed, OEvalnQ, hf', hr']

/-- TM-grade cost of a clocked oracle evaluation: (fuel, queries).
Fuel exhaustion is marked by the full fuel on the bits coordinate. -/
def tmCost (O : Nat → Bool) (k : Nat) (c : OCode) (x : Nat) : Cost :=
  match OEvalnQ O k c x with
  | some (_y, q) => (k, q)
  | none => (k, 0)

/-- A machine is clocked at fuel `k` on input `x` under `O` when its
evaluation succeeds within the bound. The clock is a field-level design
choice: no general clocking theorem for oracle machines is claimed. -/
def Clocked (O : Nat → Bool) (c : OCode) (x k : Nat) : Prop :=
  (OEvalnQ O k c x).isSome

theorem clocked_query (O : Nat → Bool) :
    Clocked O .query 0 1 := by
  show (OEvalnQ O 1 .query 0).isSome = true
  rw [OEvalnQ]
  simp

theorem clocked_embed (c : Nat.Partrec.Code) (x k : Nat) (O : Nat → Bool) :
    Clocked O (OCode.embed c) x k ↔ Clocked (fun _ => false) (OCode.embed c) x k := by
  simp [Clocked, embed_eval_independent k c x O (fun _ => false)]

/-! ## 12. GAP_REAL_PPT: necessity theorem and TM-grade restatement

Necessity (proved): any `BarrierFree` slot's algebraic access must
genuinely depend on non-Boolean oracle values. A slot whose algebraic
cost factors through Boolean oracles cannot have a breaking algebraic
witness, so `BarrierFree` is impossible there. This narrows the closure
a filler must live in, without claiming one exists.

Restatement: `TMCodeSlot` is `CodeSlot` with Boolean-oracle costs
computed by `tmCost` from the §11 evaluation, at a fuel field. Its
existence is the remaining open core, stated not claimed. -/

theorem barrierFree_requires_nonfactoring_algebraic_access
    (S : OracleSlot) (h : BarrierFree S) :
    ∃ (Atild : S.Alg → Int) (A : S.Alg),
      AlgAgreement (fun _ => false) Atild ∧ S.Qb (S.costA Atild A) = false
        ∧ S.costA Atild A ≠ S.costO (fun _ => false) A := by
  obtain ⟨Atild, A, hagree, hbreak⟩ := h.breakAlg
  refine ⟨Atild, A, hagree, hbreak, ?_⟩
  intro heq
  rw [heq, S.costO_empty A] at hbreak
  have htrue := S.universalProof A
  rw [hbreak] at htrue
  exact Bool.false_ne_true htrue

structure TMCodeSlot where
  fuel : Nat
  oracleCost : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : OCode × Nat → Bool) (p : OCode × Nat),
    oracleCost O p = tmCost (fun n => O (OCode.query, n)) fuel p.1 p.2
  universalProofTM : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCost O p

/-- Every TM code slot over `OCode` is an oracle slot (the §10
reduction, now with TM-computed Boolean costs at the stated fuel). -/
def TMCodeSlot.toOracleSlot (C : TMCodeSlot) : OracleSlot where
  Alg := OCode × Nat
  cost := C.oracleCost (fun _ => false)
  Qb := C.Qb
  f := C.f
  universalProof := C.universalProofTM
  hf_notQ := C.hf_notQ
  hf_cheap := C.hf_cheap
  hf_nonzero := C.hf_nonzero
  two_algs := C.two_codes
  cost_nonconstant := C.cost_nonconstant
  costO := C.oracleCost
  costA := C.algCost
  costO_empty := fun _ => rfl
  costA_bool := C.costA_bool

structure TMBarrierSlot extends TMCodeSlot where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

namespace TMBarrierSlot

variable (C : TMBarrierSlot)

/-- The §10 package at TM grade: universal verdict over all
code/input pairs at the empty oracle, cheap violator, all three
barrier evasions (transferred through `toOracleSlot`). Existence of
a `TMBarrierSlot` is the remaining open core, stated not claimed. -/
theorem tm_code_all :
    (∀ p, C.Qb (C.oracleCost (fun _ => false) p) = true)
      ∧ C.Qb C.f = false ∧ bits C.f ≤ 1 ∧ actions C.f ≤ 1
      ∧ (∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
          C.Qb (C.oracleCost O p) = false)
      ∧ (∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
          C.Qb (C.algCost Atild p) = false)
      ∧ ¬ C.toTMCodeSlot.toOracleSlot.Relativizes
      ∧ ¬ C.toTMCodeSlot.toOracleSlot.Algebrizes
      ∧ ¬ C.toTMCodeSlot.toOracleSlot.toSlotData.IsNatural := by
  obtain ⟨Atild, p, hagree, hbreak⟩ := C.breakAlg
  have hbf : BarrierFree C.toTMCodeSlot.toOracleSlot := by
    refine ⟨?_, ?_, C.boundedViolators⟩
    · exact C.breakRel
    · exact ⟨Atild, p, hagree, hbreak⟩
  exact ⟨C.universalProofTM, C.hf_notQ, C.hf_cheap.1, C.hf_cheap.2,
         C.breakRel, ⟨Atild, p, hbreak⟩,
         hbf.not_relativizing, hbf.not_algebrizing, hbf.nonNatural⟩

end TMBarrierSlot

/-! ## 13. New pass: further necessity, and the FormalPapers TM2 bridge

Two more necessity results narrowing any filler, then the TM-transition
bridge this pass found in-tree: DeepMind FormalPapers (already a pinned
dependency of this project) defines multi-stack oracle Turing machines
(`Turing.BoolOracleFinTM2`) with polynomial-time oracle classes. A
machine all of whose statements are query-free is oracle-independent at
transition grade: its `step` does not depend on the oracle. This is the
tape-machine analogue of §11's `embed_eval_independent`, now over real
TM2 configurations, and it closes the "no oracle TM model exists in
Lean" part of GAP_CLAUSE3 by import: the model exists in-tree. What
remains at TM grade is exhibit-specific: an RR-constructive checker
machine for a filler property, and the filler itself. -/

namespace SlotData

variable (S : SlotData)

/-- Usefulness is the `universalProof` field, so naturality of a slot
reduces to largeness alone. -/
theorem isNatural_iff_large : S.IsNatural ↔ S.Large :=
  ⟨fun h => h.1, fun h => ⟨h, S.universalProof⟩⟩

end SlotData

namespace BarrierFree

variable {S : OracleSlot}

/-- Necessity: a barrier-free slot's Boolean-oracle cost must genuinely
depend on the oracle. Oracle-independent costs relativize, by
`universalProof` at the empty oracle. -/
theorem requires_oracle_dependent_cost (h : BarrierFree S) :
    ∃ (O : S.Alg → Bool) (A : S.Alg), S.costO O A ≠ S.cost A := by
  obtain ⟨O, A, hfalse⟩ := h.breakRel
  refine ⟨O, A, ?_⟩
  intro heq
  rw [heq] at hfalse
  have htrue := S.universalProof A
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end BarrierFree

/-- Syntactic query-freeness of a FormalPapers oracle-TM statement. -/
def stmtQueryFree {K : Type} {Γ : K → Type} {Λ σ : Type} {kq : K} :
    Turing.OracleTM2.Stmt Γ Λ σ kq → Bool
  | .push _ _ q => stmtQueryFree q
  | .peek _ _ q => stmtQueryFree q
  | .pop _ _ q => stmtQueryFree q
  | .load _ q => stmtQueryFree q
  | .branch _ q₁ q₂ => stmtQueryFree q₁ && stmtQueryFree q₂
  | .goto _ => true
  | .halt => true
  | .query _ _ => false

theorem stepAux_independent_of_queryFree {K : Type} [DecidableEq K]
    {Γ : K → Type} {Λ σ : Type} {kq : K} (qA : Γ kq ≃ Bool) :
    ∀ (s : Turing.OracleTM2.Stmt Γ Λ σ kq), stmtQueryFree s = true →
      ∀ (O1 O2 : List Bool → Bool) (v : σ) (S : ∀ k, List (Γ k)),
        Turing.OracleTM2.stepAux O1 qA s v S
          = Turing.OracleTM2.stepAux O2 qA s v S := by
  intro s
  induction s with
  | push k f q ih =>
    intro h O1 O2 v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [Turing.OracleTM2.stepAux_push]
    exact ih hq O1 O2 v _
  | peek k f q ih =>
    intro h O1 O2 v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [Turing.OracleTM2.stepAux_peek]
    exact ih hq O1 O2 _ _
  | pop k f q ih =>
    intro h O1 O2 v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [Turing.OracleTM2.stepAux_pop]
    exact ih hq O1 O2 _ _
  | load a q ih =>
    intro h O1 O2 v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [Turing.OracleTM2.stepAux_load]
    exact ih hq O1 O2 _ _
  | branch c q₁ q₂ ih₁ ih₂ =>
    intro h O1 O2 v S
    have h12 : stmtQueryFree q₁ = true ∧ stmtQueryFree q₂ = true := by
      simpa [stmtQueryFree] using h
    simp only [Turing.OracleTM2.stepAux_branch]
    cases hc : c v <;> simp [ih₁ h12.1 O1 O2 v S, ih₂ h12.2 O1 O2 v S]
  | goto l =>
    intro _ O1 O2 v S
    simp only [Turing.OracleTM2.stepAux_goto]
  | halt =>
    intro _ O1 O2 v S
    simp only [Turing.OracleTM2.stepAux_halt]
  | query f q ih =>
    intro h
    simp [stmtQueryFree] at h

/-- A FormalPapers oracle machine all of whose statements are
query-free does not query its oracle. -/
def TM2QueryFree (tm : Turing.BoolOracleFinTM2) : Prop :=
  ∀ l, stmtQueryFree (tm.m l) = true

theorem TM2QueryFree.step_independent {tm : Turing.BoolOracleFinTM2}
    (htm : TM2QueryFree tm) (O1 O2 : List Bool → Bool) (cfg : tm.Cfg) :
    tm.step O1 cfg = tm.step O2 cfg := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => rfl
    | some l =>
      simp only [Turing.BoolOracleFinTM2.step_def,
        Turing.OracleTM2.step_some]
      congr 1
      exact stepAux_independent_of_queryFree tm.queryAlpha (tm.m l)
        (htm l) O1 O2 v S

/-- Clocked output at TM2 grade, via FormalPapers' `EvalsToInTime`
budget. This is the TM-grade `Clocked` of §11, over real multi-stack
configurations: RR constructivity for a filler would be a machine
witnessing this predicate for the violator property. -/
def TM2ClockedIn (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (L : List (tm.Γ tm.k₀)) (t : Nat) : Prop :=
  ∃ L' : List (tm.Γ tm.k₁),
    Nonempty (Turing.BoolOracleTM2OutputsInTime O tm L (some L') t)

theorem TM2ClockedIn.mono {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t₁ t₂ : Nat}
    (h : TM2ClockedIn tm O L t₁) (hle : t₁ ≤ t₂) :
    TM2ClockedIn tm O L t₂ := by
  obtain ⟨L', ⟨hO⟩⟩ := h
  exact ⟨L', ⟨hO.mono hle⟩⟩

/-- Query-free TM2 machines are clocked-oracle-independent: clocking at
any budget transfers across oracles with the same output. -/
theorem TM2QueryFree.clockedIn_transfer {tm : Turing.BoolOracleFinTM2}
    (htm : TM2QueryFree tm) (O1 O2 : List Bool → Bool)
    (L : List (tm.Γ tm.k₀)) (t : Nat) :
    TM2ClockedIn tm O1 L t → TM2ClockedIn tm O2 L t := by
  intro h
  obtain ⟨L', ⟨hO⟩⟩ := h
  refine ⟨L', ⟨?_⟩⟩
  have hstep : tm.step O1 = tm.step O2 :=
    funext fun cfg => htm.step_independent O1 O2 cfg
  unfold Turing.BoolOracleTM2OutputsInTime at hO ⊢
  rw [hstep] at hO
  exact hO

/-! ## 14. Second new pass: TM2 query counting, TM constructivity, more bounds

(a) Query counting inside a TM2 statement: `stepAuxQ` mirrors
FormalPapers' `stepAux` clause for clause, additionally counting
`query` nodes executed. Projection theorem: its first component is
exactly their `stepAux`. Query-free statements count zero. This closes
the "actions currency at TM2 grade is behavior-level" residue at
statement grade; whole-machine simulation between §11 `OEvalnQ` and
TM2 `step` (prec/rfind recursion vs goto loops) remains named below.

(b) RR constructivity at code grade: `TMConstructive` asks for an
`OCode` checker with a fuel bound deciding `Qb`. No filler is claimed
to satisfy it; the predicate is the precise obligation a filler must
meet, replacing §9's Bool-valued placeholder.

(c) Two more bounds on any filler: barrier-free slots are not large
(`BarrierFree.not_large`, via `isNatural_iff_large`), and no slot whose
algebraic cost ignores its oracle can be barrier-free. -/

/-- Instrumented statement execution: mirrors `OracleTM2.stepAux`,
counting executed `query` nodes in the second component. -/
def stepAuxQ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} {kq : K}
    (O : List Bool → Bool) (qA : Γ kq ≃ Bool) :
    ∀ (s : Turing.OracleTM2.Stmt Γ Λ σ kq) (v : σ) (S : ∀ k, List (Γ k)),
      Turing.TM2.Cfg Γ Λ σ × Nat
  | .push k f q, v, S =>
      stepAuxQ O qA q v (Function.update S k (f v :: S k))
  | .peek k f q, v, S => stepAuxQ O qA q (f v (S k).head?) S
  | .pop k f q, v, S =>
      stepAuxQ O qA q (f v (S k).head?) (Function.update S k (S k).tail)
  | .load a q, v, S => stepAuxQ O qA q (a v) S
  | .branch c q₁ q₂, v, S =>
      cond (c v) (stepAuxQ O qA q₁ v S) (stepAuxQ O qA q₂ v S)
  | .goto l, v, S => (⟨some (l v), v, S⟩, 0)
  | .halt, v, S => (⟨none, v, S⟩, 0)
  | .query f q, v, S =>
      let (cfg, n) := stepAuxQ O qA q (f v (O ((S kq).map qA))) S
      (cfg, n + 1)

theorem stepAuxQ_fst {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {kq : K} (qA : Γ kq ≃ Bool) :
    ∀ (s : Turing.OracleTM2.Stmt Γ Λ σ kq) (O : List Bool → Bool) (v : σ)
      (S : ∀ k, List (Γ k)),
      (stepAuxQ O qA s v S).1 = Turing.OracleTM2.stepAux O qA s v S := by
  intro s
  induction s with
  | push k f q ih =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_push, ih]
  | peek k f q ih =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_peek, ih]
  | pop k f q ih =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_pop, ih]
  | load a q ih =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_load, ih]
  | branch c q₁ q₂ ih₁ ih₂ =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_branch]
    cases hc : c v <;> simp [hc, ih₁, ih₂]
  | goto l =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_goto]
  | halt =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_halt]
  | query f q ih =>
    intro O v S
    simp only [stepAuxQ, Turing.OracleTM2.stepAux_query, ih]

theorem stepAuxQ_count_zero_of_queryFree {K : Type} [DecidableEq K]
    {Γ : K → Type} {Λ σ : Type} {kq : K} (qA : Γ kq ≃ Bool) :
    ∀ (s : Turing.OracleTM2.Stmt Γ Λ σ kq), stmtQueryFree s = true →
      ∀ (O : List Bool → Bool) (v : σ) (S : ∀ k, List (Γ k)),
        (stepAuxQ O qA s v S).2 = 0 := by
  intro s
  induction s with
  | push k f q ih =>
    intro h O v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [stepAuxQ]
    exact ih hq O v _
  | peek k f q ih =>
    intro h O v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [stepAuxQ]
    exact ih hq O _ _
  | pop k f q ih =>
    intro h O v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [stepAuxQ]
    exact ih hq O _ _
  | load a q ih =>
    intro h O v S
    have hq : stmtQueryFree q = true := by simpa [stmtQueryFree] using h
    simp only [stepAuxQ]
    exact ih hq O _ _
  | branch c q₁ q₂ ih₁ ih₂ =>
    intro h O v S
    have h12 : stmtQueryFree q₁ = true ∧ stmtQueryFree q₂ = true := by
      simpa [stmtQueryFree] using h
    simp only [stepAuxQ]
    cases hc : c v <;> simp [hc, ih₁ h12.1 O v S, ih₂ h12.2 O v S]
  | goto l =>
    intro _ O v S
    simp only [stepAuxQ]
  | halt =>
    intro _ O v S
    simp only [stepAuxQ]
  | query f q ih =>
    intro h
    simp [stmtQueryFree] at h

/-- One TM2 machine step with query count, via `stepAuxQ`. -/
def tmStepQ (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (cfg : tm.Cfg) : Option (tm.Cfg × Nat) :=
  match cfg with
  | ⟨none, _, _⟩ => none
  | ⟨some l, v, S⟩ => some (stepAuxQ O tm.queryAlpha (tm.m l) v S)

theorem tmStepQ_fst (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (cfg : tm.Cfg) :
    (tmStepQ tm O cfg).map Prod.fst = tm.step O cfg := by
  cases cfg with
  | mk l v S =>
    cases l with
    | none => rfl
    | some l =>
      simp only [tmStepQ, Turing.BoolOracleFinTM2.step_def,
        Turing.OracleTM2.step_some, Option.map_some, stepAuxQ_fst]

/-- RR constructivity at code grade (§11 evaluator): an `OCode` checker
with a fuel bound deciding `Qb` on every cost. The obligation a filler
must meet; no instance is claimed. -/
def TMConstructive (S : SlotData) : Prop :=
  ∃ (chk : OCode) (bound : Cost → Nat), ∀ c : Cost, ∃ (out q : Nat),
    OEvalnQ (fun _ => false) (bound c) chk (Nat.pair c.1 c.2) = some (out, q)
      ∧ (out = 0 ↔ S.Qb c = true)

namespace SlotData

variable (S : SlotData)

/-- TM-grade naturality: largeness + TM constructivity + usefulness. -/
def IsNaturalTM : Prop :=
  S.Large ∧ TMConstructive S ∧ ∀ A : S.Alg, S.Qb (S.cost A) = true

theorem IsNaturalTM.isNatural (h : S.IsNaturalTM) : S.IsNatural :=
  ⟨h.1, h.2.2⟩

theorem not_isNaturalTM_of_not_large (h : ¬ S.Large) : ¬ S.IsNaturalTM :=
  fun hTM => h hTM.1

end SlotData

namespace BarrierFree

variable {S : OracleSlot}

/-- Bound: a barrier-free slot's violator property is not large. -/
theorem not_large (h : BarrierFree S) : ¬ S.toSlotData.Large := by
  intro hLarge
  exact h.nonNatural (S.toSlotData.isNatural_iff_large.mpr hLarge)

/-- Impossibility bound: no barrier-free slot has oracle-independent
algebraic cost. Any filler must query its algebraic oracle essentially. -/
theorem not_barrierFree_of_algCost_oracle_independent
    (hindep : ∀ (Atild : S.Alg → Int) (A : S.Alg),
      S.costA Atild A = S.costA (fun _ => 0) A) :
    ¬ BarrierFree S := by
  intro h
  obtain ⟨Atild, A, _hagree, hbreak⟩ := h.breakAlg
  rw [hindep Atild A] at hbreak
  have hemp : (fun a : S.Alg => if (fun _ => false) a then (1 : Int) else 0)
      = (fun _ : S.Alg => (0 : Int)) := funext fun (a : S.Alg) => rfl
  have hbool := S.costA_bool (fun _ => false) A
  rw [hemp] at hbool
  rw [hbool, S.costO_empty A] at hbreak
  have htrue := S.universalProof A
  rw [hbreak] at htrue
  exact Bool.false_ne_true htrue

end BarrierFree

/-! ## 15. Query-free `OCode`s in general (extends §11 embed lemma)

§11 proved oracle independence for codes in the image of
`Nat.Partrec.Code.embed`. Here the predicate is intrinsic: an `OCode`
is query-free iff it has no `query` constructor. Independence then
holds for *every* query-free `OCode`, and embed codes are query-free
as a corollary. This is the common interface both TM-grade models
satisfy (§11 code evaluation here, §13 TM2 statements there):
query-free machines are oracle-independent. A simulation theorem
identifying the two evaluations themselves (prec/rfind recursion vs
TM2 goto loops) remains open and is not claimed. Axiom note: Mathlib's
own `Nat.Partrec.Code.evaln_bound` audits at the same standard trio, so
§§11-15 evaluator lemmas inherit that grade from the equation lemmas,
verified this pass. -/

/-- Intrinsic query-freeness of an `OCode`. -/
def OCode.queryFree : OCode → Bool
  | .zero => true
  | .succ => true
  | .left => true
  | .right => true
  | .query => false
  | .pair cf cg => cf.queryFree && cg.queryFree
  | .comp cf cg => cf.queryFree && cg.queryFree
  | .prec cf cg => cf.queryFree && cg.queryFree
  | .rfind' cf => cf.queryFree

theorem OCode.queryFree_embed (c : Nat.Partrec.Code) :
    (OCode.embed c).queryFree = true := by
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair cf cg ihf ihg => simp [OCode.queryFree, OCode.embed, ihf, ihg]
  | comp cf cg ihf ihg => simp [OCode.queryFree, OCode.embed, ihf, ihg]
  | prec cf cg ihf ihg => simp [OCode.queryFree, OCode.embed, ihf, ihg]
  | rfind' cf ihf => simp [OCode.queryFree, OCode.embed, ihf]

theorem queryFree_eval_independent :
    ∀ (k : Nat) (s : OCode), s.queryFree = true →
      ∀ (n : Nat) (O1 O2 : Nat → Bool),
        OEvalnQ O1 k s n = OEvalnQ O2 k s n := by
  intro k
  induction k with
  | zero => intro s _ n O1 O2; simp only [OEvalnQ]
  | succ k ihk =>
    intro s
    induction s with
    | zero => intro _ n O1 O2; simp only [OEvalnQ]
    | succ => intro _ n O1 O2; simp only [OEvalnQ]
    | left => intro _ n O1 O2; simp only [OEvalnQ]
    | right => intro _ n O1 O2; simp only [OEvalnQ]
    | query =>
      intro h
      simp [OCode.queryFree] at h
    | pair cf cg ihf ihg =>
      intro h n O1 O2
      have h12 : cf.queryFree = true ∧ cg.queryFree = true := by
        simpa [OCode.queryFree] using h
      have hf' : ∀ m, OEvalnQ O1 (k + 1) cf m = OEvalnQ O2 (k + 1) cf m :=
        fun m => ihf h12.1 m O1 O2
      have hg' : ∀ m, OEvalnQ O1 (k + 1) cg m = OEvalnQ O2 (k + 1) cg m :=
        fun m => ihg h12.2 m O1 O2
      simp only [OEvalnQ, hf', hg']
    | comp cf cg ihf ihg =>
      intro h n O1 O2
      have h12 : cf.queryFree = true ∧ cg.queryFree = true := by
        simpa [OCode.queryFree] using h
      have hf' : ∀ m, OEvalnQ O1 (k + 1) cf m = OEvalnQ O2 (k + 1) cf m :=
        fun m => ihf h12.1 m O1 O2
      have hg' : ∀ m, OEvalnQ O1 (k + 1) cg m = OEvalnQ O2 (k + 1) cg m :=
        fun m => ihg h12.2 m O1 O2
      simp only [OEvalnQ, hg', hf']
    | prec cf cg ihf ihg =>
      intro h n O1 O2
      have h12 : cf.queryFree = true ∧ cg.queryFree = true := by
        simpa [OCode.queryFree] using h
      have hf' : ∀ m, OEvalnQ O1 (k + 1) cf m = OEvalnQ O2 (k + 1) cf m :=
        fun m => ihf h12.1 m O1 O2
      have hg' : ∀ m, OEvalnQ O1 (k + 1) cg m = OEvalnQ O2 (k + 1) cg m :=
        fun m => ihg h12.2 m O1 O2
      have hp' : ∀ m, OEvalnQ O1 k (.prec cf cg) m
          = OEvalnQ O2 k (.prec cf cg) m :=
        fun m => ihk (.prec cf cg) (by simpa [OCode.queryFree] using h) m O1 O2
      simp only [OEvalnQ, hf', hg', hp']
    | rfind' cf ihf =>
      intro h n O1 O2
      have hf : cf.queryFree = true := by simpa [OCode.queryFree] using h
      have hf' : ∀ m, OEvalnQ O1 (k + 1) cf m = OEvalnQ O2 (k + 1) cf m :=
        fun m => ihf hf m O1 O2
      have hr' : ∀ m, OEvalnQ O1 k (.rfind' cf) m
          = OEvalnQ O2 k (.rfind' cf) m :=
        fun m => ihk (.rfind' cf) (by simpa [OCode.queryFree] using h) m O1 O2
      simp only [OEvalnQ, hf', hr']

/-! ## 16. Simulation half-bridge: §11 evaluator agrees with Mathlib's

For embed codes, `OEvalnQ` projected to values is exactly Mathlib's
`Nat.Partrec.Code.evaln`. This identifies the §11 code evaluator with
the standard one on the nose (half of the §11-vs-TM2 simulation
equivalence; the TM2 half is §13's `tmStepQ_fst` projection to the real
`step`). Corollary: a Mathlib code checking `Qb` within a fuel bound
yields `TMConstructive` (`TMConstructive.of_code`), so constructivity
at TM grade reduces to exhibiting such a code for a filler. -/

/-- Fuel monotonicity contrapositive for `evaln` failure, via Mathlib's
`evaln_mono`: failure at fuel `k+1` implies failure at fuel `k`. -/
theorem evaln_none_of_succ_none {k : Nat} {c : Nat.Partrec.Code} {n : Nat}
    (h : Nat.Partrec.Code.evaln (k + 1) c n = none) :
    Nat.Partrec.Code.evaln k c n = none := by
  by_cases hc : Nat.Partrec.Code.evaln k c n = none
  · exact hc
  · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists.mp hc
    have hmemk : x ∈ Nat.Partrec.Code.evaln k c n := Option.mem_def.mpr hx.symm
    have hmem := Nat.Partrec.Code.evaln_mono (Nat.le_succ k) hmemk
    rw [h] at hmem
    exact (Option.not_mem_none x hmem).elim

/-- Auxiliary: Mathlib `evaln` primitive recursion propagates failure
of the base code at every recursion depth. -/
theorem evaln_prec_none_of_cf_none :
    ∀ (k : Nat) (cf cg : Nat.Partrec.Code) (a y : Nat),
      Nat.Partrec.Code.evaln k cf a = none →
        Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a y) = none := by
  intro k
  induction k with
  | zero => intro cf cg a y _; simp [Nat.Partrec.Code.evaln]
  | succ k ihk =>
    intro cf cg a y hcf
    cases y with
    | zero => simp [Nat.Partrec.Code.evaln, hcf]
    | succ y =>
      have ih := ihk cf cg a y (evaln_none_of_succ_none hcf)
      simp [Nat.Partrec.Code.evaln, ih]

theorem embed_evalnQ_fst_eq_evaln :
    ∀ (k : Nat) (c : Nat.Partrec.Code) (n : Nat) (O : Nat → Bool),
      (OEvalnQ O k (OCode.embed c) n).map Prod.fst
        = Nat.Partrec.Code.evaln k c n := by
  intro k
  induction k with
  | zero => intro c n O; simp only [OEvalnQ, Nat.Partrec.Code.evaln, Option.map_none]
  | succ k ihk =>
    intro c
    induction c with
    | zero => intro n O; simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln]
    | succ => intro n O; simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln]
    | left => intro n O; simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln]
    | right => intro n O; simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln]
    | pair cf cg ihf ihg =>
      intro n O
      have hf' := ihf n O
      have hg' := ihg n O
      cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) n with
      | none =>
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf n = none := by
          rw [← hf', hcf]; rfl
        simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hcf, h1] <;>
          cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf n = some x := by
          rw [← hf', hcf]; rfl
        cases hcg : OEvalnQ O (k + 1) (OCode.embed cg) n with
        | none =>
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg n = none := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2] <;>
            cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg n = some y := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2]
    | comp cf cg ihf ihg =>
      intro n O
      have hg' := ihg n O
      cases hcg : OEvalnQ O (k + 1) (OCode.embed cg) n with
      | none =>
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg n = none := by
          rw [← hg', hcg]; rfl
        simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hcg, h2]
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg n = some x := by
          rw [← hg', hcg]; rfl
        have hf' := ihf x O
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) x with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf x = none := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf x = some y := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
    | prec cf cg ihf ihg =>
      intro n O
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) a with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf a = none := by
            have hf' := ihf a O
            rw [← hf', hcf]; rfl
          have hprec_none := evaln_prec_none_of_cf_none (k + 1) cf cg a m h1
          cases m with
          | zero => simp [hcf, h1, hprec_none]
          | succ y =>
            have h1k : Nat.Partrec.Code.evaln k cf a = none :=
              evaln_none_of_succ_none h1
            have hprec_none_k := evaln_prec_none_of_cf_none k cf cg a y h1k
            simp [hcf, h1, hprec_none_k]
        | some p =>
          obtain ⟨base, qb⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf a = some base := by
            have hf' := ihf a O
            rw [← hf', hcf]; rfl
          cases m with
          | zero => simp [hcf, h1]
          | succ y =>
            have hp' := ihk (.prec cf cg) (Nat.pair a y) O
            cases hprec : OEvalnQ O k (OCode.embed (.prec cf cg)) (Nat.pair a y) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a y)
                  = none := by rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ O k ((OCode.embed cf).prec (OCode.embed cg))
                  (Nat.pair a y) = none := hprec
              simp [hcf, hprec', h1, h2]
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have h2 : Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a y)
                  = some i := by rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ O k ((OCode.embed cf).prec (OCode.embed cg))
                  (Nat.pair a y) = some (i, qi) := hprec
              have hg' := ihg (Nat.pair a (Nat.pair y i)) O
              cases hcg : OEvalnQ O (k + 1) (OCode.embed cg)
                  (Nat.pair a (Nat.pair y i)) with
              | none =>
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg
                    (Nat.pair a (Nat.pair y i)) = none := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg
                    (Nat.pair a (Nat.pair y i)) = some z := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
    | rfind' cf ihf =>
      intro n O
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.embed, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        have hf' := ihf (Nat.pair a m) O
        cases hcf : OEvalnQ O (k + 1) (OCode.embed cf) (Nat.pair a m) with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf (Nat.pair a m) = none := by
            rw [← hf', hcf]; rfl
          simp [hcf, h1]
        | some p =>
          obtain ⟨x, qx⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf (Nat.pair a m) = some x := by
            rw [← hf', hcf]; rfl
          cases x with
          | zero => simp [hcf, h1]
          | succ x' =>
            have hr' := ihk (.rfind' cf) (Nat.pair a (m + 1)) O
            cases hrec : OEvalnQ O k (OCode.embed (.rfind' cf)) (Nat.pair a (m + 1)) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf) (Nat.pair a (m + 1))
                  = none := by rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ O k ((OCode.embed cf).rfind')
                  (Nat.pair a (m + 1)) = none := hrec
              simp [hcf, hrec', h1, h2]
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf) (Nat.pair a (m + 1))
                  = some res := by rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ O k ((OCode.embed cf).rfind')
                  (Nat.pair a (m + 1)) = some (res, qr) := hrec
              simp [hcf, hrec', h1, h2]

theorem TMConstructive.of_code (S : SlotData) (chk : Nat.Partrec.Code)
    (bound : Cost → Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (bound c) chk (Nat.pair c.1 c.2) = some out
        ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructive S := by
  refine ⟨OCode.embed chk, bound, fun c => ?_⟩
  obtain ⟨out, hout, hiff⟩ := h c
  have hagree := embed_evalnQ_fst_eq_evaln (bound c) chk
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [hout] at hagree
  obtain ⟨⟨out', q⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  simp only [Prod.fst] at hout'
  subst hout'
  exact ⟨out', q, hq, hiff⟩

namespace BarrierFree

variable {S : OracleSlot}

/-- The full necessity package for any filler, in one conjunction:
not relativizing, not algebrizing, not natural, not large, genuinely
oracle-dependent Boolean cost, genuinely non-factoring algebraic cost. -/
theorem summary (h : BarrierFree S) :
    ¬ S.Relativizes ∧ ¬ S.Algebrizes ∧ ¬ S.toSlotData.IsNatural
      ∧ ¬ S.toSlotData.Large
      ∧ (∃ (O : S.Alg → Bool) (A : S.Alg), S.costO O A ≠ S.cost A)
      ∧ (∃ (Atild : S.Alg → Int) (A : S.Alg),
          AlgAgreement (fun _ => false) Atild
            ∧ S.costA Atild A ≠ S.costO (fun _ => false) A) := by
  obtain ⟨Atild, A, hagree, _hbreak, hne⟩ :=
    barrierFree_requires_nonfactoring_algebraic_access S h
  exact ⟨h.not_relativizing, h.not_algebrizing, h.nonNatural, h.not_large,
    h.requires_oracle_dependent_cost, ⟨Atild, A, hagree, hne⟩⟩

end BarrierFree

/-! ## 17. Simulation half-bridge and constructivity from `eval`

Erasure: query-free `OCode`s are exactly the codes with a Mathlib
`Nat.Partrec.Code` reading (erase the dead `query` constructor), and
§11 evaluation at the empty oracle agrees with Mathlib `evaln` on
*every* query-free `OCode`, not only the embed image. Together with
§13/§14 this leaves one simulation step open: TM2-side compilation
(prec/rfind recursion vs goto loops over finite alphabets).

Constructivity bridge: a Mathlib code computing `Qb` via `eval`
terminates at some fuel per input (`evaln_complete`); choice of bounds
gives `TMConstructive` through `TMConstructive.of_code`. Axioms for
§17 evaluator lemmas are the standard trio, as in §16. -/

/-- Erase `query` (to constant zero, unreachable under query-freeness)
and read an `OCode` as a Mathlib code. -/
def OCode.erase : OCode → Nat.Partrec.Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .query => .zero
  | .pair cf cg => .pair cf.erase cg.erase
  | .comp cf cg => .comp cf.erase cg.erase
  | .prec cf cg => .prec cf.erase cg.erase
  | .rfind' cf => .rfind' cf.erase

theorem queryFree_evalnQ_fst_eq_evaln_erase :
    ∀ (k : Nat) (s : OCode), s.queryFree = true → ∀ (n : Nat),
      (OEvalnQ (fun _ => false) k s n).map Prod.fst
        = Nat.Partrec.Code.evaln k s.erase n := by
  intro k
  induction k with
  | zero => intro s _ n; simp only [OEvalnQ, Nat.Partrec.Code.evaln, Option.map_none]
  | succ k ihk =>
    intro s
    induction s with
    | zero => intro _ n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | succ => intro _ n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | left => intro _ n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | right => intro _ n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | query =>
      intro h
      simp [OCode.queryFree] at h
    | pair cf cg ihf ihg =>
      intro h n
      have h12 : cf.queryFree = true ∧ cg.queryFree = true := by
        simpa [OCode.queryFree] using h
      have hf' := ihf h12.1 n
      have hg' := ihg h12.2 n
      cases hcf : OEvalnQ (fun _ => false) (k + 1) cf n with
      | none =>
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase n = none := by
          rw [← hf', hcf]; rfl
        simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, h1] <;>
          cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase n = some x := by
          rw [← hf', hcf]; rfl
        cases hcg : OEvalnQ (fun _ => false) (k + 1) cg n with
        | none =>
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = none := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2] <;>
            cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = some y := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2]
    | comp cf cg ihf ihg =>
      intro h n
      have h12 : cf.queryFree = true ∧ cg.queryFree = true := by
        simpa [OCode.queryFree] using h
      have hg' := ihg h12.2 n
      cases hcg : OEvalnQ (fun _ => false) (k + 1) cg n with
      | none =>
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = none := by
          rw [← hg', hcg]; rfl
        simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, h2]
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = some x := by
          rw [← hg', hcg]; rfl
        have hf' := ihf h12.1 x
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf x with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase x = none := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase x = some y := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
    | prec cf cg ihf ihg =>
      intro h n
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        have h12 : cf.queryFree = true ∧ cg.queryFree = true := by
          simpa [OCode.queryFree] using h
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf a with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase a = none := by
            have hf' := ihf h12.1 a
            rw [← hf', hcf]; rfl
          have hprec_none := evaln_prec_none_of_cf_none (k + 1) cf.erase cg.erase a m h1
          cases m with
          | zero => simp [hcf, h1, hprec_none]
          | succ y =>
            have h1k : Nat.Partrec.Code.evaln k cf.erase a = none :=
              evaln_none_of_succ_none h1
            have hprec_none_k := evaln_prec_none_of_cf_none k cf.erase cg.erase a y h1k
            simp [hcf, h1, hprec_none_k]
        | some p =>
          obtain ⟨base, qb⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase a = some base := by
            have hf' := ihf h12.1 a
            rw [← hf', hcf]; rfl
          cases m with
          | zero => simp [hcf, h1]
          | succ y =>
            have hp' := ihk (.prec cf cg) (by simpa [OCode.queryFree] using h)
              (Nat.pair a y)
            cases hprec : OEvalnQ (fun _ => false) k (.prec cf cg) (Nat.pair a y) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.prec cf.erase cg.erase) (Nat.pair a y)
                  = none := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.prec cf cg)) (Nat.pair a y) = none
                rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ (fun _ => false) k (.prec cf cg)
                  (Nat.pair a y) = none := hprec
              simp [hcf, hprec', h1, h2]
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have h2 : Nat.Partrec.Code.evaln k (.prec cf.erase cg.erase) (Nat.pair a y)
                  = some i := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.prec cf cg)) (Nat.pair a y) = some i
                rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ (fun _ => false) k (.prec cf cg)
                  (Nat.pair a y) = some (i, qi) := hprec
              have hg' := ihg h12.2 (Nat.pair a (Nat.pair y i))
              cases hcg : OEvalnQ (fun _ => false) (k + 1) cg
                  (Nat.pair a (Nat.pair y i)) with
              | none =>
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg.erase
                    (Nat.pair a (Nat.pair y i)) = none := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg.erase
                    (Nat.pair a (Nat.pair y i)) = some z := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
    | rfind' cf ihf =>
      intro h n
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        have hf' := ihf (by simpa [OCode.queryFree] using h) (Nat.pair a m)
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf (Nat.pair a m) with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase (Nat.pair a m) = none := by
            rw [← hf', hcf]; rfl
          simp [hcf, h1]
        | some p =>
          obtain ⟨x, qx⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase (Nat.pair a m) = some x := by
            rw [← hf', hcf]; rfl
          cases x with
          | zero => simp [hcf, h1]
          | succ x' =>
            have hr' := ihk (.rfind' cf) (by simpa [OCode.queryFree] using h)
              (Nat.pair a (m + 1))
            cases hrec : OEvalnQ (fun _ => false) k (.rfind' cf) (Nat.pair a (m + 1)) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf.erase) (Nat.pair a (m + 1))
                  = none := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.rfind' cf)) (Nat.pair a (m + 1)) = none
                rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ (fun _ => false) k (.rfind' cf)
                  (Nat.pair a (m + 1)) = none := hrec
              simp [hcf, hrec', h1, h2]
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf.erase) (Nat.pair a (m + 1))
                  = some res := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.rfind' cf)) (Nat.pair a (m + 1)) = some res
                rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ (fun _ => false) k (.rfind' cf)
                  (Nat.pair a (m + 1)) = some (res, qr) := hrec
              simp [hcf, hrec', h1, h2]

/-- Constructivity from a Mathlib `eval` checker: per-input termination
(`evaln_complete`) plus choice of bounds gives `TMConstructive` through
`TMConstructive.of_code`. -/
theorem TMConstructive.of_eval_code (S : SlotData) (chk : Nat.Partrec.Code)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.eval chk (Nat.pair c.1 c.2) = Part.some out
        ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructive S := by
  have hex : ∀ c : Cost, ∃ (k out : Nat),
      Nat.Partrec.Code.evaln k chk (Nat.pair c.1 c.2) = some out
        ∧ (out = 0 ↔ S.Qb c = true) := by
    intro c
    obtain ⟨out, hout, hiff⟩ := h c
    have hmem : out ∈ Nat.Partrec.Code.eval chk (Nat.pair c.1 c.2) := by
      rw [hout]
      exact Part.mem_some out
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact ⟨k, out, Option.mem_def.mp hk, hiff⟩
  choose bound outf hb using hex
  exact TMConstructive.of_code S chk bound (fun c => ⟨outf c, hb c⟩)

namespace BarrierFree

variable {S : OracleSlot}

/-- Impossibility bound: a slot whose algebraic cost factors through
Boolean oracles cannot be barrier-free. -/
theorem not_of_alg_factorization
    (hfac : ∀ (O : S.Alg → Bool) (Atild : S.Alg → Int) (A : S.Alg),
      AlgAgreement O Atild → S.costA Atild A = S.costO O A) :
    ¬ BarrierFree S := by
  intro h
  obtain ⟨Atild, A, hagree, _hbreak, hne⟩ :=
    barrierFree_requires_nonfactoring_algebraic_access S h
  exact hne (hfac (fun _ => false) Atild A hagree)

end BarrierFree

/-! ## 18. TM2 compilation, base cases: zero and succ simulated

The §17 bridge identifies §11 evaluation with Mathlib `evaln`. TM2-side
simulation starts here at compiler base cases: a generic single-label
TM2 machine builder over finite alphabets (Fin 2 stacks and states, as
`BoolOracleFinTM2` requires), the `zero` code compiled to push-and-halt,
and the `succ` code compiled to a copy loop over unary input, with
simulation proved by induction on input length. Remaining constructors
(pair/comp/prec/rfind' compilation, with labelled submachines) are the
named continuation. -/

def fin2EquivBool : Fin 2 ≃ Bool where
  toFun i := i = 1
  invFun b := if b then 1 else 0
  left_inv i := by fin_cases i <;> decide
  right_inv b := by cases b <;> decide

/-- Generic single-label TM2 machine over Fin 2 stacks/states. -/
def baseTM2 (s : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2) (Fin 2) 0) :
    Turing.BoolOracleFinTM2 where
  K := Fin 2
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 2
  ΛFin := inferInstance
  main := 0
  σ := Fin 2
  σFin := inferInstance
  initialState := 0
  m := fun _ => s

/-- Fuel-bounded TM2 execution from a configuration. -/
def tm2Run (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (fuel : Nat) (cfg : tm.Cfg) : Option tm.Cfg :=
  (fun oc => oc.bind (tm.step O))^[fuel] (some cfg)

/-- The `zero` code as a TM2 statement: push 0 to output, halt. -/
def tm2ZeroStmt : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2) (Fin 2) 0 :=
  .push 1 (fun _ => 0) .halt

theorem tm2_zero_sim :
    tm2Run (baseTM2 tm2ZeroStmt) (fun _ => false) 1
        ((baseTM2 tm2ZeroStmt).initList [])
      = some ((baseTM2 tm2ZeroStmt).haltList [(0 : Fin 2)]) := by
  simp only [tm2Run, Function.iterate_one, Option.bind_some, baseTM2,
    tm2ZeroStmt, Turing.BoolOracleFinTM2.step_def,
    Turing.BoolOracleFinTM2.initList_def, Turing.BoolOracleFinTM2.haltList_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_halt]
  congr 1
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

/-- The `succ` code as a TM2 copy loop over unary input on stack 0,
output on stack 1: peek; if a symbol is present pop it, push 1, loop;
else push the extra 1 and halt. -/
def tm2SuccStmt : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2) (Fin 2) 0 :=
  .peek 0 (fun _ o => if o.isSome then 1 else 0)
    (.branch (fun s => s = 1)
      (.pop 0 (fun _ _ => 0)
        (.push 1 (fun _ => 1) (.goto (fun _ => 0))))
      (.push 1 (fun _ => 1) .halt))

def succTM2 : Turing.BoolOracleFinTM2 := baseTM2 tm2SuccStmt

/-- Copy-loop configuration: label 0, state 0, input `replicate n 1`
on stack 0, accumulator `s1` on stack 1. -/
def succCfg (n : Nat) (s1 : List (Fin 2)) : succTM2.Cfg :=
  ⟨some (0 : Fin 2), (0 : Fin 2),
    fun k : Fin 2 => if k = 0 then List.replicate n (1 : Fin 2) else s1⟩

/-- Halted configuration with output `out` on stack 1. -/
def succHaltCfg (out : List (Fin 2)) : succTM2.Cfg :=
  ⟨none, (0 : Fin 2), fun k : Fin 2 => if k = 0 then [] else out⟩

theorem succTM2_step_copy (n : Nat) (s1 : List (Fin 2)) :
    succTM2.step (fun _ => false) (succCfg (n + 1) s1)
      = some (succCfg n (1 :: s1)) := by
  simp [succTM2, baseTM2, succCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, tm2SuccStmt, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    List.replicate_succ]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update, List.tail_replicate]

theorem succTM2_step_halt (s1 : List (Fin 2)) :
    succTM2.step (fun _ => false) (succCfg 0 s1)
      = some (succHaltCfg (1 :: s1)) := by
  simp [succTM2, baseTM2, succCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, tm2SuccStmt, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_halt, List.replicate_zero]
  have hstk : (Function.update (fun k : Fin 2 => if k = 0 then ([] : List (Fin 2)) else s1)
        1 (1 :: s1))
      = (fun k : Fin 2 => if k = 0 then [] else 1 :: s1) := by
    funext k
    fin_cases k <;> simp [Function.update]
  simp only [succHaltCfg]
  rw [hstk]
  rfl

/-- Succ simulation over unary input, by induction on input length:
`n+1` TM2 steps from the copy configuration halt with output
`replicate (n+1) 1 ++ s1`. -/
theorem tm2_succ_sim_aux :
    ∀ (n : Nat) (s1 : List (Fin 2)),
      tm2Run succTM2 (fun _ => false) (n + 1) (succCfg n s1)
        = some (succHaltCfg (List.replicate (n + 1) (1 : Fin 2) ++ s1)) := by
  intro n
  induction n with
  | zero =>
    intro s1
    show succTM2.step (fun _ => false) (succCfg 0 s1)
        = some (succHaltCfg (List.replicate (0 + 1) (1 : Fin 2) ++ s1))
    rw [succTM2_step_halt]
    congr 1
  | succ n ihn =>
    intro s1
    have hstep := succTM2_step_copy n s1
    have hrun : tm2Run succTM2 (fun _ => false) (n + 2) (succCfg (n + 1) s1)
        = tm2Run succTM2 (fun _ => false) (n + 1) (succCfg n (1 :: s1)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some, hstep]
    rw [hrun, ihn (1 :: s1)]
    congr 1
    congr 1
    simp [List.replicate_succ', List.append_assoc]

/-- Succ simulation from the initial configuration. -/
theorem tm2_succ_sim (n : Nat) :
    tm2Run succTM2 (fun _ => false) (n + 1)
        (succTM2.initList (List.replicate n (1 : Fin 2)))
      = some (succTM2.haltList (List.replicate (n + 1) (1 : Fin 2))) := by
  have hinit : succTM2.initList (List.replicate n (1 : Fin 2)) = succCfg n [] := by
    simp only [succTM2, baseTM2, Turing.BoolOracleFinTM2.initList_def, succCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  have hhalt : succTM2.haltList (List.replicate (n + 1) (1 : Fin 2))
      = succHaltCfg (List.replicate (n + 1) (1 : Fin 2)) := by
    simp only [succTM2, baseTM2, Turing.BoolOracleFinTM2.haltList_def, succHaltCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit, hhalt]
  simpa using tm2_succ_sim_aux n []

/-! ## 19. Checker exhibit: TM constructivity for the zero-pair property

`addCode` is the Mathlib-code addition loop (primitive recursion on the
second component). Its `evaln` correctness within an explicit fuel bound
is proved by induction on fuel, discharging every guard from pair
monotonicity. Corollary: any slot whose `Qb` is the zero-pair property
is TM-constructive, via `TMConstructive.of_code`. This exhibits the
checker for a concrete property only; no filler has the zero-pair
property as its `Qb` in any claimed instance, and existence in §12
remains open. -/

theorem pair_le_pair' {a a' b b' : Nat} (ha : a ≤ a') (hb : b ≤ b') :
    Nat.pair a b ≤ Nat.pair a' b' := by
  calc Nat.pair a b ≤ Nat.pair a b' := by
        rcases hb.lt_or_eq with h | h
        · exact (Nat.pair_lt_pair_right a h).le
        · rw [h]
    _ ≤ Nat.pair a' b' := by
        rcases ha.lt_or_eq with h | h
        · exact (Nat.pair_lt_pair_left b' h).le
        · rw [h]

/-- Addition as a Partrec code: primitive recursion on the second
component of the paired input. -/
def addCode : Nat.Partrec.Code :=
  .prec (.pair .left .right) (.comp .succ (.comp .right .right))

theorem evaln_addCode :
    ∀ (k a b : Nat), Nat.pair a (Nat.pair b (a + b)) < k →
      Nat.Partrec.Code.evaln k addCode (Nat.pair a b) = some (a + b) := by
  intro k
  induction k with
  | zero => intro a b h; omega
  | succ k ihk =>
    intro a b hk
    cases b with
    | zero =>
      have hle : Nat.pair a 0 ≤ k := by
        have h1 : Nat.pair a 0 ≤ Nat.pair a (Nat.pair 0 (a + 0)) :=
          pair_le_pair' le_rfl (Nat.zero_le _)
        omega
      have ha_le : a ≤ k := le_trans (Nat.left_le_pair a 0) hle
      simp [addCode, Nat.Partrec.Code.evaln, hle, ha_le, Nat.pair_unpair]
    | succ b =>
      have hmono : Nat.pair a (Nat.pair b (a + b))
          < Nat.pair a (Nat.pair (b + 1) (a + (b + 1))) :=
        Nat.pair_lt_pair_right a
          ((Nat.pair_lt_pair_right b (by omega)).trans
            (Nat.pair_lt_pair_left (a + (b + 1)) (by omega)))
      have hrec_bound : Nat.pair a (Nat.pair b (a + b)) < k := by omega
      have hrec := ihk a b hrec_bound
      have hcg : Nat.pair a (Nat.pair b (a + b)) ≤ k := by omega
      have hright : Nat.pair b (a + b) ≤ k := by
        have h1 : Nat.pair b (a + b)
            ≤ Nat.pair a (Nat.pair b (a + b)) := Nat.right_le_pair a _
        omega
      have hb_le : b ≤ k := by
        have h1 : b ≤ Nat.pair b (a + b) := Nat.left_le_pair b (a + b)
        omega
      have hrec' : Nat.Partrec.Code.evaln k
            (.prec (.pair .left .right) (.comp .succ (.comp .right .right))) (Nat.pair a b)
          = some (a + b) := hrec
      have hguard : Nat.pair a (b + 1) ≤ k := by
        have h1 : Nat.pair a (b + 1)
            ≤ Nat.pair a (Nat.pair (b + 1) (a + (b + 1))) :=
          pair_le_pair' le_rfl (Nat.left_le_pair (b + 1) (a + (b + 1)))
        omega
      have hab : a + b ≤ k := le_trans (Nat.right_le_pair b (a + b)) hright
      simp only [addCode, Nat.Partrec.Code.evaln]
      simp [Nat.unpair_pair, hrec', hcg, hright, hb_le, hguard, hab]
      omega

/-- The zero-pair property is TM-constructive: addition decides
`a + b = 0` iff `a = 0 ∧ b = 0`, within the explicit fuel bound. -/
theorem tmConstructive_zeroPair (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TMConstructive S := by
  apply TMConstructive.of_code S addCode
    (fun c => Nat.pair c.1 (Nat.pair c.2 (c.1 + c.2)) + 1)
  intro c
  refine ⟨c.1 + c.2, evaln_addCode _ _ _ (Nat.lt_succ_self _), ?_⟩
  rw [hS c]
  omega

/-! ## 20. TM2 checker machine for the zero-pair property

A TM2-grade checker companion to §19: input is unary `a`, a `0`
separator, unary `b` on stack 0; the machine scans with finite flags
(seenA, seenB, seenSep, done) in its state, then pushes `0` iff both
parts are empty, else `1`, and halts. Simulation by phase induction
(a-part, separator, b-part, final peek) shares §18's proof pattern.
This exhibits TM2 constructivity for the concrete zero-pair property
only; no filler instance is claimed. -/

def checkerStepState (s : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    Option (Fin 2) → (Fin 2 × Fin 2 × Fin 2 × Fin 2)
  | none => (s.1, s.2.1, s.2.2.1, 1)
  | some x =>
    if x = 0 then (s.1, s.2.1, 1, 0)
    else if s.2.2.1 = 1 then (s.1, 1, 1, 0)
    else (1, s.2.1, 0, 0)

def tm2CheckerStmt :
    Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) (Fin 2)
      (Fin 2 × Fin 2 × Fin 2 × Fin 2) 0 :=
  .peek 0 checkerStepState
    (.branch (fun s => s.2.2.2 = 1)
      (.push 1 (fun s => if s.1 = 0 ∧ s.2.1 = 0 then (0 : Fin 2) else 1)
        (.load (fun _ => (0, 0, 0, 0)) .halt))
      (.pop 0 (fun s _ => (s.1, s.2.1, s.2.2.1, 0)) (.goto (fun _ => 0))))

def checkerTM2 : Turing.BoolOracleFinTM2 where
  K := Fin 2
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 2
  ΛFin := inferInstance
  main := 0
  σ := Fin 2 × Fin 2 × Fin 2 × Fin 2
  σFin := inferInstance
  initialState := (0, 0, 0, 0)
  m := fun _ => tm2CheckerStmt

def chkCfg (inp : List (Fin 2)) (s : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    checkerTM2.Cfg :=
  ⟨some (0 : Fin 2), s, fun k : Fin 2 => if k = 0 then inp else []⟩

def chkHaltCfg (out : List (Fin 2)) : checkerTM2.Cfg :=
  ⟨none, (0, 0, 0, 0), fun k : Fin 2 => if k = 0 then [] else out⟩

theorem checkerTM2_step_a (s : Fin 2 × Fin 2 × Fin 2 × Fin 2)
    (hs : s.2.2.1 = 0) (hd : s.2.2.2 = 0) (rest : List (Fin 2)) :
    checkerTM2.step (fun _ => false) (chkCfg (1 :: rest) s)
      = some (chkCfg rest (1, s.2.1, 0, 0)) := by
  simp [checkerTM2, tm2CheckerStmt, chkCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    checkerStepState, hs, hd]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem checkerTM2_step_sep (s : Fin 2 × Fin 2 × Fin 2 × Fin 2)
    (hd : s.2.2.2 = 0) (rest : List (Fin 2)) :
    checkerTM2.step (fun _ => false) (chkCfg (0 :: rest) s)
      = some (chkCfg rest (s.1, s.2.1, 1, 0)) := by
  simp [checkerTM2, tm2CheckerStmt, chkCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    checkerStepState, hd]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem checkerTM2_step_b (s : Fin 2 × Fin 2 × Fin 2 × Fin 2)
    (hs : s.2.2.1 = 1) (hd : s.2.2.2 = 0) (rest : List (Fin 2)) :
    checkerTM2.step (fun _ => false) (chkCfg (1 :: rest) s)
      = some (chkCfg rest (s.1, 1, 1, 0)) := by
  simp [checkerTM2, tm2CheckerStmt, chkCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    checkerStepState, hs, hd]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem checkerTM2_step_final (s : Fin 2 × Fin 2 × Fin 2 × Fin 2)
    (hd : s.2.2.2 = 0) :
    checkerTM2.step (fun _ => false) (chkCfg [] s)
      = some (chkHaltCfg [if s.1 = 0 ∧ s.2.1 = 0 then (0 : Fin 2) else 1]) := by
  simp [checkerTM2, tm2CheckerStmt, chkCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_load, Turing.OracleTM2.stepAux_halt,
    checkerStepState, hd, chkHaltCfg]
  have hstk : (Function.update (fun _ : Fin 2 => ([] : List (Fin 2)))
        1 [if s.1 = 0 ∧ s.2.1 = 0 then (0 : Fin 2) else 1])
      = (fun k : Fin 2 => if k = 0 then [] else
          [if s.1 = 0 ∧ s.2.1 = 0 then (0 : Fin 2) else 1]) := by
    funext k
    fin_cases k <;> simp [Function.update]
  rw [hstk]

/-- Phase A: scan `a` unary ones (separator flag off) in `a` steps. -/
theorem checkerTM2_phase_a :
    ∀ (a : Nat) (rest : List (Fin 2)) (s : Fin 2 × Fin 2 × Fin 2 × Fin 2),
      s.2.2.1 = 0 → s.2.2.2 = 0 →
      tm2Run checkerTM2 (fun _ => false) a
          (chkCfg (List.replicate a (1 : Fin 2) ++ rest) s)
        = some (chkCfg rest (if a = 0 then s else (1, s.2.1, 0, 0))) := by
  intro a
  induction a with
  | zero =>
    intro rest s _ _
    simp [tm2Run]
  | succ a iha =>
    intro rest s hs hd
    have hstep := checkerTM2_step_a s hs hd (List.replicate a (1 : Fin 2) ++ rest)
    have hrun : tm2Run checkerTM2 (fun _ => false) (a + 1)
          (chkCfg (List.replicate (a + 1) (1 : Fin 2) ++ rest) s)
        = tm2Run checkerTM2 (fun _ => false) a
            (chkCfg (List.replicate a (1 : Fin 2) ++ rest)
              (1, s.2.1, 0, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (a + 1) (1 : Fin 2) ++ rest
            = 1 :: (List.replicate a (1 : Fin 2) ++ rest) from rfl] at *
      rw [hstep]
    rw [hrun, iha rest (1, s.2.1, 0, 0) rfl rfl]
    by_cases ha : a = 0 <;> simp [ha]

/-- Phase B: scan `b` unary ones (separator flag on) in `b` steps. -/
theorem checkerTM2_phase_b :
    ∀ (b : Nat) (rest : List (Fin 2)) (s : Fin 2 × Fin 2 × Fin 2 × Fin 2),
      s.2.2.1 = 1 → s.2.2.2 = 0 →
      tm2Run checkerTM2 (fun _ => false) b
          (chkCfg (List.replicate b (1 : Fin 2) ++ rest) s)
        = some (chkCfg rest (s.1, if b = 0 then s.2.1 else 1, 1, 0)) := by
  intro b
  induction b with
  | zero =>
    intro rest s hs hd
    obtain ⟨x, y, z, w⟩ := s
    change z = 1 at hs
    change w = 0 at hd
    subst hs; subst hd
    simp [tm2Run]
  | succ b ihb =>
    intro rest s hs hd
    have hstep := checkerTM2_step_b s hs hd (List.replicate b (1 : Fin 2) ++ rest)
    have hrun : tm2Run checkerTM2 (fun _ => false) (b + 1)
          (chkCfg (List.replicate (b + 1) (1 : Fin 2) ++ rest) s)
        = tm2Run checkerTM2 (fun _ => false) b
            (chkCfg (List.replicate b (1 : Fin 2) ++ rest)
              (s.1, 1, 1, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (b + 1) (1 : Fin 2) ++ rest
            = 1 :: (List.replicate b (1 : Fin 2) ++ rest) from rfl] at *
      rw [hstep]
    rw [hrun, ihb rest (s.1, 1, 1, 0) rfl rfl]
    by_cases hb : b = 0 <;> simp [hb]

/-- TM2 checker simulation: scanning `a` ones, a separator, `b` ones
halts in `a + b + 2` steps pushing `0` iff `a = 0 ∧ b = 0`, else `1`. -/
theorem tm2_checker_zeroPair (a b : Nat) :
    tm2Run checkerTM2 (fun _ => false) (a + b + 2)
        (checkerTM2.initList
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)))
      = some (checkerTM2.haltList
          [if a = 0 ∧ b = 0 then (0 : Fin 2) else (1 : Fin 2)]) := by
  have hinit : checkerTM2.initList
        (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
      = chkCfg (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (0, 0, 0, 0) := by
    simp only [checkerTM2, Turing.BoolOracleFinTM2.initList_def, chkCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  have hhalt : checkerTM2.haltList
        [if a = 0 ∧ b = 0 then (0 : Fin 2) else (1 : Fin 2)]
      = chkHaltCfg [if a = 0 ∧ b = 0 then (0 : Fin 2) else (1 : Fin 2)] := by
    simp only [checkerTM2, Turing.BoolOracleFinTM2.haltList_def, chkHaltCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit, hhalt]
  have hA := checkerTM2_phase_a a ([0] ++ List.replicate b (1 : Fin 2))
    (0, 0, 0, 0) rfl rfl
  have hrun1 : tm2Run checkerTM2 (fun _ => false) (a + b + 2)
        (chkCfg (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (0, 0, 0, 0))
      = tm2Run checkerTM2 (fun _ => false) (b + 2)
          (chkCfg ([0] ++ List.replicate b (1 : Fin 2))
            (if a = 0 then (0, 0, 0, 0) else (1, 0, 0, 0))) := by
    have hA' : (fun oc => oc.bind (checkerTM2.step (fun _ => false)))^[a]
        (some (chkCfg (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          (0, 0, 0, 0)))
      = some (chkCfg ([0] ++ List.replicate b (1 : Fin 2))
          (if a = 0 then (0, 0, 0, 0) else (1, 0, 0, 0))) := by
      simpa [tm2Run] using hA
    simp only [tm2Run]
    rw [show a + b + 2 = (b + 2) + a from by omega,
      Function.iterate_add_apply, hA']
  rw [hrun1]
  have hsep := checkerTM2_step_sep
    (if a = 0 then (0, 0, 0, 0) else (1, 0, 0, 0))
    (by by_cases ha : a = 0 <;> simp [ha])
    (List.replicate b (1 : Fin 2))
  have hrun2 : tm2Run checkerTM2 (fun _ => false) (b + 2)
        (chkCfg ([0] ++ List.replicate b (1 : Fin 2))
          (if a = 0 then (0, 0, 0, 0) else (1, 0, 0, 0)))
      = tm2Run checkerTM2 (fun _ => false) (b + 1)
          (chkCfg (List.replicate b (1 : Fin 2))
            ((if a = 0 then (0 : Fin 2) else 1), 0, 1, 0)) := by
    simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
    rw [show ([0] ++ List.replicate b (1 : Fin 2))
            = (0 : Fin 2) :: List.replicate b (1 : Fin 2) from rfl] at *
    rw [hsep]
    by_cases ha : a = 0 <;> simp [ha]
  rw [hrun2]
  have hB := checkerTM2_phase_b b []
    ((if a = 0 then (0 : Fin 2) else 1), 0, 1, 0) rfl rfl
  have hrun3 : tm2Run checkerTM2 (fun _ => false) (b + 1)
        (chkCfg (List.replicate b (1 : Fin 2))
          ((if a = 0 then (0 : Fin 2) else 1), 0, 1, 0))
      = tm2Run checkerTM2 (fun _ => false) 1
          (chkCfg [] ((if a = 0 then (0 : Fin 2) else 1),
            (if b = 0 then (0 : Fin 2) else 1), 1, 0)) := by
    have hB' : (fun oc => oc.bind (checkerTM2.step (fun _ => false)))^[b]
        (some (chkCfg (List.replicate b (1 : Fin 2))
          ((if a = 0 then (0 : Fin 2) else 1), 0, 1, 0)))
      = some (chkCfg [] ((if a = 0 then (0 : Fin 2) else 1),
          (if b = 0 then (0 : Fin 2) else 1), 1, 0)) := by
      simpa [tm2Run] using hB
    simp only [tm2Run]
    rw [show b + 1 = 1 + b from by omega, Function.iterate_add_apply, hB']
  rw [hrun3]
  have hfin := checkerTM2_step_final
    ((if a = 0 then (0 : Fin 2) else 1), (if b = 0 then (0 : Fin 2) else 1), 1, 0) rfl
  have hfinRun : tm2Run checkerTM2 (fun _ => false) 1
        (chkCfg [] ((if a = 0 then (0 : Fin 2) else 1),
          (if b = 0 then (0 : Fin 2) else 1), 1, 0))
      = some (chkHaltCfg
          [if a = 0 ∧ b = 0 then (0 : Fin 2) else (1 : Fin 2)]) := by
    show checkerTM2.step (fun _ => false)
        (chkCfg [] ((if a = 0 then (0 : Fin 2) else 1),
          (if b = 0 then (0 : Fin 2) else 1), 1, 0)) = _
    rw [hfin]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  rw [hfinRun]

/-! ## 21. TM2 compilation: composition case `succ ∘ succ`

The composition constructor at base-code instance: two succ copy
loops joined by a move loop (stack1 back to stack0), over three
labels. Phase inductions share §18/§20 patterns. General labelled
submachine compilation (pair/comp/prec/rfind' for arbitrary codes)
remains the named continuation; Mathlib's `Turing.PartrecToTM2.tr`
already implements the compilation for its List basis, which is the
assistance a full simulation proof would import. -/

def tm2SuccStmtLoop {Λ : Type} (loop : Λ)
    (cont : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) Λ (Fin 2) 0) :
    Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) Λ (Fin 2) 0 :=
  .peek 0 (fun _ o => if o.isSome then 1 else 0)
    (.branch (fun s => s = 1)
      (.pop 0 (fun _ _ => 0) (.push 1 (fun _ => 1) (.goto (fun _ => loop))))
      (.push 1 (fun _ => 1) cont))

def tm2MoveStmt {Λ : Type} (loop exit : Λ) :
    Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2) Λ (Fin 2) 0 :=
  .peek 1 (fun _ o => if o.isSome then 1 else 0)
    (.branch (fun s => s = 1)
      (.pop 1 (fun _ _ => 0) (.push 0 (fun _ => 1) (.goto (fun _ => loop))))
      (.goto (fun _ => exit)))

def compSuccSuccTM2 : Turing.BoolOracleFinTM2 where
  K := Fin 2
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 3
  ΛFin := inferInstance
  main := 0
  σ := Fin 2
  σFin := inferInstance
  initialState := 0
  m := fun l =>
    if l = 0 then tm2SuccStmtLoop 0 (.goto (fun _ => 1))
    else if l = 1 then tm2MoveStmt 1 2
    else tm2SuccStmtLoop 2 .halt

def compCfg (l : Fin 3) (s0 s1 : List (Fin 2)) : compSuccSuccTM2.Cfg :=
  ⟨some l, (0 : Fin 2), fun k : Fin 2 => if k = 0 then s0 else s1⟩

def compHaltCfg (out : List (Fin 2)) : compSuccSuccTM2.Cfg :=
  ⟨none, (0 : Fin 2), fun k : Fin 2 => if k = 0 then [] else out⟩

theorem compSuccSuccTM2_step_copy0 (n : Nat) (s1 : List (Fin 2)) :
    compSuccSuccTM2.step (fun _ => false) (compCfg 0 (List.replicate (n + 1) (1 : Fin 2)) s1)
      = some (compCfg 0 (List.replicate n (1 : Fin 2)) (1 :: s1)) := by
  simp [compSuccSuccTM2, tm2SuccStmtLoop, compCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    List.replicate_succ]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update, List.tail_replicate]

theorem compSuccSuccTM2_step_exit0 (s1 : List (Fin 2)) :
    compSuccSuccTM2.step (fun _ => false) (compCfg 0 [] s1)
      = some (compCfg 1 [] (1 :: s1)) := by
  simp [compSuccSuccTM2, tm2SuccStmtLoop, compCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_goto, List.replicate_zero]
  funext k
  fin_cases k <;> simp [Function.update]

theorem compSuccSuccTM2_step_move (n : Nat) (s0 : List (Fin 2)) :
    compSuccSuccTM2.step (fun _ => false)
        (compCfg 1 s0 (List.replicate (n + 1) (1 : Fin 2)))
      = some (compCfg 1 (1 :: s0) (List.replicate n (1 : Fin 2))) := by
  simp [compSuccSuccTM2, tm2MoveStmt, compCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    List.replicate_succ]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update, List.tail_replicate]

theorem compSuccSuccTM2_step_move_exit (s0 : List (Fin 2)) :
    compSuccSuccTM2.step (fun _ => false) (compCfg 1 s0 [])
      = some (compCfg 2 s0 []) := by
  simp [compSuccSuccTM2, tm2MoveStmt, compCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_goto,
    List.replicate_zero]
theorem compSuccSuccTM2_step_copy2 (n : Nat) (s1 : List (Fin 2)) :
    compSuccSuccTM2.step (fun _ => false) (compCfg 2 (List.replicate (n + 1) (1 : Fin 2)) s1)
      = some (compCfg 2 (List.replicate n (1 : Fin 2)) (1 :: s1)) := by
  simp [compSuccSuccTM2, tm2SuccStmtLoop, compCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto,
    List.replicate_succ]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update, List.tail_replicate]

theorem compSuccSuccTM2_step_halt2 (s1 : List (Fin 2)) :
    compSuccSuccTM2.step (fun _ => false) (compCfg 2 [] s1)
      = some (compHaltCfg (1 :: s1)) := by
  simp [compSuccSuccTM2, tm2SuccStmtLoop, compCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_push,
    Turing.OracleTM2.stepAux_halt, List.replicate_zero, compHaltCfg]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem compSuccSuccTM2_phase_a :
    ∀ (n : Nat) (s1 : List (Fin 2)),
      tm2Run compSuccSuccTM2 (fun _ => false) (n + 1)
          (compCfg 0 (List.replicate n (1 : Fin 2)) s1)
        = some (compCfg 1 [] (List.replicate (n + 1) (1 : Fin 2) ++ s1)) := by
  intro n
  induction n with
  | zero =>
    intro s1
    show compSuccSuccTM2.step (fun _ => false) (compCfg 0 [] s1) = _
    rw [compSuccSuccTM2_step_exit0]
    simp [List.replicate_succ]
  | succ n ihn =>
    intro s1
    have hrun : tm2Run compSuccSuccTM2 (fun _ => false) (n + 2)
          (compCfg 0 (List.replicate (n + 1) (1 : Fin 2)) s1)
        = tm2Run compSuccSuccTM2 (fun _ => false) (n + 1)
            (compCfg 0 (List.replicate n (1 : Fin 2)) (1 :: s1)) := by
      have hstep := compSuccSuccTM2_step_copy0 n s1
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (n + 1) (1 : Fin 2)
            = 1 :: List.replicate n (1 : Fin 2) from rfl] at *
      rw [hstep]
      rfl
    rw [hrun, ihn (1 :: s1)]
    congr 1
    congr 1
    simp [List.replicate_succ', List.append_assoc]

theorem compSuccSuccTM2_phase_move :
    ∀ (m : Nat) (s0 : List (Fin 2)),
      tm2Run compSuccSuccTM2 (fun _ => false) (m + 1)
          (compCfg 1 s0 (List.replicate m (1 : Fin 2)))
        = some (compCfg 2 (List.replicate m (1 : Fin 2) ++ s0) []) := by
  intro m
  induction m with
  | zero =>
    intro s0
    show compSuccSuccTM2.step (fun _ => false) (compCfg 1 s0 []) = _
    rw [compSuccSuccTM2_step_move_exit]
    simp
  | succ m ihm =>
    intro s0
    have hrun : tm2Run compSuccSuccTM2 (fun _ => false) (m + 2)
          (compCfg 1 s0 (List.replicate (m + 1) (1 : Fin 2)))
        = tm2Run compSuccSuccTM2 (fun _ => false) (m + 1)
            (compCfg 1 (1 :: s0) (List.replicate m (1 : Fin 2))) := by
      have hstep := compSuccSuccTM2_step_move m s0
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (m + 1) (1 : Fin 2)
            = 1 :: List.replicate m (1 : Fin 2) from rfl] at *
      rw [hstep]
      rfl
    rw [hrun, ihm (1 :: s0)]
    congr 1
    congr 1
    simp [List.replicate_succ', List.append_assoc]

theorem compSuccSuccTM2_phase_c :
    ∀ (n : Nat) (s1 : List (Fin 2)),
      tm2Run compSuccSuccTM2 (fun _ => false) (n + 1)
          (compCfg 2 (List.replicate n (1 : Fin 2)) s1)
        = some (compHaltCfg (List.replicate (n + 1) (1 : Fin 2) ++ s1)) := by
  intro n
  induction n with
  | zero =>
    intro s1
    show compSuccSuccTM2.step (fun _ => false) (compCfg 2 [] s1) = _
    rw [compSuccSuccTM2_step_halt2]
    simp [List.replicate_succ]
  | succ n ihn =>
    intro s1
    have hrun : tm2Run compSuccSuccTM2 (fun _ => false) (n + 2)
          (compCfg 2 (List.replicate (n + 1) (1 : Fin 2)) s1)
        = tm2Run compSuccSuccTM2 (fun _ => false) (n + 1)
            (compCfg 2 (List.replicate n (1 : Fin 2)) (1 :: s1)) := by
      have hstep := compSuccSuccTM2_step_copy2 n s1
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (n + 1) (1 : Fin 2)
            = 1 :: List.replicate n (1 : Fin 2) from rfl] at *
      rw [hstep]
      rfl
    rw [hrun, ihn (1 :: s1)]
    congr 1
    congr 1
    simp [List.replicate_succ', List.append_assoc]

/-- Succ∘succ simulation: `3n+5` steps from unary `n` to unary `n+2`. -/
theorem tm2_comp_succ_succ_sim (n : Nat) :
    tm2Run compSuccSuccTM2 (fun _ => false) (3 * n + 5)
        (compSuccSuccTM2.initList (List.replicate n (1 : Fin 2)))
      = some (compSuccSuccTM2.haltList (List.replicate (n + 2) (1 : Fin 2))) := by
  have hinit : compSuccSuccTM2.initList (List.replicate n (1 : Fin 2))
      = compCfg 0 (List.replicate n (1 : Fin 2)) [] := by
    simp only [compSuccSuccTM2, Turing.BoolOracleFinTM2.initList_def, compCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  have hhalt : compSuccSuccTM2.haltList (List.replicate (n + 2) (1 : Fin 2))
      = compHaltCfg (List.replicate (n + 2) (1 : Fin 2)) := by
    simp only [compSuccSuccTM2, Turing.BoolOracleFinTM2.haltList_def, compHaltCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit, hhalt]
  have hA := compSuccSuccTM2_phase_a n []
  have hM := compSuccSuccTM2_phase_move (n + 1) []
  have hC := compSuccSuccTM2_phase_c (n + 1) []
  have hrun1 : tm2Run compSuccSuccTM2 (fun _ => false) (3 * n + 5)
        (compCfg 0 (List.replicate n (1 : Fin 2)) [])
      = tm2Run compSuccSuccTM2 (fun _ => false) (2 * n + 4)
          (compCfg 1 [] (List.replicate (n + 1) (1 : Fin 2))) := by
    have hA' : (fun oc => oc.bind (compSuccSuccTM2.step (fun _ => false)))^[n + 1]
        (some (compCfg 0 (List.replicate n (1 : Fin 2)) []))
      = some (compCfg 1 [] (List.replicate (n + 1) (1 : Fin 2))) := by
      simpa [tm2Run] using hA
    simp only [tm2Run]
    rw [show 3 * n + 5 = (2 * n + 4) + (n + 1) from by omega,
      Function.iterate_add_apply, hA']
  rw [hrun1]
  have hrun2 : tm2Run compSuccSuccTM2 (fun _ => false) (2 * n + 4)
        (compCfg 1 [] (List.replicate (n + 1) (1 : Fin 2)))
      = tm2Run compSuccSuccTM2 (fun _ => false) (n + 2)
          (compCfg 2 (List.replicate (n + 1) (1 : Fin 2)) []) := by
    have hM' : (fun oc => oc.bind (compSuccSuccTM2.step (fun _ => false)))^[n + 2]
        (some (compCfg 1 [] (List.replicate (n + 1) (1 : Fin 2))))
      = some (compCfg 2 (List.replicate (n + 1) (1 : Fin 2)) []) := by
      have h := compSuccSuccTM2_phase_move (n + 1) []
      simpa [tm2Run] using h
    simp only [tm2Run]
    rw [show 2 * n + 4 = (n + 2) + (n + 2) from by omega,
      Function.iterate_add_apply, hM']
  rw [hrun2]
  have hC' : (fun oc => oc.bind (compSuccSuccTM2.step (fun _ => false)))^[n + 2]
      (some (compCfg 2 (List.replicate (n + 1) (1 : Fin 2)) []))
    = some (compHaltCfg (List.replicate (n + 2) (1 : Fin 2))) := by
    have h := compSuccSuccTM2_phase_c (n + 1) []
    simpa [tm2Run] using h
  simp only [tm2Run]
  rw [hC']

namespace BarrierFree

variable {S : OracleSlot}

/-- Impossibility bound, Boolean side: no barrier-free slot has
oracle-independent Boolean-oracle cost. -/
theorem not_of_costO_oracle_independent
    (hindep : ∀ (O : S.Alg → Bool) (A : S.Alg), S.costO O A = S.cost A) :
    ¬ BarrierFree S := by
  intro h
  obtain ⟨O, A, hfalse⟩ := h.breakRel
  rw [hindep O A] at hfalse
  have htrue := S.universalProof A
  rw [hfalse] at htrue
  exact Bool.false_ne_true htrue

end BarrierFree

/-! ## 22. Translation to Mathlib's ToPartrec basis (zero/succ/comp fragment)

Mathlib already compiles its List-basis `Turing.ToPartrec.Code` to TM2
(`Turing.PartrecToTM2.tr`, with `tr_eval`). The simulation gap thus
reduces to translating `Nat.Partrec.Code` into that basis. This pass
does the fragment with no arithmetic content: `zero`, `succ`, `comp`,
partially (unimplemented constructors translate to `none`). The
arithmetic primitives (`left`/`right` unpairing, `pair`, and the
recursion/search operators `prec`/`rfind'` whose list-basis forms need
triangular/pair arithmetic on heads) remain named. Correctness: on
singleton inputs, evaluation commutes with translation. -/

def translateCode : Nat.Partrec.Code → Option Turing.ToPartrec.Code
  | .zero => some (.comp .zero' .tail)
  | .succ => some .succ
  | .left => none
  | .right => none
  | .pair _ _ => none
  | .comp cf cg =>
    (translateCode cf).bind fun f =>
      (translateCode cg).map fun g => .comp f g
  | .prec _ _ => none
  | .rfind' _ => none

theorem eval_translateCode :
    ∀ (c : Nat.Partrec.Code) (tc : Turing.ToPartrec.Code),
      translateCode c = some tc → ∀ n,
        Turing.ToPartrec.Code.eval tc [n]
          = (Nat.Partrec.Code.eval c n).map (fun m => [m]) := by
  intro c
  induction c with
  | zero =>
    intro tc htc n
    simp [translateCode] at htc
    subst htc
    simp only [Turing.ToPartrec.Code.eval, Nat.Partrec.Code.eval,
      Turing.ToPartrec.Code.eval, Part.map_some]
    simp [Part.pure_eq_some, Part.bind_some, Part.map_some]
    show Part.some [0] = Part.map (fun m => [m]) (Part.some 0)
    simp
  | succ =>
    intro tc htc n
    simp [translateCode] at htc
    subst htc
    simp [Turing.ToPartrec.Code.eval, Nat.Partrec.Code.eval]
  | left =>
    intro tc htc
    simp [translateCode] at htc
  | right =>
    intro tc htc
    simp [translateCode] at htc
  | pair cf cg _ _ =>
    intro tc htc
    simp [translateCode] at htc
  | comp cf cg ihf ihg =>
    intro tc htc n
    simp only [translateCode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htc
    obtain ⟨f, hf, g, hg, rfl⟩ := htc
    have e1 := ihf f hf
    have e2 := ihg g hg
    simp only [Turing.ToPartrec.Code.eval, Nat.Partrec.Code.eval]
    rw [e2]
    induction hcg : cg.eval n using Part.induction_on with
    | hnone =>
      show (Part.map (fun m => [m]) Part.none).bind f.eval
          = Part.map (fun m => [m]) (Part.none.bind cf.eval)
      have h1 : (Part.map (fun m => [m]) Part.none).bind f.eval = Part.none :=
        (congrArg (fun p : Part (List Nat) => p.bind f.eval)
          (Part.map_none (fun m => [m]))).trans (Part.bind_none f.eval)
      have h2 : Part.map (fun m => [m]) (Part.none.bind cf.eval) = Part.none :=
        (congrArg (Part.map (fun m => [m])) (Part.bind_none cf.eval)).trans
          (Part.map_none (fun m => [m]))
      exact h1.trans h2.symm
    | hsome m =>
      show (Part.map (fun m => [m]) (Part.some m)).bind f.eval
          = Part.map (fun m => [m]) ((Part.some m).bind cf.eval)
      have h1 : (Part.map (fun m => [m]) (Part.some m)).bind f.eval
          = f.eval [m] :=
        (congrArg (fun p : Part (List Nat) => p.bind f.eval)
          (Part.map_some (fun m => [m]) m)).trans (Part.bind_some [m] f.eval)
      have h2 : Part.map (fun m => [m]) ((Part.some m).bind cf.eval)
          = Part.map (fun m => [m]) (cf.eval m) :=
        congrArg (Part.map (fun m => [m])) (Part.bind_some m cf.eval)
      exact h1.trans ((e1 m).trans h2.symm)
  | prec cf cg _ _ =>
    intro tc htc
    simp [translateCode] at htc
  | rfind' cf _ =>
    intro tc htc
    simp [translateCode] at htc

/-! ## 23. TM2 equality checker (second concrete property)

A TM2 checker for the equality property on unary pair inputs
(`a` ones, separator `0`, `b` ones): phase A counts `a` onto a counter
stack, phase B decrements the counter per `b` symbol with an overflow
flag, decide pushes `0` iff counts match. Phase inductions share
§18/§20 patterns. This is a second concrete TM-grade checker exhibit;
no filler instance is claimed. -/

def tm2EqStmtA : Turing.OracleTM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3)
    (Fin 2 × Fin 2) 0 :=
  .peek 0 (fun _ o => match o with
      | none => (0, 1)
      | some x => if x = 0 then (0, 0) else (1, 0))
    (.branch (fun s => s.1 = 1)
      (.pop 0 (fun _ _ => (0, 0)) (.push 2 (fun _ => 1) (.goto (fun _ => 0))))
      (.branch (fun s => s.2 = 1)
        (.goto (fun _ => 1))
        (.pop 0 (fun _ _ => (0, 0)) (.goto (fun _ => 1)))))

def tm2EqStmtB : Turing.OracleTM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3)
    (Fin 2 × Fin 2) 0 :=
  .peek 0 (fun s o => match o with
      | none => (s.1, 1)
      | some _ => (s.1, 0))
    (.branch (fun s => s.2 = 1)
      (.goto (fun _ => 2))
      (.pop 0 (fun s _ => (s.1, 0))
        (.pop 2 (fun s o => if o.isSome then s else (1, 0))
          (.goto (fun _ => 1)))))

def tm2EqStmtDecide : Turing.OracleTM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3)
    (Fin 2 × Fin 2) 0 :=
  .peek 2 (fun s o => (s.1, if o.isSome then 1 else 0))
    (.branch (fun s => s.2 = 1)
      (.push 1 (fun _ => 1) (.load (fun _ => (0, 0)) .halt))
      (.branch (fun s => s.1 = 1)
        (.push 1 (fun _ => 1) (.load (fun _ => (0, 0)) .halt))
        (.push 1 (fun _ => 0) (.load (fun _ => (0, 0)) .halt))))

def eqChkTM2 : Turing.BoolOracleFinTM2 where
  K := Fin 3
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 3
  ΛFin := inferInstance
  main := 0
  σ := Fin 2 × Fin 2
  σFin := inferInstance
  initialState := (0, 0)
  m := fun l => if l = 0 then tm2EqStmtA else if l = 1 then tm2EqStmtB
    else tm2EqStmtDecide

def eqCfg (l : Fin 3) (s0 s2 : List (Fin 2)) (s : Fin 2 × Fin 2) :
    eqChkTM2.Cfg :=
  ⟨some l, s, fun k : Fin 3 => if k = 0 then s0 else if k = 1 then [] else s2⟩

def eqHaltCfg (out s2 : List (Fin 2)) : eqChkTM2.Cfg :=
  ⟨none, (0, 0), fun k : Fin 3 => if k = 0 then [] else if k = 1 then out else s2⟩

theorem eqChkTM2_step_a_one (inp s2 : List (Fin 2)) :
    eqChkTM2.step (fun _ => false) (eqCfg 0 (1 :: inp) s2 (0, 0))
      = some (eqCfg 0 inp (1 :: s2) (0, 0)) := by
  simp [eqChkTM2, tm2EqStmtA, eqCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem eqChkTM2_step_a_sep (inp s2 : List (Fin 2)) :
    eqChkTM2.step (fun _ => false) (eqCfg 0 (0 :: inp) s2 (0, 0))
      = some (eqCfg 1 inp s2 (0, 0)) := by
  simp [eqChkTM2, tm2EqStmtA, eqCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_goto]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem eqChkTM2_step_b_one (inp : List (Fin 2)) (o : Fin 2)
    (s2 : List (Fin 2)) :
    eqChkTM2.step (fun _ => false) (eqCfg 1 (1 :: inp) s2 (o, 0))
      = some (eqCfg 1 inp s2.tail (if s2 = [] then (1 : Fin 2) else o, 0)) := by
  -- statement already in cons form; proof by cases on counter stack
  cases hs2 : s2 with
  | nil =>
    simp [eqChkTM2, tm2EqStmtB, eqCfg, Turing.BoolOracleFinTM2.step_def,
      Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
      Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
      Turing.OracleTM2.stepAux_goto, hs2]
    congr 1
    funext k
    fin_cases k <;> simp [Function.update]
  | cons x xs =>
    simp [eqChkTM2, tm2EqStmtB, eqCfg, Turing.BoolOracleFinTM2.step_def,
      Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
      Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
      Turing.OracleTM2.stepAux_goto, hs2]
    congr 1
    funext k
    fin_cases k <;> simp [Function.update]

theorem eqChkTM2_step_b_none (s2 : List (Fin 2)) (o : Fin 2) :
    eqChkTM2.step (fun _ => false) (eqCfg 1 [] s2 (o, 0))
      = some (eqCfg 2 [] s2 (o, 1)) := by
  simp [eqChkTM2, tm2EqStmtB, eqCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_goto]

theorem eqChkTM2_step_decide (s2 : List (Fin 2)) (o : Fin 2) :
    eqChkTM2.step (fun _ => false) (eqCfg 2 [] s2 (o, 1))
      = some (eqHaltCfg [if o = 0 ∧ s2 = [] then (0 : Fin 2) else 1] s2) := by
  cases hs2 : s2 with
  | nil =>
    fin_cases o <;>
      simp [eqChkTM2, tm2EqStmtDecide, eqCfg, eqHaltCfg,
        Turing.BoolOracleFinTM2.step_def, Turing.OracleTM2.step_some,
        Turing.OracleTM2.stepAux_peek, Turing.OracleTM2.stepAux_branch,
        Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_load,
        Turing.OracleTM2.stepAux_halt, hs2] <;>
      (congr 1; funext k; fin_cases k <;> simp [Function.update])
  | cons x xs =>
    simp [eqChkTM2, tm2EqStmtDecide, eqCfg, eqHaltCfg,
      Turing.BoolOracleFinTM2.step_def, Turing.OracleTM2.step_some,
      Turing.OracleTM2.stepAux_peek, Turing.OracleTM2.stepAux_branch,
      Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_load,
      Turing.OracleTM2.stepAux_halt, hs2] <;>
      (congr 1; funext k; fin_cases k <;> simp [Function.update])

/-- Phase A: count `a` onto the counter stack, consume separator. -/
theorem eqChkTM2_phase_a :
    ∀ (a : Nat) (rest s2 : List (Fin 2)),
      tm2Run eqChkTM2 (fun _ => false) (a + 1)
          (eqCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ rest) s2 (0, 0))
        = some (eqCfg 1 rest (List.replicate a (1 : Fin 2) ++ s2) (0, 0)) := by
  intro a
  induction a with
  | zero =>
    intro rest s2
    show eqChkTM2.step (fun _ => false) (eqCfg 0 ([0] ++ rest) s2 (0, 0)) = _
    rw [show ([0] ++ rest) = (0 : Fin 2) :: rest from rfl,
      eqChkTM2_step_a_sep]
    simp
  | succ a iha =>
    intro rest s2
    have hrun : tm2Run eqChkTM2 (fun _ => false) (a + 2)
          (eqCfg 0 (List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest) s2 (0, 0))
        = tm2Run eqChkTM2 (fun _ => false) (a + 1)
            (eqCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ rest) (1 :: s2) (0, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest
            = 1 :: (List.replicate a (1 : Fin 2) ++ [0] ++ rest) from rfl]
      rw [eqChkTM2_step_a_one]
      rfl
    rw [hrun, iha rest (1 :: s2)]
    congr 1
    congr 1
    simp [List.replicate_succ', List.append_assoc]

/-- Phase B: decrement counter per `b` symbol, overflow flag on empty. -/
theorem eqChkTM2_phase_b :
    ∀ (b : Nat) (c : List (Fin 2)) (o : Fin 2),
      tm2Run eqChkTM2 (fun _ => false) (b + 1)
          (eqCfg 1 (List.replicate b (1 : Fin 2)) c (o, 0))
        = some (eqCfg 2 [] (c.drop b)
            ((if b ≤ c.length then o else 1), 1)) := by
  intro b
  induction b with
  | zero =>
    intro c o
    show eqChkTM2.step (fun _ => false) (eqCfg 1 [] c (o, 0)) = _
    rw [eqChkTM2_step_b_none]
    simp
  | succ b ihb =>
    intro c o
    have hrun : tm2Run eqChkTM2 (fun _ => false) (b + 2)
          (eqCfg 1 (List.replicate (b + 1) (1 : Fin 2)) c (o, 0))
        = tm2Run eqChkTM2 (fun _ => false) (b + 1)
            (eqCfg 1 (List.replicate b (1 : Fin 2)) c.tail
              ((if c = [] then (1 : Fin 2) else o), 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (b + 1) (1 : Fin 2)
            = 1 :: List.replicate b (1 : Fin 2) from rfl]
      rw [eqChkTM2_step_b_one]
      rfl
    rw [hrun, ihb c.tail (if c = [] then (1 : Fin 2) else o)]
    cases c with
    | nil => simp
    | cons x xs =>
      simp only [List.tail_cons, List.length_cons, List.drop_succ_cons]
      by_cases hb : b ≤ xs.length <;> simp [hb]

/-- TM2 equality checker simulation: scanning `a` ones, a separator,
`b` ones halts in `a + b + 3` steps pushing `0` iff `a = b`, else `1`. -/
theorem tm2_eqChecker_sim (a b : Nat) :
    tm2Run eqChkTM2 (fun _ => false) (a + b + 3)
        (eqChkTM2.initList
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)))
      = some (eqHaltCfg [if a = b then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate a (1 : Fin 2)).drop b)) := by
  have hinit : eqChkTM2.initList
        (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
      = eqCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          [] (0, 0) := by
    simp only [eqChkTM2, Turing.BoolOracleFinTM2.initList_def, eqCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit]
  have hA := eqChkTM2_phase_a a (List.replicate b (1 : Fin 2)) []
  have hrun1 : tm2Run eqChkTM2 (fun _ => false) (a + b + 3)
        (eqCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          [] (0, 0))
      = tm2Run eqChkTM2 (fun _ => false) (b + 2)
          (eqCfg 1 (List.replicate b (1 : Fin 2))
            (List.replicate a (1 : Fin 2)) (0, 0)) := by
    have hA' : (fun oc => oc.bind (eqChkTM2.step (fun _ => false)))^[a + 1]
        (some (eqCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          [] (0, 0)))
      = some (eqCfg 1 (List.replicate b (1 : Fin 2))
          (List.replicate a (1 : Fin 2)) (0, 0)) := by
      simpa [tm2Run] using hA
    simp only [tm2Run]
    rw [show a + b + 3 = (b + 2) + (a + 1) from by omega,
      Function.iterate_add_apply, hA']
  rw [hrun1]
  have hB := eqChkTM2_phase_b b (List.replicate a (1 : Fin 2)) 0
  have hrun2 : tm2Run eqChkTM2 (fun _ => false) (b + 2)
        (eqCfg 1 (List.replicate b (1 : Fin 2))
          (List.replicate a (1 : Fin 2)) (0, 0))
      = tm2Run eqChkTM2 (fun _ => false) 1
          (eqCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
            ((if b ≤ a then (0 : Fin 2) else 1), 1)) := by
    have hB' : (fun oc => oc.bind (eqChkTM2.step (fun _ => false)))^[b + 1]
        (some (eqCfg 1 (List.replicate b (1 : Fin 2))
          (List.replicate a (1 : Fin 2)) (0, 0)))
      = some (eqCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
          ((if b ≤ a then (0 : Fin 2) else 1), 1)) := by
      simpa [tm2Run] using hB
    simp only [tm2Run]
    rw [show b + 2 = 1 + (b + 1) from by omega, Function.iterate_add_apply, hB']
  rw [hrun2]
  have hfin := eqChkTM2_step_decide ((List.replicate a (1 : Fin 2)).drop b)
    (if b ≤ a then (0 : Fin 2) else 1)
  have hfinRun : tm2Run eqChkTM2 (fun _ => false) 1
        (eqCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
          ((if b ≤ a then (0 : Fin 2) else 1), 1))
      = some (eqHaltCfg [if a = b then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate a (1 : Fin 2)).drop b)) := by
    show eqChkTM2.step (fun _ => false)
        (eqCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
          ((if b ≤ a then (0 : Fin 2) else 1), 1)) = _
    rw [hfin]
    congr 1
    congr 1
    by_cases hab : a = b
    · simp [hab, List.drop_replicate]
    · by_cases hlt : b < a
      · have hne : (List.replicate a (1 : Fin 2)).drop b ≠ [] := by
          rw [List.drop_replicate]
          obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
          rw [hk]
          simp
        simp [hab, hne, le_of_lt hlt]
        omega
      · have hflag1 : (if b ≤ a then (0 : Fin 2) else 1) = 1 := by
          simp [show ¬ b ≤ a by omega]
        simp [hab, hflag1]
  exact hfinRun

/-! ## 24. TM2 ≤-checker (third concrete property)

Same count/decrement machine as §23 with a decide stage for `a ≤ b`:
counter residue nonempty pushes `1`; empty counter pushes `0` under
the overflow flag as well (both subcases of `a ≤ b`). Phases A/B are
re-proved for this machine by the §23 patterns. A third concrete
TM-grade checker exhibit; no filler instance is claimed. -/

def tm2LeStmtDecide : Turing.OracleTM2.Stmt (fun _ : Fin 3 => Fin 2) (Fin 3)
    (Fin 2 × Fin 2) 0 :=
  .peek 2 (fun s o => (s.1, if o.isSome then 1 else 0))
    (.branch (fun s => s.2 = 1)
      (.push 1 (fun _ => 1) (.load (fun _ => (0, 0)) .halt))
      (.push 1 (fun _ => 0) (.load (fun _ => (0, 0)) .halt)))

def leChkTM2 : Turing.BoolOracleFinTM2 where
  K := Fin 3
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 3
  ΛFin := inferInstance
  main := 0
  σ := Fin 2 × Fin 2
  σFin := inferInstance
  initialState := (0, 0)
  m := fun l => if l = 0 then tm2EqStmtA else if l = 1 then tm2EqStmtB
    else tm2LeStmtDecide

def leCfg (l : Fin 3) (s0 s2 : List (Fin 2)) (s : Fin 2 × Fin 2) :
    leChkTM2.Cfg :=
  ⟨some l, s, fun k : Fin 3 => if k = 0 then s0 else if k = 1 then [] else s2⟩

def leHaltCfg (out s2 : List (Fin 2)) : leChkTM2.Cfg :=
  ⟨none, (0, 0), fun k : Fin 3 => if k = 0 then [] else if k = 1 then out else s2⟩

theorem leChkTM2_step_a_one (inp s2 : List (Fin 2)) :
    leChkTM2.step (fun _ => false) (leCfg 0 (1 :: inp) s2 (0, 0))
      = some (leCfg 0 inp (1 :: s2) (0, 0)) := by
  simp [leChkTM2, tm2EqStmtA, leCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_goto]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem leChkTM2_step_a_sep (inp s2 : List (Fin 2)) :
    leChkTM2.step (fun _ => false) (leCfg 0 (0 :: inp) s2 (0, 0))
      = some (leCfg 1 inp s2 (0, 0)) := by
  simp [leChkTM2, tm2EqStmtA, leCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
    Turing.OracleTM2.stepAux_goto]
  congr 1
  funext k
  fin_cases k <;> simp [Function.update]

theorem leChkTM2_step_b_one (inp : List (Fin 2)) (o : Fin 2)
    (s2 : List (Fin 2)) :
    leChkTM2.step (fun _ => false) (leCfg 1 (1 :: inp) s2 (o, 0))
      = some (leCfg 1 inp s2.tail (if s2 = [] then (1 : Fin 2) else o, 0)) := by
  cases hs2 : s2 with
  | nil =>
    simp [leChkTM2, tm2EqStmtB, leCfg, Turing.BoolOracleFinTM2.step_def,
      Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
      Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
      Turing.OracleTM2.stepAux_goto, hs2]
    congr 1
    funext k
    fin_cases k <;> simp [Function.update]
  | cons x xs =>
    simp [leChkTM2, tm2EqStmtB, leCfg, Turing.BoolOracleFinTM2.step_def,
      Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
      Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_pop,
      Turing.OracleTM2.stepAux_goto, hs2]
    congr 1
    funext k
    fin_cases k <;> simp [Function.update]

theorem leChkTM2_step_b_none (s2 : List (Fin 2)) (o : Fin 2) :
    leChkTM2.step (fun _ => false) (leCfg 1 [] s2 (o, 0))
      = some (leCfg 2 [] s2 (o, 1)) := by
  simp [leChkTM2, tm2EqStmtB, leCfg, Turing.BoolOracleFinTM2.step_def,
    Turing.OracleTM2.step_some, Turing.OracleTM2.stepAux_peek,
    Turing.OracleTM2.stepAux_branch, Turing.OracleTM2.stepAux_goto]

theorem leChkTM2_step_decide (s2 : List (Fin 2)) (o : Fin 2) :
    leChkTM2.step (fun _ => false) (leCfg 2 [] s2 (o, 1))
      = some (leHaltCfg [if s2 = [] then (0 : Fin 2) else 1] s2) := by
  cases hs2 : s2 with
  | nil =>
    fin_cases o <;>
      simp [leChkTM2, tm2LeStmtDecide, leCfg, leHaltCfg,
        Turing.BoolOracleFinTM2.step_def, Turing.OracleTM2.step_some,
        Turing.OracleTM2.stepAux_peek, Turing.OracleTM2.stepAux_branch,
        Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_load,
        Turing.OracleTM2.stepAux_halt, hs2] <;>
      (congr 1; funext k; fin_cases k <;> simp [Function.update])
  | cons x xs =>
    fin_cases o <;>
      simp [leChkTM2, tm2LeStmtDecide, leCfg, leHaltCfg,
        Turing.BoolOracleFinTM2.step_def, Turing.OracleTM2.step_some,
        Turing.OracleTM2.stepAux_peek, Turing.OracleTM2.stepAux_branch,
        Turing.OracleTM2.stepAux_push, Turing.OracleTM2.stepAux_load,
        Turing.OracleTM2.stepAux_halt, hs2] <;>
      (congr 1; funext k; fin_cases k <;> simp [Function.update])

/-- Phase A: count `a` onto the counter stack, consume separator. -/
theorem leChkTM2_phase_a :
    ∀ (a : Nat) (rest s2 : List (Fin 2)),
      tm2Run leChkTM2 (fun _ => false) (a + 1)
          (leCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ rest) s2 (0, 0))
        = some (leCfg 1 rest (List.replicate a (1 : Fin 2) ++ s2) (0, 0)) := by
  intro a
  induction a with
  | zero =>
    intro rest s2
    show leChkTM2.step (fun _ => false) (leCfg 0 ([0] ++ rest) s2 (0, 0)) = _
    rw [show ([0] ++ rest) = (0 : Fin 2) :: rest from rfl,
      leChkTM2_step_a_sep]
    simp
  | succ a iha =>
    intro rest s2
    have hrun : tm2Run leChkTM2 (fun _ => false) (a + 2)
          (leCfg 0 (List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest) s2 (0, 0))
        = tm2Run leChkTM2 (fun _ => false) (a + 1)
            (leCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ rest) (1 :: s2) (0, 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (a + 1) (1 : Fin 2) ++ [0] ++ rest
            = 1 :: (List.replicate a (1 : Fin 2) ++ [0] ++ rest) from rfl]
      rw [leChkTM2_step_a_one]
      rfl
    rw [hrun, iha rest (1 :: s2)]
    congr 1
    congr 1
    simp [List.replicate_succ', List.append_assoc]

/-- Phase B: decrement counter per `b` symbol, overflow flag on empty. -/
theorem leChkTM2_phase_b :
    ∀ (b : Nat) (c : List (Fin 2)) (o : Fin 2),
      tm2Run leChkTM2 (fun _ => false) (b + 1)
          (leCfg 1 (List.replicate b (1 : Fin 2)) c (o, 0))
        = some (leCfg 2 [] (c.drop b)
            ((if b ≤ c.length then o else 1), 1)) := by
  intro b
  induction b with
  | zero =>
    intro c o
    show leChkTM2.step (fun _ => false) (leCfg 1 [] c (o, 0)) = _
    rw [leChkTM2_step_b_none]
    simp
  | succ b ihb =>
    intro c o
    have hrun : tm2Run leChkTM2 (fun _ => false) (b + 2)
          (leCfg 1 (List.replicate (b + 1) (1 : Fin 2)) c (o, 0))
        = tm2Run leChkTM2 (fun _ => false) (b + 1)
            (leCfg 1 (List.replicate b (1 : Fin 2)) c.tail
              ((if c = [] then (1 : Fin 2) else o), 0)) := by
      simp only [tm2Run, Function.iterate_succ_apply, Option.bind_some]
      rw [show List.replicate (b + 1) (1 : Fin 2)
            = 1 :: List.replicate b (1 : Fin 2) from rfl]
      rw [leChkTM2_step_b_one]
      rfl
    rw [hrun, ihb c.tail (if c = [] then (1 : Fin 2) else o)]
    cases c with
    | nil => simp
    | cons x xs =>
      simp only [List.tail_cons, List.length_cons, List.drop_succ_cons]
      by_cases hb : b ≤ xs.length <;> simp [hb]

/-- TM2 ≤-checker simulation: `a + b + 3` steps, pushing `0` iff `a ≤ b`. -/
theorem tm2_leChecker_sim (a b : Nat) :
    tm2Run leChkTM2 (fun _ => false) (a + b + 3)
        (leChkTM2.initList
          (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)))
      = some (leHaltCfg [if a ≤ b then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate a (1 : Fin 2)).drop b)) := by
  have hinit : leChkTM2.initList
        (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
      = leCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          [] (0, 0) := by
    simp only [leChkTM2, Turing.BoolOracleFinTM2.initList_def, leCfg]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [hinit]
  have hA := leChkTM2_phase_a a (List.replicate b (1 : Fin 2)) []
  have hrun1 : tm2Run leChkTM2 (fun _ => false) (a + b + 3)
        (leCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          [] (0, 0))
      = tm2Run leChkTM2 (fun _ => false) (b + 2)
          (leCfg 1 (List.replicate b (1 : Fin 2))
            (List.replicate a (1 : Fin 2)) (0, 0)) := by
    have hA' : (fun oc => oc.bind (leChkTM2.step (fun _ => false)))^[a + 1]
        (some (leCfg 0 (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2))
          [] (0, 0)))
      = some (leCfg 1 (List.replicate b (1 : Fin 2))
          (List.replicate a (1 : Fin 2)) (0, 0)) := by
      simpa [tm2Run] using hA
    simp only [tm2Run]
    rw [show a + b + 3 = (b + 2) + (a + 1) from by omega,
      Function.iterate_add_apply, hA']
  rw [hrun1]
  have hB := leChkTM2_phase_b b (List.replicate a (1 : Fin 2)) 0
  have hrun2 : tm2Run leChkTM2 (fun _ => false) (b + 2)
        (leCfg 1 (List.replicate b (1 : Fin 2))
          (List.replicate a (1 : Fin 2)) (0, 0))
      = tm2Run leChkTM2 (fun _ => false) 1
          (leCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
            ((if b ≤ a then (0 : Fin 2) else 1), 1)) := by
    have hB' : (fun oc => oc.bind (leChkTM2.step (fun _ => false)))^[b + 1]
        (some (leCfg 1 (List.replicate b (1 : Fin 2))
          (List.replicate a (1 : Fin 2)) (0, 0)))
      = some (leCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
          ((if b ≤ a then (0 : Fin 2) else 1), 1)) := by
      simpa [tm2Run] using hB
    simp only [tm2Run]
    rw [show b + 2 = 1 + (b + 1) from by omega, Function.iterate_add_apply, hB']
  rw [hrun2]
  have hfin := leChkTM2_step_decide ((List.replicate a (1 : Fin 2)).drop b)
    (if b ≤ a then (0 : Fin 2) else 1)
  have hfinRun : tm2Run leChkTM2 (fun _ => false) 1
        (leCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
          ((if b ≤ a then (0 : Fin 2) else 1), 1))
      = some (leHaltCfg [if a ≤ b then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate a (1 : Fin 2)).drop b)) := by
    show leChkTM2.step (fun _ => false)
        (leCfg 2 [] ((List.replicate a (1 : Fin 2)).drop b)
          ((if b ≤ a then (0 : Fin 2) else 1), 1)) = _
    rw [hfin]
    congr 1
    by_cases hle : b ≤ a
    · by_cases hab : a = b
      · simp [hab, List.drop_replicate, hle]
      · have hne : (List.replicate a (1 : Fin 2)).drop b ≠ [] := by
          rw [List.drop_replicate]
          obtain ⟨k, hk⟩ : ∃ k, a - b = k + 1 := ⟨a - b - 1, by omega⟩
          rw [hk]
          simp
        simp [hle, hne, show ¬ a ≤ b by omega, show ¬ a - b = 0 by omega]
    · have hlt : a < b := by omega
      have hdrop : (List.replicate a (1 : Fin 2)).drop b = [] := by
        rw [List.drop_replicate, Nat.sub_eq_zero_of_le (le_of_lt hlt)]
        simp
      simp [hle, hdrop, show a ≤ b by omega]
  exact hfinRun

namespace BarrierFree

variable {S : OracleSlot}

/-- Impossibility bound: TM-constructive naturality excludes barrier
freeness. A filler must fail largeness or TM constructivity. -/
theorem not_of_isNaturalTM (h : S.toSlotData.IsNaturalTM) :
    ¬ BarrierFree S :=
  fun hb => hb.nonNatural h.isNatural

end BarrierFree

/-! ## 25. Polytime constructivity (tightening §19)

`TMConstructive` (§19) allows any fuel bound `Cost → Nat`. RR
constructivity proper is polynomial-time decidability from the truth
table. `TMConstructivePoly` tightens the bound to a polynomial in the
input size `c.1 + c.2`, mirroring FormalPapers'
`TM2ComputableInPolyTime` shape at code grade. The zero-pair property
is exhibited at this grade: the §19 addition checker runs within the
explicit quartic bound `(2(s+1)^2+1)^2+1`, `s = a+b`, by the pair
upper bound `Nat.pair_lt_max_add_one_sq`. No filler instance is
claimed; this closes the predicate-tightening residue for concrete
properties, with the filler instance still behind existence. -/

/-- Polytime TM constructivity: an `OCode` checker deciding `Qb`
within a polynomial fuel bound in the input size. -/
def TMConstructivePoly (S : SlotData) : Prop :=
  ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
        ∧ (out = 0 ↔ S.Qb c = true)

theorem TMConstructivePoly.toTMConstructive (S : SlotData)
    (h : TMConstructivePoly S) : TMConstructive S := by
  obtain ⟨chk, p, hchk⟩ := h
  exact ⟨chk, fun c => p.eval (c.1 + c.2), hchk⟩

theorem tmConstructivePoly_zeroPair (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TMConstructivePoly S := by
  refine ⟨OCode.embed addCode,
    (2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1, fun c => ?_⟩
  have hbound : Nat.pair c.1 (Nat.pair c.2 (c.1 + c.2))
        < ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (c.1 + c.2) := by
      have h1 : Nat.pair c.2 (c.1 + c.2) < (c.1 + c.2 + 1) ^ 2 := by
        have h := Nat.pair_lt_max_add_one_sq c.2 (c.1 + c.2)
        have hmax : max c.2 (c.1 + c.2) = c.1 + c.2 :=
          max_eq_right (Nat.le_add_left _ _)
        rwa [hmax] at h
      have h2 : Nat.pair c.1 (Nat.pair c.2 (c.1 + c.2))
          < (max c.1 (Nat.pair c.2 (c.1 + c.2)) + 1) ^ 2 :=
        Nat.pair_lt_max_add_one_sq _ _
      have h3 : max c.1 (Nat.pair c.2 (c.1 + c.2))
          ≤ (c.1 + c.2) + (c.1 + c.2 + 1) ^ 2 := by
        apply max_le
        · have : c.1 ≤ c.1 + c.2 := Nat.le_add_right _ _
          omega
        · omega
      have h4 : (max c.1 (Nat.pair c.2 (c.1 + c.2)) + 1) ^ 2
          ≤ (2 * (c.1 + c.2 + 1) ^ 2 + 1) ^ 2 := by
        apply Nat.pow_le_pow_left
        have hs2 : c.1 + c.2 + 1 ≤ (c.1 + c.2 + 1) ^ 2 := by
          calc c.1 + c.2 + 1 = (c.1 + c.2 + 1) * 1 := (mul_one _).symm
            _ ≤ (c.1 + c.2 + 1) * (c.1 + c.2 + 1) :=
                Nat.mul_le_mul_left _ (by omega)
            _ = (c.1 + c.2 + 1) ^ 2 := (pow_two _).symm
        omega
      have heval : ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (c.1 + c.2)
          = (2 * (c.1 + c.2 + 1) ^ 2 + 1) ^ 2 + 1 := by
        simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
      omega
  have hmain := evaln_addCode _ c.1 c.2 hbound
  have hagree := embed_evalnQ_fst_eq_evaln
    (Polynomial.eval (c.1 + c.2) ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1))
    addCode (Nat.pair c.1 c.2) (fun _ => false)
  rw [hmain] at hagree
  obtain ⟨⟨out', q⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  simp only [Prod.fst] at hout'
  subst hout'
  refine ⟨c.1 + c.2, q, hq, ?_⟩
  rw [hS c]
  omega

/-! ## 26. Translation extension: prec into the ToPartrec basis

The superset translation below (§27) initially left `prec`
translating to `none`. Mathlib's List basis already has
a prec composite (Turing.ToPartrec.Code.prec, defined there via
ix); this section proves its evaluation characterization against the
Nat-basis prec semantics (precTrans_eval): from hypotheses that the
step codes F/G agree with Nat codes cf/cg on singleton inputs,
Code.prec F G on [m, a] returns the Nat primitive recursion. The
proof mirrors Mathlib's exists_code prec case: a countdown/countup
fix loop (precStepCode, precFixStepF) with completeness by induction
on the countdown and soundness by PFun.fixInduction. The prec
constructor of `translateCodeExt` (§28, edited in place) then compiles
as Code.prec f (g after rearrangement) preceded by an input swap
[pair a m] -> [m, a]; `rfind'` was the
remaining constructor, discharged in §27
of this route. -/

def precStepCode (G : Turing.ToPartrec.Code) : Turing.ToPartrec.Code :=
  .cons .tail <|
    .cons .succ <|
      .cons (.comp .pred .tail) <|
        .cons (.comp G (.cons .id (.comp .tail .tail))) (.comp .tail (.comp .tail .tail))

set_option backward.isDefEq.respectTransparency false in
theorem precStepCode_eval {G : Turing.ToPartrec.Code} {cg : Nat.Partrec.Code}
    (hG : ∀ k ih a, G.eval [k, ih, a]
      = (Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair k ih))).map (fun m => [m]))
    (up down acc a : Nat) :
    (precStepCode G).eval [up, down, acc, a]
      = (Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair up acc))).map
          (fun z => [down, up + 1, down.pred, z, a]) := by
  apply Part.ext
  intro w
  simp only [precStepCode, Turing.ToPartrec.Code.cons_eval,
    Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.tail_eval,
    Turing.ToPartrec.Code.succ_eval, Turing.ToPartrec.Code.id_eval, Part.mem_map_iff,
    Part.mem_some_iff, Part.pure_eq_some]
  induction hcg : Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair up acc))
      using Part.induction_on with
  | hnone => simp [hcg, Part.bind_eq_bind, hG, Turing.ToPartrec.Code.pred_eval]
  | hsome z => simp [hcg, Part.bind_eq_bind, hG, Turing.ToPartrec.Code.pred_eval, eq_comm]

/-- The `PFun.fix` functional of `fix (precStepCode G)`. -/
def precFixStepF (G : Turing.ToPartrec.Code) : List Nat → Part (List Nat ⊕ List Nat) :=
  fun v => ((precStepCode G).eval v).map (fun w =>
    if w.headI = 0 then Sum.inl w.tail else Sum.inr w.tail)

set_option backward.isDefEq.respectTransparency false in
theorem precTrans_eval {F G : Turing.ToPartrec.Code} {cf cg : Nat.Partrec.Code}
    (hF : ∀ a, F.eval [a] = (Nat.Partrec.Code.eval cf a).map (fun m => [m]))
    (hG : ∀ k ih a, G.eval [k, ih, a]
      = (Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair k ih))).map (fun m => [m]))
    (m a : Nat) :
    (Turing.ToPartrec.Code.prec F G).eval [m, a]
      = (Nat.Partrec.Code.eval (.prec cf cg) (Nat.pair a m)).map (fun x => [x]) := by
  set Rec : Nat → Part Nat := fun k =>
    Nat.rec (Nat.Partrec.Code.eval cf a)
      (fun y IH => IH.bind fun i => Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair y i))) k
  have hRec0 : Rec 0 = Nat.Partrec.Code.eval cf a := rfl
  have hRecSucc : ∀ k, Rec (k + 1)
      = (Rec k).bind (fun i => Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair k i))) :=
    fun k => rfl
  have hRHS : Nat.Partrec.Code.eval (.prec cf cg) (Nat.pair a m) = Rec m := by
    simp [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair, Rec]
  have hStepF : ∀ (up down acc z : Nat),
      z ∈ Nat.Partrec.Code.eval cg (Nat.pair a (Nat.pair up acc)) →
      (if down = 0 then Sum.inl ([up + 1, down.pred, z, a] : List Nat)
       else Sum.inr ([up + 1, down.pred, z, a] : List Nat))
        ∈ precFixStepF G [up, down, acc, a] := by
    intro up down acc z hz
    simp only [precFixStepF, precStepCode_eval hG]
    refine Part.mem_map _ (Part.mem_map _ hz)
  have hpeel : ∀ (d k z : Nat), z ∈ Rec (k + d) → ∃ x, x ∈ Rec k := by
    intro d
    induction d with
    | zero => intro k z hz; exact ⟨z, hz⟩
    | succ d ih =>
      intro k z hz
      rw [show k + (d + 1) = (k + d) + 1 from by omega, hRecSucc] at hz
      obtain ⟨x, hx, _⟩ := Part.mem_bind_iff.mp hz
      exact ih k x hx
  have hcomplete : ∀ (d a₀ r z : Nat), z ∈ Rec (a₀ + d + 1) →
      r ∈ Rec a₀ → ([a₀ + d + 1, 0, z, a] : List Nat)
        ∈ PFun.fix (precFixStepF G) [a₀, d, r, a] := by
    intro d
    induction d with
    | zero =>
      intro a₀ r z hz hr
      rw [show a₀ + 0 + 1 = a₀ + 1 from by omega] at hz
      rw [hRecSucc] at hz
      obtain ⟨i, hi, hzi⟩ := Part.mem_bind_iff.mp hz
      have hir : r = i := (Part.mem_unique hi hr).symm
      subst hir
      refine PFun.mem_fix_iff.2 (Or.inl ?_)
      have h := hStepF a₀ 0 r z hzi
      simpa using h
    | succ d ihd =>
      intro a₀ r z hz hr
      obtain ⟨x1, hx1⟩ := hpeel (d + 1) (a₀ + 1) z (by
        rwa [show (a₀ + 1) + (d + 1) = a₀ + (d + 1) + 1 from by omega])
      obtain ⟨cgx, hcgx⟩ : ∃ cgx, cgx ∈ Nat.Partrec.Code.eval cg
          (Nat.pair a (Nat.pair a₀ r)) := by
        have h1 : x1 ∈ Rec (a₀ + 1) := hx1
        rw [hRecSucc] at h1
        obtain ⟨i, hi, hcg⟩ := Part.mem_bind_iff.mp h1
        have hir : r = i := (Part.mem_unique hi hr).symm
        subst hir
        exact ⟨_, hcg⟩
      have hcgxRec : cgx ∈ Rec (a₀ + 1) := by
        rw [hRecSucc]
        exact Part.mem_bind hr hcgx
      refine PFun.mem_fix_iff.2 (Or.inr ⟨[a₀ + 1, d, cgx, a], ?_, ?_⟩)
      · have h := hStepF a₀ (d + 1) r cgx hcgx
        simpa using h
      · have hz' : z ∈ Rec ((a₀ + 1) + d + 1) := by
          rw [show (a₀ + 1) + d + 1 = a₀ + (d + 1) + 1 from by omega]
          exact hz
        have h := ihd (a₀ + 1) cgx z hz' hcgxRec
        rwa [show a₀ + 1 + d + 1 = a₀ + (d + 1) + 1 from by omega] at h
  have hsound : ∀ (v s : List Nat), s ∈ PFun.fix (precFixStepF G) v →
      ∀ (a₀ d r : Nat), v = [a₀, d, r, a] → r ∈ Rec a₀ →
        ∃ z, s = [a₀ + d + 1, 0, z, a] ∧ z ∈ Rec (a₀ + d + 1) := by
    intro v s hs
    refine PFun.fixInduction hs (fun v₁ hv₁ ih a₀ d r hv0 hr => ?_)
    subst hv0
    obtain hcase | ⟨v', hv'mem, _⟩ := PFun.mem_fix_iff.1 hv₁
    · -- exit case
      simp only [precFixStepF] at hcase
      obtain ⟨w, hw, hws⟩ := (Part.mem_map_iff _).mp hcase
      rw [precStepCode_eval hG] at hw
      obtain ⟨z, hzcg, rfl⟩ := (Part.mem_map_iff _).mp hw
      by_cases hd : d = 0
      · subst hd
        simp only [List.headI_cons, if_true, List.tail_cons, Sum.inl.injEq] at hws
        refine ⟨z, ?_, ?_⟩
        · rw [← hws]; simp
        · rw [show a₀ + 0 + 1 = a₀ + 1 from by omega, hRecSucc]
          exact Part.mem_bind hr hzcg
      · simp [hd] at hws
    · -- step case
      simp only [precFixStepF] at hv'mem
      obtain ⟨w, hw, hws⟩ := (Part.mem_map_iff _).mp hv'mem
      rw [precStepCode_eval hG] at hw
      obtain ⟨z, hzcg, rfl⟩ := (Part.mem_map_iff _).mp hw
      by_cases hd : d = 0
      · subst hd
        simp at hws
      · have hzRec : z ∈ Rec (a₀ + 1) := by
          rw [hRecSucc]; exact Part.mem_bind hr hzcg
        simp only [List.headI_cons, if_neg hd, List.tail_cons, Sum.inr.injEq] at hws
        rw [Nat.pred_eq_sub_one] at hws
        obtain ⟨z', hs', hz'⟩ := ih _ hv'mem (a₀ + 1) (d - 1) z hws.symm hzRec
        rw [show a₀ + 1 + (d - 1) + 1 = a₀ + d + 1 by omega] at hs' hz'
        exact ⟨z', hs', hz'⟩
  cases m with
  | zero =>
    rw [hRHS, hRec0]
    induction hcf : Nat.Partrec.Code.eval cf a using Part.induction_on with
    | hnone => simp [Turing.ToPartrec.Code.prec, hF, hcf]
    | hsome y => simp [Turing.ToPartrec.Code.prec, hF, hcf]
  | succ m =>
    rw [hRHS]
    apply Part.ext
    intro w
    simp only [Part.mem_map_iff]
    constructor
    · intro hw
      simp [Turing.ToPartrec.Code.prec, hF, Part.bind_eq_bind] at hw
      obtain ⟨a₁, a₂, ⟨ha₁, ha₂⟩, rfl⟩ := hw
      have ha₂' : a₂ ∈ PFun.fix (precFixStepF G) [0, m, a₁, a] := by
        convert ha₂ using 2
        funext v
        simp [precFixStepF, precStepCode, Turing.ToPartrec.Code.cons_eval,
          Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.tail_eval,
          Turing.ToPartrec.Code.succ_eval, Turing.ToPartrec.Code.pred_eval,
          Turing.ToPartrec.Code.id_eval, Part.map_bind, Part.bind_map]
      have ha₁' : a₁ ∈ Rec 0 := ha₁
      obtain ⟨z, hs2, hz⟩ := hsound [0, m, a₁, a] a₂ ha₂' 0 m a₁ rfl ha₁'
      rw [zero_add] at hz
      refine ⟨z, hz, ?_⟩
      rw [hs2]
      simp
    · rintro ⟨z, hz, rfl⟩
      simp [Turing.ToPartrec.Code.prec, hF, Part.bind_eq_bind]
      have hz0 : z ∈ Rec (0 + (m + 1)) := by rw [zero_add]; exact hz
      obtain ⟨cfx, hcfx⟩ := hpeel (m + 1) 0 z hz0
      have hz' : z ∈ Rec (0 + m + 1) := by rw [zero_add]; exact hz
      have hcfx' : cfx ∈ Rec 0 := hcfx
      have hmem : ([0 + m + 1, 0, z, a] : List Nat)
          ∈ PFun.fix (precFixStepF G) [0, m, cfx, a] :=
        hcomplete m 0 cfx z hz' hcfx'
      refine ⟨cfx, [0 + m + 1, 0, z, a], ⟨hcfx, ?_⟩, ?_⟩
      · convert hmem using 2
        funext v
        simp [precFixStepF, precStepCode, Turing.ToPartrec.Code.cons_eval,
          Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.tail_eval,
          Turing.ToPartrec.Code.succ_eval, Turing.ToPartrec.Code.pred_eval,
          Turing.ToPartrec.Code.id_eval, Part.map_bind, Part.bind_map]
      · simp

/-! ## 28. Translation extension: left/right/pair into the ToPartrec basis

§22 translated the zero/succ/comp fragment (partial, `none` elsewhere).
This section extends the fragment with the three arithmetic primitives
`left`, `right`, `pair`, as a superset translation `translateCodeExt`
(§22's translation is retained unchanged). The primitives are obtained
as fixed List-basis codes via Mathlib's `Turing.ToPartrec.Code.exists_code`
applied to the primitive-recursive unpair/pair functions
(`Primrec.unpair`, `Primrec₂.natPair`, through
`Nat.Partrec'.of_prim`): chosen once by `Classical.choose`, with proved
singleton-input evaluations. The `pair` constructor then compiles as
`pairNatCode ∘ cons f g`. Correctness: on singleton inputs, evaluation
commutes with `translateCodeExt` (`eval_translateCodeExt`), by the §22
case pattern plus the new primitive cases and the `prec` case (§26).
The last constructor, `rfind'`, was added in §27, where the translation
is shown total and composed with `tr_eval`; once the translation is
total on a code, `Turing.PartrecToTM2.tr_eval` gives TM2 execution
simulation from `eval_translateCodeExt`. -/

theorem exists_unpairFstCode : ∃ c : Turing.ToPartrec.Code,
    ∀ n, c.eval [n] = Part.some [n.unpair.1] := by
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code
    (f := fun v : List.Vector Nat 1 => ((v.head.unpair.1 : Nat) : Part Nat))
    (Nat.Partrec'.of_prim
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.vector_head)))
  refine ⟨c, fun n => ?_⟩
  have h := hc ⟨[n], rfl⟩
  have hhead : List.Vector.head (⟨[n], rfl⟩ : List.Vector Nat 1) = n := rfl
  simpa [hhead] using h

theorem exists_unpairSndCode : ∃ c : Turing.ToPartrec.Code,
    ∀ n, c.eval [n] = Part.some [n.unpair.2] := by
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code
    (f := fun v : List.Vector Nat 1 => ((v.head.unpair.2 : Nat) : Part Nat))
    (Nat.Partrec'.of_prim
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.vector_head)))
  refine ⟨c, fun n => ?_⟩
  have h := hc ⟨[n], rfl⟩
  have hhead : List.Vector.head (⟨[n], rfl⟩ : List.Vector Nat 1) = n := rfl
  simpa [hhead] using h

theorem exists_pairNatCode : ∃ c : Turing.ToPartrec.Code,
    ∀ a b, c.eval [a, b] = Part.some [Nat.pair a b] := by
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code
    (f := fun v : List.Vector Nat 2 => ((Nat.pair v.head v.tail.head : Nat) : Part Nat))
    (Nat.Partrec'.of_prim
      (Primrec.comp Primrec₂.natPair
        (Primrec.vector_head.pair (Primrec.vector_head.comp Primrec.vector_tail))))
  refine ⟨c, fun a b => ?_⟩
  have h := hc ⟨[a, b], rfl⟩
  have h1 : List.Vector.head (⟨[a, b], rfl⟩ : List.Vector Nat 2) = a := rfl
  have h2 : List.Vector.head (List.Vector.tail (⟨[a, b], rfl⟩ : List.Vector Nat 2)) = b := rfl
  simpa [h1, h2] using h

/-- Fixed List-basis code for left unpairing on singleton inputs. -/
noncomputable def unpairFstCode : Turing.ToPartrec.Code :=
  Classical.choose exists_unpairFstCode

theorem unpairFstCode_eval (n : Nat) :
    unpairFstCode.eval [n] = Part.some [n.unpair.1] :=
  Classical.choose_spec exists_unpairFstCode n

/-- Fixed List-basis code for right unpairing on singleton inputs. -/
noncomputable def unpairSndCode : Turing.ToPartrec.Code :=
  Classical.choose exists_unpairSndCode

theorem unpairSndCode_eval (n : Nat) :
    unpairSndCode.eval [n] = Part.some [n.unpair.2] :=
  Classical.choose_spec exists_unpairSndCode n

/-- Fixed List-basis code for `Nat.pair` on two-element inputs. -/
noncomputable def pairNatCode : Turing.ToPartrec.Code :=
  Classical.choose exists_pairNatCode

theorem pairNatCode_eval (a b : Nat) :
    pairNatCode.eval [a, b] = Part.some [Nat.pair a b] :=
  Classical.choose_spec exists_pairNatCode a b

/-- Rearrangement for the `prec` step: `[k, ih, a]` to
`[Nat.pair a (Nat.pair k ih)]`, via element getters and `pairNatCode`. -/
noncomputable def precRearrCode : Turing.ToPartrec.Code :=
  .comp pairNatCode (.cons (.comp .head (.comp .tail .tail))
    (.comp pairNatCode (.cons .head (.comp .head .tail))))

set_option backward.isDefEq.respectTransparency false in
theorem precRearrCode_eval (k ih a : Nat) :
    precRearrCode.eval [k, ih, a] = Part.some [Nat.pair a (Nat.pair k ih)] := by
  simp [precRearrCode, Turing.ToPartrec.Code.cons_eval,
    Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.head_eval,
    Turing.ToPartrec.Code.tail_eval, pairNatCode_eval]

/-- Input swap for the `prec` translation: `[n]` to
`[n.unpair.2, n.unpair.1]`. -/
noncomputable def precInputSwapCode : Turing.ToPartrec.Code :=
  .cons (.comp unpairSndCode .head) (.comp unpairFstCode .head)

set_option backward.isDefEq.respectTransparency false in
theorem precInputSwapCode_eval (n : Nat) :
    precInputSwapCode.eval [n] = Part.some [n.unpair.2, n.unpair.1] := by
  simp [precInputSwapCode, Turing.ToPartrec.Code.cons_eval,
    Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.head_eval,
    unpairSndCode_eval, unpairFstCode_eval]


/-! ## 27. Translation extension: rfind' into the ToPartrec basis

The last constructor: `rfind'` (unbounded search from a starting value)
compiles to a `fix` loop over `[n, a]` states (`rfindStepCode`,
`rfindFixStepF`) that tests `cf (pair a n)`, exits with `[n+1, a]` on
zero (then `pred` gives `[n]`), and increments otherwise, started from
`[m, a]` by `precInputSwapCode` (§27's swap). `rfindTrans_eval` proves
agreement with Nat `rfind'` via `Nat.mem_rfind`: completeness by
induction on the found index, soundness by `PFun.fixInduction` with
the nonzero-test invariant. With this case wired into
`translateCodeExt` (§28, edited in place), the translation is total:
every `Nat.Partrec.Code` constructor translates, and
`eval_translateCodeExt` gives singleton-input agreement for every
code. Composing with Mathlib's `Turing.PartrecToTM2.tr_eval` then
yields a TM2 execution simulation for every Nat code: the translated
List-basis code evaluated on `[n]` reaches, under `tr`, the output
`[eval c n]` whenever the latter is defined. -/

noncomputable def rfindTestCode (F : Turing.ToPartrec.Code) : Turing.ToPartrec.Code :=
  .comp F (.comp pairNatCode (.cons (.comp .head .tail) .head))

noncomputable def rfindStepCode (F : Turing.ToPartrec.Code) : Turing.ToPartrec.Code :=
  .cons (rfindTestCode F) (.cons .succ .tail)

noncomputable def rfindFixStepF (F : Turing.ToPartrec.Code) : List Nat → Part (List Nat ⊕ List Nat) :=
  fun v => ((rfindStepCode F).eval v).map (fun w =>
    if w.headI = 0 then Sum.inl w.tail else Sum.inr w.tail)

noncomputable def rfindCode (F : Turing.ToPartrec.Code) : Turing.ToPartrec.Code :=
  .comp .pred (.comp (.fix (rfindStepCode F)) precInputSwapCode)

set_option backward.isDefEq.respectTransparency false in
theorem rfindTestCode_eval {F : Turing.ToPartrec.Code} {cf : Nat.Partrec.Code}
    (hF : ∀ x, F.eval [x] = (Nat.Partrec.Code.eval cf x).map (fun y => [y]))
    (n a : Nat) :
    (rfindTestCode F).eval [n, a]
      = (Nat.Partrec.Code.eval cf (Nat.pair a n)).map (fun y => [y]) := by
  have hinner : (Turing.ToPartrec.Code.comp pairNatCode
        (.cons (.comp .head .tail) .head)).eval [n, a]
      = Part.some [Nat.pair a n] := by
    simp [Turing.ToPartrec.Code.cons_eval, Turing.ToPartrec.Code.comp_eval,
      Turing.ToPartrec.Code.head_eval, Turing.ToPartrec.Code.tail_eval,
      pairNatCode_eval]
  simp only [rfindTestCode, Turing.ToPartrec.Code.comp_eval, hinner]
  exact (Part.bind_some _ _).trans (hF _)

set_option backward.isDefEq.respectTransparency false in
theorem rfindStepCode_eval {F : Turing.ToPartrec.Code} {cf : Nat.Partrec.Code}
    (hF : ∀ x, F.eval [x] = (Nat.Partrec.Code.eval cf x).map (fun y => [y]))
    (n a : Nat) :
    (rfindStepCode F).eval [n, a]
      = (Nat.Partrec.Code.eval cf (Nat.pair a n)).map (fun t => [t, n + 1, a]) := by
  apply Part.ext
  intro w
  simp only [rfindStepCode, Turing.ToPartrec.Code.cons_eval,
    Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.succ_eval,
    Turing.ToPartrec.Code.tail_eval, Part.mem_bind_iff, Part.mem_map_iff,
    Part.mem_some_iff, Part.pure_eq_some, rfindTestCode_eval hF]
  induction hcf : Nat.Partrec.Code.eval cf (Nat.pair a n) using Part.induction_on with
  | hnone => simp [hcf, Part.bind_eq_bind]
  | hsome t => simp [hcf, Part.bind_eq_bind, eq_comm]

set_option backward.isDefEq.respectTransparency false in
theorem rfindTrans_eval {F : Turing.ToPartrec.Code} {cf : Nat.Partrec.Code}
    (hF : ∀ x, F.eval [x] = (Nat.Partrec.Code.eval cf x).map (fun y => [y]))
    (a m : Nat) :
    (rfindCode F).eval [Nat.pair a m]
      = (Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a m)).map (fun x => [x]) := by
  have hRHS : Nat.Partrec.Code.eval (.rfind' cf) (Nat.pair a m)
      = (Nat.rfind fun n => (fun mm => mm = 0)
          <$> Nat.Partrec.Code.eval cf (Nat.pair a (n + m))).map (· + m) := by
    simp [Nat.Partrec.Code.eval, Nat.unpaired, Nat.unpair_pair]
  have hStepF : ∀ (n t : Nat), t ∈ Nat.Partrec.Code.eval cf (Nat.pair a n) →
      (if t = 0 then Sum.inl ([n + 1, a] : List Nat)
       else Sum.inr ([n + 1, a] : List Nat)) ∈ rfindFixStepF F [n, a] := by
    intro n t ht
    simp only [rfindFixStepF, rfindStepCode_eval hF]
    refine Part.mem_map _ (Part.mem_map _ ht)
  have hcomplete : ∀ (k m : Nat),
      (∀ i, i < k → ∃ t ∈ Nat.Partrec.Code.eval cf (Nat.pair a (i + m)), t ≠ 0) →
      (0 ∈ Nat.Partrec.Code.eval cf (Nat.pair a (k + m))) →
      ([k + m + 1, a] : List Nat) ∈ PFun.fix (rfindFixStepF F) [m, a] := by
    intro k
    induction k with
    | zero =>
      intro m _ h0
      rw [zero_add] at h0
      refine PFun.mem_fix_iff.2 (Or.inl ?_)
      have h := hStepF m 0 h0
      rw [show (0 : Nat) + m + 1 = m + 1 from by omega]
      simpa using h
    | succ k ihk =>
      intro m hne h0
      obtain ⟨t, ht, ht0⟩ := hne 0 (Nat.succ_pos k)
      rw [zero_add] at ht
      refine PFun.mem_fix_iff.2 (Or.inr ⟨[m + 1, a], ?_, ?_⟩)
      · have h := hStepF m t ht
        simpa [ht0] using h
      · have hne' : ∀ i, i < k → ∃ t ∈ Nat.Partrec.Code.eval cf (Nat.pair a (i + (m + 1))), t ≠ 0 := by
          intro i hi
          obtain ⟨t, ht, ht0⟩ := hne (i + 1) (by omega)
          rw [show i + (m + 1) = (i + 1) + m from by omega]
          exact ⟨t, ht, ht0⟩
        have h0' : 0 ∈ Nat.Partrec.Code.eval cf (Nat.pair a (k + (m + 1))) := by
          rw [show k + (m + 1) = (k + 1) + m from by omega]
          exact h0
        have hmem := ihk (m + 1) hne' h0'
        rwa [show k + (m + 1) + 1 = (k + 1) + m + 1 from by omega] at hmem
  have hsound : ∀ (v s : List Nat), s ∈ PFun.fix (rfindFixStepF F) v →
      ∀ (n : Nat), v = [n, a] → m ≤ n →
        (∀ i, m ≤ i → i < n → ∃ t ∈ Nat.Partrec.Code.eval cf (Nat.pair a i), t ≠ 0) →
        ∃ n', s = [n' + 1, a] ∧ 0 ∈ Nat.Partrec.Code.eval cf (Nat.pair a n')
          ∧ m ≤ n' ∧ (∀ i, m ≤ i → i < n' →
              ∃ t ∈ Nat.Partrec.Code.eval cf (Nat.pair a i), t ≠ 0) := by
    intro v s hs
    refine PFun.fixInduction hs (fun v₁ hv₁ ih n hv0 hmn hinv => ?_)
    subst hv0
    obtain hcase | ⟨v', hv'mem, _⟩ := PFun.mem_fix_iff.1 hv₁
    · simp only [rfindFixStepF] at hcase
      obtain ⟨w, hw, hws⟩ := (Part.mem_map_iff _).mp hcase
      rw [rfindStepCode_eval hF] at hw
      obtain ⟨t, ht, rfl⟩ := (Part.mem_map_iff _).mp hw
      by_cases ht0 : t = 0
      · subst ht0
        simp only [List.headI_cons, ite_true, List.tail_cons, Sum.inl.injEq] at hws
        exact ⟨n, hws.symm, ht, hmn, hinv⟩
      · simp [ht0] at hws
    · simp only [rfindFixStepF] at hv'mem
      obtain ⟨w, hw, hws⟩ := (Part.mem_map_iff _).mp hv'mem
      rw [rfindStepCode_eval hF] at hw
      obtain ⟨t, ht, rfl⟩ := (Part.mem_map_iff _).mp hw
      by_cases ht0 : t = 0
      · subst ht0
        simp at hws
      · simp only [List.headI_cons, if_neg ht0, List.tail_cons, Sum.inr.injEq] at hws
        have hinv' : ∀ i, m ≤ i → i < n + 1 →
            ∃ t ∈ Nat.Partrec.Code.eval cf (Nat.pair a i), t ≠ 0 := by
          intro i hi1 hi2
          by_cases hin : i < n
          · exact hinv i hi1 hin
          · have hieq : i = n := by omega
            subst hieq
            exact ⟨t, ht, ht0⟩
        obtain ⟨n', hs', h0', hmn', hinv''⟩ := ih _ hv'mem (n + 1) hws.symm
          (le_trans hmn (Nat.le_succ n)) hinv'
        exact ⟨n', hs', h0', hmn', hinv''⟩
  rw [hRHS]
  apply Part.ext
  intro w
  simp only [Part.mem_map_iff]
  constructor
  · intro hw
    simp [rfindCode, precInputSwapCode_eval, Nat.unpair_pair,
      Turing.ToPartrec.Code.fix_eval, Part.bind_eq_bind] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    have hs' : s ∈ PFun.fix (rfindFixStepF F) [m, a] := hs
    obtain ⟨n', hs'eq, h0', hmn', hinv'⟩ := hsound [m, a] s hs' m rfl (le_refl m)
      (fun i hi1 hi2 => False.elim (Nat.lt_irrefl m (lt_of_le_of_lt hi1 hi2)))
    have hk : n' - m ∈ Nat.rfind (fun n => (fun mm => mm = 0)
        <$> Nat.Partrec.Code.eval cf (Nat.pair a (n + m))) := by
      apply Nat.mem_rfind.mpr
      constructor
      · apply (Part.mem_map_iff _).mpr
        refine ⟨0, ?_, rfl⟩
        rwa [Nat.sub_add_cancel hmn']
      · intro i hi
        obtain ⟨t, ht, ht0⟩ := hinv' (i + m) (by omega) (by omega)
        exact (Part.mem_map_iff _).mpr ⟨t, ht, by simp [ht0]⟩
    refine ⟨n', ⟨n' - m, hk, by omega⟩, ?_⟩
    rw [hs'eq]
    simp
  · rintro ⟨z, ⟨k, hk, rfl⟩, rfl⟩
    simp [rfindCode, precInputSwapCode_eval, Nat.unpair_pair,
      Turing.ToPartrec.Code.fix_eval, Part.bind_eq_bind]
    obtain ⟨htrue, hfalse⟩ := Nat.mem_rfind.mp hk
    obtain ⟨t, ht, ht_eq⟩ := (Part.mem_map_iff _).mp htrue
    have ht0 : t = 0 := of_decide_eq_true ht_eq
    subst ht0
    have hne : ∀ i, i < k → ∃ t ∈ Nat.Partrec.Code.eval cf (Nat.pair a (i + m)), t ≠ 0 := by
      intro i hi
      obtain ⟨t, ht, ht_eq⟩ := (Part.mem_map_iff _).mp (hfalse hi)
      refine ⟨t, ht, ?_⟩
      intro hteq0
      subst hteq0
      simp at ht_eq
    have hmem := hcomplete k m hne ht
    refine ⟨[k + m + 1, a], ?_, ?_⟩
    · convert hmem using 2
      funext v
      simp [rfindFixStepF]
    · simp


/-- Pair-combinator correctness: `pairNatCode ∘ cons f g` on a singleton
input pairs the outputs of `f` and `g`, whenever `f`/`g` agree with the
Nat-basis codes `cf`/`cg` on that input. -/
theorem eval_pairNatTrans {f g : Turing.ToPartrec.Code}
    {cf cg : Nat.Partrec.Code} {n : Nat}
    (hf : f.eval [n] = (Nat.Partrec.Code.eval cf n).map (fun m => [m]))
    (hg : g.eval [n] = (Nat.Partrec.Code.eval cg n).map (fun m => [m])) :
    (Turing.ToPartrec.Code.comp pairNatCode
        (Turing.ToPartrec.Code.cons f g)).eval [n]
      = (Nat.Partrec.Code.eval (.pair cf cg) n).map (fun m => [m]) := by
  simp only [Turing.ToPartrec.Code.comp_eval, Turing.ToPartrec.Code.cons_eval, hf, hg,
    Nat.Partrec.Code.eval]
  induction hcf : Nat.Partrec.Code.eval cf n using Part.induction_on with
  | hnone =>
    simp [Seq.seq]
    show Part.none.bind pairNatCode.eval = Part.none
    exact Part.bind_none _
  | hsome x =>
    induction hcg : Nat.Partrec.Code.eval cg n using Part.induction_on with
    | hnone =>
      simp [Seq.seq]
      show Part.none.bind pairNatCode.eval = Part.none
      exact Part.bind_none _
    | hsome y =>
      simp [Seq.seq]
      show (Part.some [x, y]).bind pairNatCode.eval = Part.some [Nat.pair x y]
      exact (Part.bind_some [x, y] pairNatCode.eval).trans (pairNatCode_eval x y)

/-- Superset translation: §22's fragment plus `left`, `right`, `pair`
(§27), `prec` (§26), and `rfind'` (§27). The translation is total:
every constructor translates. -/
noncomputable def translateCodeExt : Nat.Partrec.Code → Option Turing.ToPartrec.Code
  | .zero => some (.comp .zero' .tail)
  | .succ => some .succ
  | .left => some unpairFstCode
  | .right => some unpairSndCode
  | .pair cf cg =>
    (translateCodeExt cf).bind fun f =>
      (translateCodeExt cg).map fun g =>
        .comp pairNatCode (.cons f g)
  | .comp cf cg =>
    (translateCodeExt cf).bind fun f =>
      (translateCodeExt cg).map fun g => .comp f g
  | .prec cf cg =>
    (translateCodeExt cf).bind fun f =>
      (translateCodeExt cg).map fun g =>
        Turing.ToPartrec.Code.comp
          (Turing.ToPartrec.Code.prec f
            (Turing.ToPartrec.Code.comp g precRearrCode)) precInputSwapCode
  | .rfind' cf =>
    (translateCodeExt cf).map fun f => rfindCode f

theorem eval_translateCodeExt :
    ∀ (c : Nat.Partrec.Code) (tc : Turing.ToPartrec.Code),
      translateCodeExt c = some tc → ∀ n,
        Turing.ToPartrec.Code.eval tc [n]
          = (Nat.Partrec.Code.eval c n).map (fun m => [m]) := by
  intro c
  induction c with
  | zero =>
    intro tc htc n
    simp [translateCodeExt] at htc
    subst htc
    simp only [Turing.ToPartrec.Code.eval, Nat.Partrec.Code.eval,
      Turing.ToPartrec.Code.eval, Part.map_some]
    simp [Part.pure_eq_some, Part.bind_some, Part.map_some]
    show Part.some [0] = Part.map (fun m => [m]) (Part.some 0)
    simp
  | succ =>
    intro tc htc n
    simp [translateCodeExt] at htc
    subst htc
    simp [Turing.ToPartrec.Code.eval, Nat.Partrec.Code.eval]
  | left =>
    intro tc htc n
    simp [translateCodeExt] at htc
    subst htc
    simp [Nat.Partrec.Code.eval, unpairFstCode_eval]
  | right =>
    intro tc htc n
    simp [translateCodeExt] at htc
    subst htc
    simp [Nat.Partrec.Code.eval, unpairSndCode_eval]
  | pair cf cg ihf ihg =>
    intro tc htc n
    simp only [translateCodeExt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htc
    obtain ⟨f, hf, g, hg, rfl⟩ := htc
    exact eval_pairNatTrans (ihf f hf n) (ihg g hg n)
  | comp cf cg ihf ihg =>
    intro tc htc n
    simp only [translateCodeExt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htc
    obtain ⟨f, hf, g, hg, rfl⟩ := htc
    have e1 := ihf f hf
    have e2 := ihg g hg
    simp only [Turing.ToPartrec.Code.eval, Nat.Partrec.Code.eval]
    rw [e2]
    induction hcg : cg.eval n using Part.induction_on with
    | hnone =>
      show (Part.map (fun m => [m]) Part.none).bind f.eval
          = Part.map (fun m => [m]) (Part.none.bind cf.eval)
      have h1 : (Part.map (fun m => [m]) Part.none).bind f.eval = Part.none :=
        (congrArg (fun p : Part (List Nat) => p.bind f.eval)
          (Part.map_none (fun m => [m]))).trans (Part.bind_none f.eval)
      have h2 : Part.map (fun m => [m]) (Part.none.bind cf.eval) = Part.none :=
        (congrArg (Part.map (fun m => [m])) (Part.bind_none cf.eval)).trans
          (Part.map_none (fun m => [m]))
      exact h1.trans h2.symm
    | hsome m =>
      show (Part.map (fun m => [m]) (Part.some m)).bind f.eval
          = Part.map (fun m => [m]) ((Part.some m).bind cf.eval)
      have h1 : (Part.map (fun m => [m]) (Part.some m)).bind f.eval
          = f.eval [m] :=
        (congrArg (fun p : Part (List Nat) => p.bind f.eval)
          (Part.map_some (fun m => [m]) m)).trans (Part.bind_some [m] f.eval)
      have h2 : Part.map (fun m => [m]) ((Part.some m).bind cf.eval)
          = Part.map (fun m => [m]) (cf.eval m) :=
        congrArg (Part.map (fun m => [m])) (Part.bind_some m cf.eval)
      exact h1.trans ((e1 m).trans h2.symm)
  | prec cf cg ihf ihg =>
    intro tc htc n
    simp only [translateCodeExt, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htc
    obtain ⟨f, hf, g, hg, rfl⟩ := htc
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
      ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
    have hT : ∀ k ih a', (Turing.ToPartrec.Code.comp g precRearrCode).eval [k, ih, a']
        = (Nat.Partrec.Code.eval cg (Nat.pair a' (Nat.pair k ih))).map
            (fun x => [x]) := by
      intro k ih a'
      simp only [Turing.ToPartrec.Code.comp_eval, precRearrCode_eval]
      show (Part.some [Nat.pair a' (Nat.pair k ih)]).bind g.eval = _
      exact (Part.bind_some _ _).trans (ihg g hg _)
    have hS := precInputSwapCode_eval (Nat.pair a m)
    simp only [Nat.unpair_pair] at hS
    simp only [Turing.ToPartrec.Code.comp_eval, hS]
    exact (Part.bind_some [m, a] _).trans
      (precTrans_eval (fun a' => ihf f hf a') hT m a)
  | rfind' cf ihf =>
    intro tc htc n
    simp only [translateCodeExt, Option.map_eq_some_iff] at htc
    obtain ⟨f, hf, rfl⟩ := htc
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
      ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
    exact rfindTrans_eval (fun x => ihf f hf x) a m

/-- The superset translation is total: every Nat code translates. -/
theorem translateCodeExt_total : ∀ c : Nat.Partrec.Code,
    ∃ tc, translateCodeExt c = some tc := by
  intro c
  induction c with
  | zero => exact ⟨_, rfl⟩
  | succ => exact ⟨_, rfl⟩
  | left => exact ⟨_, rfl⟩
  | right => exact ⟨_, rfl⟩
  | pair cf cg ihf ihg =>
    obtain ⟨f, hf⟩ := ihf
    obtain ⟨g, hg⟩ := ihg
    exact ⟨.comp pairNatCode (.cons f g), by simp [translateCodeExt, hf, hg]⟩
  | comp cf cg ihf ihg =>
    obtain ⟨f, hf⟩ := ihf
    obtain ⟨g, hg⟩ := ihg
    exact ⟨.comp f g, by simp [translateCodeExt, hf, hg]⟩
  | prec cf cg ihf ihg =>
    obtain ⟨f, hf⟩ := ihf
    obtain ⟨g, hg⟩ := ihg
    exact ⟨Turing.ToPartrec.Code.comp
      (Turing.ToPartrec.Code.prec f
        (Turing.ToPartrec.Code.comp g precRearrCode)) precInputSwapCode,
      by simp [translateCodeExt, hf, hg]⟩
  | rfind' cf ihf =>
    obtain ⟨f, hf⟩ := ihf
    exact ⟨rfindCode f, by simp [translateCodeExt, hf]⟩

/-- TM2 execution simulation, complete: for every Nat code and input
there is a List-basis translation whose Mathlib TM2 compilation
(`PartrecToTM2.tr`) evaluates, from `init tc [n]`, to the halted
configuration carrying `[eval c n]` whenever the latter is defined.
This is route (b) of the simulation-completeness item, closed:
translation (§§22/26/27/28) composed with `tr_eval`. -/
theorem tm2_execute_translateCodeExt (c : Nat.Partrec.Code) (n : Nat) :
    ∃ tc : Turing.ToPartrec.Code,
      StateTransition.eval (Turing.TM2.step Turing.PartrecToTM2.tr)
          (Turing.PartrecToTM2.init tc [n])
        = Turing.PartrecToTM2.halt
            <$> (Nat.Partrec.Code.eval c n).map (fun mm => [mm]) := by
  obtain ⟨tc, htc⟩ := translateCodeExt_total c
  refine ⟨tc, ?_⟩
  rw [Turing.PartrecToTM2.tr_eval, eval_translateCodeExt c tc htc n]

/-! ## Axiom audit (0 sorryAx everywhere; core none/propext, §§11-28 standard trio - see header) -/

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
#print axioms embed_eval_independent
#print axioms clocked_query
#print axioms barrierFree_requires_nonfactoring_algebraic_access
#print axioms TMBarrierSlot.tm_code_all
#print axioms SlotData.isNatural_iff_large
#print axioms BarrierFree.requires_oracle_dependent_cost
#print axioms stepAux_independent_of_queryFree
#print axioms TM2QueryFree.step_independent
#print axioms TM2ClockedIn.mono
#print axioms TM2QueryFree.clockedIn_transfer
#print axioms stepAuxQ_fst
#print axioms stepAuxQ_count_zero_of_queryFree
#print axioms tmStepQ_fst
#print axioms SlotData.IsNaturalTM.isNatural
#print axioms BarrierFree.not_large
#print axioms BarrierFree.not_barrierFree_of_algCost_oracle_independent
#print axioms OCode.queryFree_embed
#print axioms queryFree_eval_independent
#print axioms embed_evalnQ_fst_eq_evaln
#print axioms TMConstructive.of_code
#print axioms BarrierFree.summary
#print axioms queryFree_evalnQ_fst_eq_evaln_erase
#print axioms TMConstructive.of_eval_code
#print axioms BarrierFree.not_of_alg_factorization
#print axioms tm2_zero_sim
#print axioms tm2_succ_sim
#print axioms evaln_addCode
#print axioms tmConstructive_zeroPair
#print axioms checkerTM2_phase_a
#print axioms checkerTM2_phase_b
#print axioms tm2_checker_zeroPair
#print axioms eval_translateCode
#print axioms tm2_comp_succ_succ_sim
#print axioms BarrierFree.not_of_costO_oracle_independent
#print axioms eqChkTM2_phase_a
#print axioms eqChkTM2_phase_b
#print axioms tm2_eqChecker_sim
#print axioms leChkTM2_phase_a
#print axioms leChkTM2_phase_b
#print axioms tm2_leChecker_sim
#print axioms BarrierFree.not_of_isNaturalTM
#print axioms TMConstructivePoly.toTMConstructive
#print axioms tmConstructivePoly_zeroPair
#print axioms exists_unpairFstCode
#print axioms exists_unpairSndCode
#print axioms exists_pairNatCode
#print axioms unpairFstCode_eval
#print axioms unpairSndCode_eval
#print axioms pairNatCode_eval
#print axioms eval_pairNatTrans
#print axioms eval_translateCodeExt
#print axioms precStepCode_eval
#print axioms precTrans_eval
#print axioms precRearrCode_eval
#print axioms precInputSwapCode_eval
#print axioms rfindTestCode_eval
#print axioms rfindStepCode_eval
#print axioms rfindTrans_eval
#print axioms translateCodeExt_total
#print axioms tm2_execute_translateCodeExt

end SlotIIAtom
