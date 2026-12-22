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
  §§11-42 evaluation/transfer lemmas: the project-standard trio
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

/-! ## 29. Checker bridges: poly-grade of_code and query-free erase route

Merged from the standalone CheckerBridges module (WATSON loops
13c-01..06, papers/loop_slotii_subgaps_watson13c_NN.md). The
INVENTED/CONDITIONAL labels from that module are preserved verbatim
in meaning in S29-S34 below. No filler is exhibited and no existence
is claimed anywhere in S29-S34; concrete-property exhibits only.
The lone remaining conditional obligation is the universal
TM2SimByOCode simulation hypothesis (S32), owed by a general
TM2-to-OCode simulation theorem. -/


/-- Erasure after embedding is the identity on Mathlib codes: embed codes
contain no `query`, so `OCode.erase` (which maps `query` to zero) undo
the embedding constructor by constructor. -/
theorem OCode.erase_embed : ∀ c : Nat.Partrec.Code, (OCode.embed c).erase = c := by
  intro c
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair cf cg ihf ihg => simp [OCode.embed, OCode.erase, ihf, ihg]
  | comp cf cg ihf ihg => simp [OCode.embed, OCode.erase, ihf, ihg]
  | prec cf cg ihf ihg => simp [OCode.embed, OCode.erase, ihf, ihg]
  | rfind' cf ihf => simp [OCode.embed, OCode.erase, ihf]

/-- Poly-grade `of_code` bridge (INVENTED/COMPOSED this pass): a Mathlib
code deciding `Qb` within a polynomial fuel bound in `c.1 + c.2` yields
`TMConstructivePoly`. Mirrors `TMConstructive.of_code` (SlotIIAtom) at
poly grade; proof via `embed_evalnQ_fst_eq_evaln`. -/
theorem TMConstructivePoly.of_code_poly (S : SlotData) (chk : Nat.Partrec.Code)
    (p : Polynomial Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2) = some out
        ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructivePoly S := by
  refine ⟨OCode.embed chk, p, fun c => ?_⟩
  obtain ⟨out, hout, hiff⟩ := h c
  have hagree := embed_evalnQ_fst_eq_evaln (p.eval (c.1 + c.2)) chk
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [hout] at hagree
  obtain ⟨⟨out', q⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  subst hout'
  exact ⟨out', q, hq, hiff⟩

/-- Query-free erase route at poly grade (the exact predicate-side lemma
the erase bridge `queryFree_evalnQ_fst_eq_evaln_erase` needs): a
query-free OCode whose erasure decides `Qb` within a polynomial fuel
bound yields `TMConstructivePoly`. The side condition `chk.queryFree =
true` is explicit in the hypotheses. -/
theorem TMConstructivePoly.of_erase_code (S : SlotData) (chk : OCode)
    (hq : chk.queryFree = true) (p : Polynomial Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (p.eval (c.1 + c.2)) chk.erase (Nat.pair c.1 c.2)
        = some out ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructivePoly S := by
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨out, hout, hiff⟩ := h c
  have hagree := queryFree_evalnQ_fst_eq_evaln_erase (p.eval (c.1 + c.2)) chk hq
    (Nat.pair c.1 c.2)
  rw [hout] at hagree
  obtain ⟨⟨out', q⟩, hq', hout'⟩ := Option.map_eq_some_iff.mp hagree
  subst hout'
  exact ⟨out', q, hq', hiff⟩

/-- Embed codes discharge the query-free side condition (exhibit for the
erase route): `OCode.queryFree_embed` plus `OCode.erase_embed` identify
the erase route on embed codes with the direct `of_code_poly` route. -/
theorem TMConstructivePoly.of_embed_code_via_erase (S : SlotData)
    (chk : Nat.Partrec.Code) (p : Polynomial Nat)
    (h : ∀ c : Cost, ∃ out,
      Nat.Partrec.Code.evaln (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2) = some out
        ∧ (out = 0 ↔ S.Qb c = true)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_erase_code S (OCode.embed chk)
    (OCode.queryFree_embed chk) p
  intro c
  obtain ⟨out, hout, hiff⟩ := h c
  rw [OCode.erase_embed] at *
  exact ⟨out, hout, hiff⟩

/-- Pair-value bound: `Nat.pair a (Nat.pair b (a+b))` is below the quartic
polynomial `(2(X+1)^2+1)^2+1` evaluated at `a+b`. This is the fuel-bound
half of §25 (`tmConstructivePoly_zeroPair`), factored out for reuse. -/
theorem pair_pair_add_lt_quartic (a b : Nat) :
    Nat.pair a (Nat.pair b (a + b))
      < ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (a + b) := by
  have h1 : Nat.pair b (a + b) < (a + b + 1) ^ 2 := by
    have h := Nat.pair_lt_max_add_one_sq b (a + b)
    have hmax : max b (a + b) = a + b := max_eq_right (Nat.le_add_left _ _)
    rwa [hmax] at h
  have h2 : Nat.pair a (Nat.pair b (a + b))
      < (max a (Nat.pair b (a + b)) + 1) ^ 2 :=
    Nat.pair_lt_max_add_one_sq _ _
  have h3 : max a (Nat.pair b (a + b)) ≤ (a + b) + (a + b + 1) ^ 2 := by
    apply max_le
    · have : a ≤ a + b := Nat.le_add_right _ _
      omega
    · omega
  have h4 : (max a (Nat.pair b (a + b)) + 1) ^ 2
      ≤ (2 * (a + b + 1) ^ 2 + 1) ^ 2 := by
    apply Nat.pow_le_pow_left
    have hs2 : a + b + 1 ≤ (a + b + 1) ^ 2 := by
      calc a + b + 1 = (a + b + 1) * 1 := (mul_one _).symm
        _ ≤ (a + b + 1) * (a + b + 1) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = (a + b + 1) ^ 2 := (pow_two _).symm
    omega
  have heval : ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (a + b)
      = (2 * (a + b + 1) ^ 2 + 1) ^ 2 + 1 := by
    simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  omega

/-- Zero-pair exhibit through the new poly bridge: `addCode` (reusing
`evaln_addCode` from SlotIIAtom, not reproving its simulation) plus the
factored quartic bound, composed via `TMConstructivePoly.of_code_poly`. -/
theorem tmConstructivePoly_zeroPair_via_bridge (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S addCode
    ((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1)
  intro c
  refine ⟨c.1 + c.2, evaln_addCode _ c.1 c.2 (pair_pair_add_lt_quartic c.1 c.2), ?_⟩
  rw [hS c]
  omega

/-! ## 30. prec/rfind' fuel invariants at code grade -/

/-- Fuel monotonicity at `evaln` grade: success at fuel `k` persists at
any larger fuel. Via Mathlib `evaln_mono`. -/
theorem evaln_some_mono {c : Nat.Partrec.Code} {k k' n y : Nat}
    (hk : k ≤ k') (h : Nat.Partrec.Code.evaln k c n = some y) :
    Nat.Partrec.Code.evaln k' c n = some y := by
  have hmem : y ∈ Nat.Partrec.Code.evaln k c n := by simp [h]
  have hmem2 := Nat.Partrec.Code.evaln_mono hk hmem
  exact Option.mem_def.mp hmem2

/-- Guard measure: successful evaluation at fuel `k+1` on input `n`
forces `n ≤ k` (every `evaln` clause is guarded). -/
theorem evaln_input_le_of_succ {c : Nat.Partrec.Code} {k n y : Nat}
    (h : Nat.Partrec.Code.evaln (k + 1) c n = some y) : n ≤ k := by
  by_contra hgt
  push Not at hgt
  have hg : ¬ n ≤ k := by omega
  have hnone : Nat.Partrec.Code.evaln (k + 1) c n = none := by
    cases c <;> simp [Nat.Partrec.Code.evaln, hg]
  rw [hnone] at h
  simp at h

/-- One-step prec recurrence (success form): the successor case of the
`prec` clause, with the recursion at fuel `k` and the step at `k+1`. -/
theorem evaln_prec_succ_of {cf cg : Nat.Partrec.Code} {k a m z w : Nat}
    (hg : Nat.pair a (m + 1) ≤ k)
    (hrec : Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a m) = some z)
    (hcg : Nat.Partrec.Code.evaln (k + 1) cg (Nat.pair a (Nat.pair m z)) = some w) :
    Nat.Partrec.Code.evaln (k + 1) (.prec cf cg) (Nat.pair a (m + 1)) = some w := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hrec, hcg, hg]

/-- Base case of the `prec` clause: at second component `0`, `prec`
evaluates the base code. -/
theorem evaln_prec_zero_of {cf cg : Nat.Partrec.Code} {k a base : Nat}
    (hg : Nat.pair a 0 ≤ k)
    (hcf : Nat.Partrec.Code.evaln (k + 1) cf a = some base) :
    Nat.Partrec.Code.evaln (k + 1) (.prec cf cg) (Nat.pair a 0) = some base := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hcf, hg]

/-- One-step `rfind'` recurrence, nonzero answer: search continues at the
next index with fuel dropped by one. -/
theorem evaln_rfind'_succ_of {cf : Nat.Partrec.Code} {k a m x res : Nat}
    (hg : Nat.pair a m ≤ k)
    (hcf : Nat.Partrec.Code.evaln (k + 1) cf (Nat.pair a m) = some (x + 1))
    (hrec : Nat.Partrec.Code.evaln k (.rfind' cf) (Nat.pair a (m + 1)) = some res) :
    Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a m) = some res := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hcf, hrec, hg]

/-- One-step `rfind'` recurrence, zero answer: search stops at the
current index. -/
theorem evaln_rfind'_zero_of {cf : Nat.Partrec.Code} {k a m : Nat}
    (hg : Nat.pair a m ≤ k)
    (hcf : Nat.Partrec.Code.evaln (k + 1) cf (Nat.pair a m) = some 0) :
    Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a m) = some m := by
  simp only [Nat.Partrec.Code.evaln, Nat.unpaired, Nat.unpair_pair]
  simp [hcf, hg]

/-- Prec iteration bound: if the base code succeeds at every fuel `≥ B`
and the step code succeeds at every fuel `≥ B` along the value sequence
`F`, then `prec` succeeds at fuel `k+1` whenever `B + m ≤ k` and every
level guard `pair a i ≤ k - (m - i)` holds. Induction on `m`; fuel drops
by one per recursion level. -/
theorem evaln_prec_iterate {cf cg : Nat.Partrec.Code} {a : Nat} {F : Nat → Nat} {B : Nat}
    (hcf : ∀ k, B ≤ k → Nat.Partrec.Code.evaln k cf a = some (F 0))
    (hcg : ∀ k i, B ≤ k →
      Nat.Partrec.Code.evaln k cg (Nat.pair a (Nat.pair i (F i))) = some (F (i + 1))) :
    ∀ m k, B + m ≤ k → (∀ i, i ≤ m → Nat.pair a i ≤ k - (m - i)) →
      Nat.Partrec.Code.evaln (k + 1) (.prec cf cg) (Nat.pair a m) = some (F m) := by
  intro m
  induction m with
  | zero =>
    intro k hk hg
    have hg0 : Nat.pair a 0 ≤ k := hg 0 (le_refl 0)
    exact evaln_prec_zero_of hg0 (hcf (k + 1) (by omega))
  | succ m ih =>
    intro k hk hg
    have hrecK : Nat.Partrec.Code.evaln k (.prec cf cg) (Nat.pair a m) = some (F m) := by
      have h := ih (k - 1) (by omega) (fun i hi => by
        have hgi := hg i (Nat.le_succ_of_le hi)
        omega)
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk] at h
    have hcgk : Nat.Partrec.Code.evaln (k + 1) cg (Nat.pair a (Nat.pair m (F m)))
        = some (F (m + 1)) :=
      hcg (k + 1) m (by omega)
    have hgtop : Nat.pair a (m + 1) ≤ k := by
      have h := hg (m + 1) (le_refl _)
      omega
    exact evaln_prec_succ_of hgtop hrecK hcgk

/-- Rfind' iteration bound, from a general start index `j`: `m` nonzero
answers followed by a zero answer at `j + m` yield result `j + m` at
fuel `k+1`, provided `B + m ≤ k` and level guards `pair a (j+i) ≤ k - i`. -/
theorem evaln_rfind'_iterate_aux {cf : Nat.Partrec.Code} {a : Nat} {B : Nat} :
    ∀ (m j k : Nat),
      B + m ≤ k →
      (∀ i, i < m → ∀ kk, B ≤ kk →
        ∃ x, Nat.Partrec.Code.evaln kk cf (Nat.pair a (j + i)) = some (x + 1)) →
      (∀ kk, B ≤ kk → Nat.Partrec.Code.evaln kk cf (Nat.pair a (j + m)) = some 0) →
      (∀ i, i ≤ m → Nat.pair a (j + i) ≤ k - i) →
      Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a j) = some (j + m) := by
  intro m
  induction m with
  | zero =>
    intro j k hk hne hzero hg
    have hg0 : Nat.pair a j ≤ k := by
      have h := hg 0 (le_refl 0)
      omega
    have hz := hzero (k + 1) (by omega)
    have h := evaln_rfind'_zero_of hg0 hz
    simpa using h
  | succ m ih =>
    intro j k hk hne hzero hg
    have hg0 : Nat.pair a j ≤ k := by
      have h := hg 0 (Nat.zero_le _)
      omega
    obtain ⟨x, hx⟩ := hne 0 (Nat.succ_pos m) (k + 1) (by omega)
    have hrec : Nat.Partrec.Code.evaln k (.rfind' cf) (Nat.pair a (j + 1))
        = some (j + 1 + m) := by
      have h := ih (j + 1) (k - 1) (by omega)
        (fun i hi kk hkk => by
          have hne' := hne (i + 1) (by omega) kk hkk
          obtain ⟨y, hy⟩ := hne'
          refine ⟨y, ?_⟩
          have hji : j + (i + 1) = j + 1 + i := by omega
          rwa [hji] at hy)
        (fun kk hkk => by
          have hz := hzero kk hkk
          have hjm : j + (m + 1) = j + 1 + m := by omega
          rw [← hjm]
          exact hz)
        (fun i hi => by
          have hgi := hg (i + 1) (by omega)
          have hji : j + 1 + i = j + (i + 1) := by omega
          rw [hji]
          omega)
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk] at h
    have h := evaln_rfind'_succ_of hg0 hx hrec
    have hjm : j + (m + 1) = j + 1 + m := by omega
    rw [hjm]
    exact h

/-- Rfind' iteration bound at start index `0` (specialisation of the aux
lemma): the search from `pair a 0` returns `m`. -/
theorem evaln_rfind'_iterate {cf : Nat.Partrec.Code} {a : Nat} {B : Nat}
    (m k : Nat) (hk : B + m ≤ k)
    (hne : ∀ i, i < m → ∀ kk, B ≤ kk →
      ∃ x, Nat.Partrec.Code.evaln kk cf (Nat.pair a i) = some (x + 1))
    (hzero : ∀ kk, B ≤ kk → Nat.Partrec.Code.evaln kk cf (Nat.pair a m) = some 0)
    (hg : ∀ i, i ≤ m → Nat.pair a i ≤ k - i) :
    Nat.Partrec.Code.evaln (k + 1) (.rfind' cf) (Nat.pair a 0) = some m := by
  have h := evaln_rfind'_iterate_aux m 0 k hk
    (fun i hi kk hkk => by simpa using hne i hi kk hkk)
    (fun kk hkk => by simpa using hzero kk hkk)
    (fun i hi => by simpa using hg i hi)
  simpa using h

/-- Poly-fuel corollary for `prec`: with `k = p.eval s`, the level guards
follow from `pair a m + m ≤ p.eval s` by pair monotonicity in the second
component, so polynomial fuel dominates the whole iteration provided
`B + m ≤ p.eval s`. Conclusion fuel `(p+1).eval s`. -/
theorem evaln_prec_poly {cf cg : Nat.Partrec.Code} {a : Nat} {F : Nat → Nat} {B : Nat}
    (hcf : ∀ k, B ≤ k → Nat.Partrec.Code.evaln k cf a = some (F 0))
    (hcg : ∀ k i, B ≤ k →
      Nat.Partrec.Code.evaln k cg (Nat.pair a (Nat.pair i (F i))) = some (F (i + 1)))
    (p : Polynomial Nat) (s m : Nat)
    (hB : B + m ≤ p.eval s) (hg : Nat.pair a m + m ≤ p.eval s) :
    Nat.Partrec.Code.evaln ((p + 1).eval s) (.prec cf cg) (Nat.pair a m) = some (F m) := by
  have hfuel : (p + 1).eval s = p.eval s + 1 := by simp
  rw [hfuel]
  apply evaln_prec_iterate hcf hcg m (p.eval s) hB
  intro i hi
  have hmono : Nat.pair a i ≤ Nat.pair a m := pair_le_pair' le_rfl hi
  omega

/-! ## 31. TM2-grade constructivity predicate (INVENTED) and exhibits

`TM2ConstructivePoly` is INVENTED this pass (no such predicate exists in
SlotIIAtom.lean). Shape mirrors FormalPapers'
`BoolOracleTM2ComputableInPolyTime` (machine + Polynomial time bound +
output on every input, Oracle.lean:382-391 in the pinned checkout) at
SlotData grade, with the output convention of the S20/S23/S24 checker
exhibits: halted configuration, verdict symbol `z` on the output stack
iff `Qb` holds, allowance for counter residue on other stacks (the
eq/le halt configurations carry residue, so exact `haltList` equality
is NOT required; the zero-pair checker happens to halt at a `haltList`).
Time is bounded by `p.eval (c.1 + c.2 + 1)`, i.e. in the unary encoding
length `|enc c| = c.1 + c.2 + 1`. -/

/-- INVENTED: TM2-grade polynomial constructivity. An encoding of `Cost`
as unary-with-separator inputs of length `c.1 + c.2 + 1`, a TM2 machine,
verdict symbols `z` (accept) and `o` (reject), and a polynomial time
bound; the machine halts within the bound pushing `[z]` iff `Qb c`. -/
def TM2ConstructivePoly (S : SlotData) : Prop :=
  ∃ (tm : Turing.BoolOracleFinTM2) (p : Polynomial Nat)
    (enc : Cost → List (tm.Γ tm.k₀)) (z o : tm.Γ tm.k₁),
    z ≠ o ∧
    (∀ c, (enc c).length = c.1 + c.2 + 1) ∧
    ∀ c, ∃ (cfg : tm.Cfg) (t : Nat),
      t ≤ p.eval (c.1 + c.2 + 1) ∧
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg ∧
      cfg.stk tm.k₁ = [if S.Qb c = true then z else o] ∧
      cfg.1 = none

/-- Unary encoding length, shared by the three exhibits. -/
theorem unaryEnc_length (a b : Nat) :
    (List.replicate a (1 : Fin 2) ++ [0] ++ List.replicate b (1 : Fin 2)).length
      = a + b + 1 := by
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Exhibit: the S20 zero-pair TM2 checker (`checkerTM2`) satisfies the
INVENTED predicate at linear bound `p = X + 1` (time `a + b + 2` on unary
length `a + b + 1`), reusing `tm2_checker_zeroPair`. -/
theorem tm2ConstructivePoly_zeroPair (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TM2ConstructivePoly S := by
  refine ⟨checkerTM2, Polynomial.X + 1,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : checkerTM2.Γ checkerTM2.k₁),
    ((1 : Fin 2) : checkerTM2.Γ checkerTM2.k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨checkerTM2.haltList [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)],
    c.1 + c.2 + 2, ?_, tm2_checker_zeroPair c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 2 := by simp
    omega
  · by_cases hq : S.Qb c = true
    · have hp : c.1 = 0 ∧ c.2 = 0 := (hS c).mp hq
      simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hq, hp]
    · have hp : ¬ (c.1 = 0 ∧ c.2 = 0) := fun h => hq ((hS c).mpr h)
      simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hq, hp]

/-- Exhibit: the S23 equality TM2 checker (`eqChkTM2`) satisfies the
INVENTED predicate at linear bound `p = X + 2` (time `a + b + 3`),
reusing `tm2_eqChecker_sim`. The halt configuration carries counter
residue on stack 2; only the output stack is constrained. -/
theorem tm2ConstructivePoly_eq (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = c.2)) :
    TM2ConstructivePoly S := by
  refine ⟨eqChkTM2, Polynomial.X + 2,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁),
    ((1 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2),
    c.1 + c.2 + 3, ?_, tm2_eqChecker_sim c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 2 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 3 := by simp
    omega
  · have hstk : (eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
        ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk eqChkTM2.k₁
        = [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)] := by
      simp [eqHaltCfg, eqChkTM2]
    rw [hstk]
    change [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
      = [if S.Qb c = true then (0 : Fin 2) else (1 : Fin 2)]
    by_cases hq : S.Qb c = true
    · have hp : c.1 = c.2 := (hS c).mp hq
      simp [hq, hp]
    · have hp : ¬ c.1 = c.2 := fun h => hq ((hS c).mpr h)
      simp [hq, hp]

/-- Exhibit: the S24 ≤ TM2 checker (`leChkTM2`) satisfies the INVENTED
predicate at linear bound `p = X + 2` (time `a + b + 3`), reusing
`tm2_leChecker_sim`. Halt configuration carries counter residue. -/
theorem tm2ConstructivePoly_le (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 ≤ c.2)) :
    TM2ConstructivePoly S := by
  refine ⟨leChkTM2, Polynomial.X + 2,
    fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2),
    ((0 : Fin 2) : leChkTM2.Γ leChkTM2.k₁),
    ((1 : Fin 2) : leChkTM2.Γ leChkTM2.k₁),
    by
      intro h
      have h' : (0 : Fin 2) = 1 := h
      exact (by decide : (0 : Fin 2) ≠ 1) h',
    fun c => unaryEnc_length c.1 c.2, fun c => ?_⟩
  refine ⟨leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2),
    c.1 + c.2 + 3, ?_, tm2_leChecker_sim c.1 c.2, ?_, rfl⟩
  · have hev : (Polynomial.X + 2 : Polynomial Nat).eval (c.1 + c.2 + 1)
        = c.1 + c.2 + 3 := by simp
    omega
  · have hstk : (leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
        ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk leChkTM2.k₁
        = [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)] := by
      simp [leHaltCfg, leChkTM2]
    rw [hstk]
    change [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
      = [if S.Qb c = true then (0 : Fin 2) else (1 : Fin 2)]
    by_cases hq : S.Qb c = true
    · have hp : c.1 ≤ c.2 := (hS c).mp hq
      simp [hq, hp]
    · have hp : ¬ c.1 ≤ c.2 := fun h => hq ((hS c).mpr h)
      simp [hq, hp]

/-! ## 32. CONDITIONAL TM2-to-OCode bridge

`TM2SimByOCode` is a named hypothesis (CONDITIONAL, owed by the
simulation room): the TM2 machine's halted unary-encoding behavior is
simulated by an OCode checker at polynomial fuel in `c.1 + c.2`. The
bridge theorem composes any `TM2ConstructivePoly` exhibit (increment 03
predicate) with such a simulation hypothesis. The hypothesis is
instantiated here for one machine (`checkerTM2`, zero-pair property);
the general instantiation for arbitrary machines/codes remains owed. -/

/-- CONDITIONAL hypothesis (named, not proved in general): `tm` on unary
encodings is simulated by an OCode checker at polynomial fuel, verdict
`z` on the output stack corresponding to output `0`. -/
def TM2SimByOCode (tm : Turing.BoolOracleFinTM2)
    (enc : Cost → List (tm.Γ tm.k₀)) (z : tm.Γ tm.k₁) : Prop :=
  ∃ (chk : OCode) (q : Polynomial Nat),
    ∀ (c : Cost) (cfg : tm.Cfg) (t : Nat),
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg →
      cfg.1 = none →
      ∃ (out qq : Nat),
        OEvalnQ (fun _ => false) (q.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
          = some (out, qq) ∧
        (out = 0 ↔ cfg.stk tm.k₁ = [z])

/-- CONDITIONAL bridge: a `TM2ConstructivePoly` exhibit plus simulations
of every TM2 machine by OCode (hypothesis `hsim`, owed by the simulation
room in general) yield `TMConstructivePoly`. The hypothesis is an
explicit argument; nothing here claims it has been proved in general. -/
theorem TMConstructivePoly.of_tm2_of_sim (S : SlotData)
    (hTM : TM2ConstructivePoly S)
    (hsim : ∀ (tm : Turing.BoolOracleFinTM2) (enc : Cost → List (tm.Γ tm.k₀))
      (z : tm.Γ tm.k₁), TM2SimByOCode tm enc z) :
    TMConstructivePoly S := by
  obtain ⟨tm, p, enc, z, o, hz, hlen, hex⟩ := hTM
  obtain ⟨chk, q, hsim'⟩ := hsim tm enc z
  refine ⟨chk, q, fun c => ?_⟩
  obtain ⟨cfg, t, ht_le, hrun, hstk, hhalt⟩ := hex c
  obtain ⟨out, qq, heval, hiff⟩ := hsim' c cfg t hrun hhalt
  refine ⟨out, qq, heval, ?_⟩
  by_cases hq : S.Qb c = true
  · have h1 : cfg.stk tm.k₁ = [z] := by rw [hstk]; simp [hq]
    have hout0 : out = 0 := hiff.mpr h1
    simp [hq, hout0]
  · have h1 : cfg.stk tm.k₁ = [o] := by rw [hstk]; simp [hq]
    have hne : cfg.stk tm.k₁ ≠ [z] := by
      rw [h1]
      intro hcon
      have : o = z := List.singleton_inj.mp hcon
      exact hz this.symm
    have hout0 : out ≠ 0 := fun h => hne (hiff.mp h)
    simp [hq, hout0]

/-- Halted configurations are step-irreducible for `checkerTM2`. -/
theorem checkerTM2_step_none_of_halted (cfg : checkerTM2.Cfg) (hcfg : cfg.1 = none) :
    checkerTM2.step (fun _ => false) cfg = none := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => rfl
  | some l => simp at hcfg

/-- Iterating the step function on `none` stays `none`. -/
theorem tm2Run_iterate_none (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    ∀ s : Nat, (fun oc => oc.bind (tm.step O))^[s] (none : Option tm.Cfg) = none := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- Positive fuel from a halted configuration runs to `none`, when halted
configurations are step-irreducible. -/
theorem tm2Run_none_of_halted {tm : Turing.BoolOracleFinTM2} {O : List Bool → Bool}
    (hstep : ∀ cfg : tm.Cfg, cfg.1 = none → tm.step O cfg = none) :
    ∀ (s : Nat) (cfg : tm.Cfg), s ≠ 0 → cfg.1 = none → tm2Run tm O s cfg = none := by
  intro s cfg hs hcfg
  cases s with
  | zero => exact absurd rfl hs
  | succ s =>
    have h1 : tm2Run tm O (s + 1) cfg
        = (fun oc => oc.bind (tm.step O))^[s]
          ((fun oc => oc.bind (tm.step O)) (some cfg)) := by
      simp only [tm2Run, Function.iterate_succ_apply]
    rw [h1]
    have h2 : (fun oc => oc.bind (tm.step O)) (some cfg) = none := by
      simp [hstep cfg hcfg]
    rw [h2]
    exact tm2Run_iterate_none tm O s

/-- Run concatenation: an `s`-step run followed by `t` more steps. -/
theorem tm2Run_add_of_eq {tm : Turing.BoolOracleFinTM2} {O : List Bool → Bool}
    {s t : Nat} {cfg0 cfg1 : tm.Cfg} (h : tm2Run tm O s cfg0 = some cfg1) :
    tm2Run tm O (s + t) cfg0 = tm2Run tm O t cfg1 := by
  simp only [tm2Run] at h ⊢
  rw [add_comm s t, Function.iterate_add_apply, h]

/-- Halt uniqueness for `tm2Run`: if `init` reaches the halted `halt` in
`t0` steps and halted configurations are step-irreducible, then any
halted configuration reachable from `init` is reached in exactly `t0`
steps and equals `halt`. (Determinism of the step function plus
irreducibility; no simulation-room compilation hypothesis needed.) -/
theorem tm2Run_halt_unique {tm : Turing.BoolOracleFinTM2} {O : List Bool → Bool}
    (hstep : ∀ cfg : tm.Cfg, cfg.1 = none → tm.step O cfg = none)
    {init halt : tm.Cfg} {t0 : Nat}
    (hsim : tm2Run tm O t0 init = some halt) (hhalt : halt.1 = none) :
    ∀ {t : Nat} {cfg : tm.Cfg}, tm2Run tm O t init = some cfg → cfg.1 = none →
      t = t0 ∧ cfg = halt := by
  intro t cfg ht hcfg
  rcases le_total t t0 with hle | hle
  · have hsplit := tm2Run_add_of_eq ht (t := t0 - t)
    have he : t + (t0 - t) = t0 := by omega
    rw [he] at hsplit
    rw [hsplit] at hsim
    by_cases h0 : t0 - t = 0
    · have ht0 : t = t0 := by omega
      subst ht0
      rw [h0] at hsim
      have hsim' : cfg = halt := Option.some.inj hsim
      exact ⟨rfl, hsim'⟩
    · have hnone := tm2Run_none_of_halted hstep (t0 - t) cfg h0 hcfg
      rw [hnone] at hsim
      simp at hsim
  · have hsplit := tm2Run_add_of_eq hsim (t := t - t0)
    have he : t0 + (t - t0) = t := by omega
    rw [he] at hsplit
    rw [hsplit] at ht
    by_cases h0 : t - t0 = 0
    · have ht0 : t = t0 := by omega
      subst ht0
      rw [h0] at ht
      have ht' : halt = cfg := Option.some.inj ht
      exact ⟨rfl, ht'.symm⟩
    · have hnone := tm2Run_none_of_halted hstep (t - t0) halt h0 hhalt
      rw [hnone] at ht
      simp at ht

/-- Instance of the CONDITIONAL simulation hypothesis for `checkerTM2`
(zero-pair property): the OCode simulation is `embed addCode` at the
quartic fuel bound. Proved here by halt uniqueness over
`tm2_checker_zeroPair`; this instance is unconditional. -/
theorem tm2SimByOCode_checkerTM2 :
    TM2SimByOCode checkerTM2
      (fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
      ((0 : Fin 2) : checkerTM2.Γ checkerTM2.k₁) := by
  refine ⟨OCode.embed addCode, (2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1,
    fun c cfg t hrun hhalt => ?_⟩
  have huniq := tm2Run_halt_unique checkerTM2_step_none_of_halted
    (halt := checkerTM2.haltList
      [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)])
    (t0 := c.1 + c.2 + 2) (tm2_checker_zeroPair c.1 c.2) rfl hrun hhalt
  obtain ⟨-, rfl⟩ := huniq
  have hagree := embed_evalnQ_fst_eq_evaln
    (((2 * (Polynomial.X + 1) ^ 2 + 1) ^ 2 + 1).eval (c.1 + c.2)) addCode
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [evaln_addCode _ _ _ (pair_pair_add_lt_quartic c.1 c.2)] at hagree
  obtain ⟨⟨out', qq⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  have hout'eq : out' = c.1 + c.2 := hout'
  subst hout'eq
  refine ⟨c.1 + c.2, qq, hq, ?_⟩
  constructor
  · intro hsum
    have hp : c.1 = 0 ∧ c.2 = 0 := ⟨by omega, by omega⟩
    change (checkerTM2.haltList
      [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)]).stk checkerTM2.k₁
      = [(0 : Fin 2)]
    simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hp]
  · intro hstk
    by_cases hp : c.1 = 0 ∧ c.2 = 0
    · obtain ⟨h1, h2⟩ := hp
      omega
    · have hstk1 : (checkerTM2.haltList
          [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)]).stk
          checkerTM2.k₁ = [(1 : Fin 2)] := by
        simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hp]
      rw [hstk1] at hstk
      change [(1 : Fin 2)] = [(0 : Fin 2)] at hstk
      simp at hstk

/-! ## 33. OCode-grade eq/le codes at polynomial fuel

Concrete Mathlib codes for predecessor, identity, truncated subtraction,
swap, and equality (addition of both subtractions), with evaln fuel
bounds of nested-pair shape. These feed the eq/le TM2 simulation
instances in increment 06. Component composition lemmas first. -/

theorem evaln_comp_of {cf cg : Nat.Partrec.Code} {k n x y : Nat}
    (hn : n ≤ k)
    (hg : Nat.Partrec.Code.evaln (k + 1) cg n = some x)
    (hf : Nat.Partrec.Code.evaln (k + 1) cf x = some y) :
    Nat.Partrec.Code.evaln (k + 1) (.comp cf cg) n = some y := by
  simp only [Nat.Partrec.Code.evaln]
  simp [hn, hg, hf]

theorem evaln_pair_of {cf cg : Nat.Partrec.Code} {k n x y : Nat}
    (hn : n ≤ k)
    (hf : Nat.Partrec.Code.evaln (k + 1) cf n = some x)
    (hg : Nat.Partrec.Code.evaln (k + 1) cg n = some y) :
    Nat.Partrec.Code.evaln (k + 1) (.pair cf cg) n = some (Nat.pair x y) := by
  simp only [Nat.Partrec.Code.evaln]
  simp [hn, hf, hg]

theorem evaln_left_of {k n : Nat} (hn : n ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) .left n = some n.unpair.1 := by
  simp [Nat.Partrec.Code.evaln, hn]

theorem evaln_right_of {k n : Nat} (hn : n ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) .right n = some n.unpair.2 := by
  simp [Nat.Partrec.Code.evaln, hn]

theorem evaln_succ_of {k n : Nat} (hn : n ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) .succ n = some (n + 1) := by
  simp [Nat.Partrec.Code.evaln, hn]

theorem evaln_zero_of {k n : Nat} (hn : n ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) .zero n = some 0 := by
  simp [Nat.Partrec.Code.evaln, hn]

/-- Successor as a code: `n ↦ (pair (n+1) 0).1 = n+1`. -/
def succCode : Nat.Partrec.Code := .comp .left (.pair .succ .zero)

/-- Predecessor on the second component of a pair input: `pair x m ↦ m-1`
(zero at `m = 0`). The prec step returns the predecessor index directly. -/
def predPairCode : Nat.Partrec.Code := .prec .zero (.comp .left .right)

/-- Identity on a single natural: `n ↦ predPair (n+1, n+1) = n`. -/
def idCode : Nat.Partrec.Code := .comp predPairCode (.pair succCode succCode)

/-- Predecessor on a single natural: `n ↦ predPair (n+1, n) = n-1`. -/
def predCode : Nat.Partrec.Code := .comp predPairCode (.pair succCode idCode)

/-- Truncated subtraction on pair inputs: `pair a b ↦ a - b`, primitive
recursion on `b` with predecessor steps. -/
def subCode : Nat.Partrec.Code :=
  .prec idCode (.comp predCode (.comp .right .right))

/-- Swap components of a pair input. -/
def swapCode : Nat.Partrec.Code := .pair .right .left

/-- `(a - b) + (b - a)` on pair inputs; zero iff `a = b`. -/
def eqCode : Nat.Partrec.Code :=
  .comp addCode (.pair subCode (.comp subCode swapCode))

theorem evaln_succCode {k n : Nat} (h : Nat.pair (n + 1) 0 ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) succCode n = some (n + 1) := by
  have hn : n ≤ k := by
    have h1 : n + 1 ≤ Nat.pair (n + 1) 0 := Nat.left_le_pair _ _
    omega
  have hleft : Nat.Partrec.Code.evaln (k + 1) .left (Nat.pair (n + 1) 0)
      = some (n + 1) := by
    have hh := evaln_left_of h
    rwa [Nat.unpair_pair] at hh
  exact evaln_comp_of hn (evaln_pair_of hn (evaln_succ_of hn) (evaln_zero_of hn)) hleft

theorem evaln_predPairCode :
    ∀ (m x k : Nat), Nat.pair x (Nat.pair m m) + m ≤ k →
      Nat.Partrec.Code.evaln (k + 1) predPairCode (Nat.pair x m) = some (m - 1) := by
  intro m
  induction m with
  | zero =>
    intro x k hk
    apply evaln_prec_zero_of
    · have h1 : Nat.pair x 0 ≤ Nat.pair x (Nat.pair 0 0) :=
        pair_le_pair' le_rfl (Nat.zero_le _)
      omega
    · apply evaln_zero_of
      have h1 : x ≤ Nat.pair x (Nat.pair 0 0) := Nat.left_le_pair _ _
      omega
  | succ m ih =>
    intro x k hk
    have hrec : Nat.Partrec.Code.evaln k predPairCode (Nat.pair x m) = some (m - 1) := by
      have hmono : Nat.pair x (Nat.pair m m) ≤ Nat.pair x (Nat.pair (m + 1) (m + 1)) :=
        pair_le_pair' le_rfl (pair_le_pair' (by omega) (by omega))
      have h := ih x (k - 1) (by omega)
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk] at h
    have hcg : Nat.Partrec.Code.evaln (k + 1) (.comp .left .right)
        (Nat.pair x (Nat.pair m (m - 1))) = some m := by
      have hg1 : Nat.pair x (Nat.pair m (m - 1)) ≤ k := by
        have hmono : Nat.pair x (Nat.pair m (m - 1))
            ≤ Nat.pair x (Nat.pair (m + 1) (m + 1)) :=
          pair_le_pair' le_rfl (pair_le_pair' (by omega) (by omega))
        omega
      have hg2 : Nat.pair m (m - 1) ≤ k := by
        have h1 : Nat.pair m (m - 1) ≤ Nat.pair x (Nat.pair m (m - 1)) :=
          Nat.right_le_pair _ _
        omega
      have hright : Nat.Partrec.Code.evaln (k + 1) .right (Nat.pair x (Nat.pair m (m - 1)))
          = some (Nat.pair m (m - 1)) := by
        have hh := evaln_right_of hg1
        rwa [Nat.unpair_pair] at hh
      have hleft : Nat.Partrec.Code.evaln (k + 1) .left (Nat.pair m (m - 1)) = some m := by
        have hh := evaln_left_of hg2
        rwa [Nat.unpair_pair] at hh
      exact evaln_comp_of hg1 hright hleft
    have hgtop : Nat.pair x (m + 1) ≤ k := by
      have hmono : Nat.pair x (m + 1) ≤ Nat.pair x (Nat.pair (m + 1) (m + 1)) :=
        pair_le_pair' le_rfl (Nat.left_le_pair _ _)
      omega
    have h := evaln_prec_succ_of hgtop hrec hcg
    have e : m + 1 - 1 = m := by omega
    rw [e]
    exact h

theorem evaln_idCode {k n : Nat}
    (h : Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) + (n + 1) ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) idCode n = some n := by
  have hn : n ≤ k := by
    have h1 : n + 1 ≤ Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) :=
      Nat.left_le_pair _ _
    omega
  have hsucc : Nat.Partrec.Code.evaln (k + 1) succCode n = some (n + 1) :=
    evaln_succCode (by
      have hmono : Nat.pair (n + 1) 0 ≤ Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) :=
        pair_le_pair' le_rfl (Nat.zero_le _)
      omega)
  have hpair : Nat.Partrec.Code.evaln (k + 1) (.pair succCode succCode) n
      = some (Nat.pair (n + 1) (n + 1)) :=
    evaln_pair_of hn hsucc hsucc
  have hid : Nat.Partrec.Code.evaln (k + 1) predPairCode (Nat.pair (n + 1) (n + 1))
      = some n := by
    have hh := evaln_predPairCode (n + 1) (n + 1) k h
    have e : n + 1 - 1 = n := by omega
    rwa [e] at hh
  exact evaln_comp_of hn hpair hid

theorem evaln_predCode {k n : Nat}
    (h : Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) + (n + 1) ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) predCode n = some (n - 1) := by
  have hn : n ≤ k := by
    have h1 : n + 1 ≤ Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) :=
      Nat.left_le_pair _ _
    omega
  have hsucc : Nat.Partrec.Code.evaln (k + 1) succCode n = some (n + 1) :=
    evaln_succCode (by
      have hmono : Nat.pair (n + 1) 0 ≤ Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) :=
        pair_le_pair' le_rfl (Nat.zero_le _)
      omega)
  have hid : Nat.Partrec.Code.evaln (k + 1) idCode n = some n :=
    evaln_idCode h
  have hpair : Nat.Partrec.Code.evaln (k + 1) (.pair succCode idCode) n
      = some (Nat.pair (n + 1) n) :=
    evaln_pair_of hn hsucc hid
  have hpred : Nat.Partrec.Code.evaln (k + 1) predPairCode (Nat.pair (n + 1) n)
      = some (n - 1) := by
    apply evaln_predPairCode
    have hmono : Nat.pair (n + 1) (Nat.pair n n)
        ≤ Nat.pair (n + 1) (Nat.pair (n + 1) (n + 1)) :=
      pair_le_pair' le_rfl (pair_le_pair' (by omega) (by omega))
    omega
  exact evaln_comp_of hn hpair hpred

theorem evaln_subCode :
    ∀ (b a k : Nat),
      Nat.pair a (Nat.pair (b + 1) a) + (b + 1) ≤ k →
      Nat.pair (a + 1) (Nat.pair (a + 1) (a + 1)) + (a + 1) + b ≤ k →
      Nat.Partrec.Code.evaln (k + 1) subCode (Nat.pair a b) = some (a - b) := by
  intro b
  induction b with
  | zero =>
    intro a k h1 h2
    apply evaln_prec_zero_of
    · have hmono : Nat.pair a 0 ≤ Nat.pair a (Nat.pair (0 + 1) a) :=
        pair_le_pair' le_rfl (Nat.zero_le _)
      omega
    · exact evaln_idCode (by omega)
  | succ b ih =>
    intro a k h1 h2
    have hrec : Nat.Partrec.Code.evaln k subCode (Nat.pair a b) = some (a - b) := by
      have hmono : Nat.pair a (Nat.pair (b + 1) a)
          ≤ Nat.pair a (Nat.pair (b + 1 + 1) a) :=
        pair_le_pair' le_rfl (pair_le_pair' (by omega) le_rfl)
      have h := ih a (k - 1) (by omega) (by omega)
      have hkk : k - 1 + 1 = k := by omega
      rwa [hkk] at h
    have hcg : Nat.Partrec.Code.evaln (k + 1)
        (.comp predCode (.comp .right .right)) (Nat.pair a (Nat.pair b (a - b)))
        = some (a - (b + 1)) := by
      have hg1 : Nat.pair a (Nat.pair b (a - b)) ≤ k := by
        have hmono : Nat.pair a (Nat.pair b (a - b))
            ≤ Nat.pair a (Nat.pair (b + 1) a) :=
          pair_le_pair' le_rfl (pair_le_pair' (by omega) (by omega))
        have hmono2 : Nat.pair a (Nat.pair (b + 1) a)
            ≤ Nat.pair a (Nat.pair (b + 1 + 1) a) :=
          pair_le_pair' le_rfl (pair_le_pair' (by omega) le_rfl)
        omega
      have hg2 : Nat.pair b (a - b) ≤ k := by
        have hh : Nat.pair b (a - b) ≤ Nat.pair a (Nat.pair b (a - b)) :=
          Nat.right_le_pair _ _
        omega
      have hrr : Nat.Partrec.Code.evaln (k + 1) (.comp .right .right)
          (Nat.pair a (Nat.pair b (a - b))) = some (a - b) := by
        have hr1 : Nat.Partrec.Code.evaln (k + 1) .right (Nat.pair a (Nat.pair b (a - b)))
            = some (Nat.pair b (a - b)) := by
          have hh := evaln_right_of hg1
          rwa [Nat.unpair_pair] at hh
        have hr2 : Nat.Partrec.Code.evaln (k + 1) .right (Nat.pair b (a - b))
            = some (a - b) := by
          have hh := evaln_right_of hg2
          rwa [Nat.unpair_pair] at hh
        exact evaln_comp_of hg1 hr1 hr2
      have hpred : Nat.Partrec.Code.evaln (k + 1) predCode (a - b)
          = some (a - (b + 1)) := by
        have hh := evaln_predCode (n := a - b) (k := k) (by
          have hmono : Nat.pair (a - b + 1) (Nat.pair (a - b + 1) (a - b + 1))
              ≤ Nat.pair (a + 1) (Nat.pair (a + 1) (a + 1)) :=
            pair_le_pair' (by omega) (pair_le_pair' (by omega) (by omega))
          omega)
        have e : a - b - 1 = a - (b + 1) := by omega
        rwa [e] at hh
      exact evaln_comp_of hg1 hrr hpred
    have hgtop : Nat.pair a (b + 1) ≤ k := by
      have hmono : Nat.pair a (b + 1) ≤ Nat.pair a (Nat.pair (b + 1) a) :=
        pair_le_pair' le_rfl (Nat.left_le_pair _ _)
      have hmono2 : Nat.pair a (Nat.pair (b + 1) a)
          ≤ Nat.pair a (Nat.pair (b + 1 + 1) a) :=
        pair_le_pair' le_rfl (pair_le_pair' (by omega) le_rfl)
      omega
    exact evaln_prec_succ_of hgtop hrec hcg

theorem evaln_swapCode {k a b : Nat} (h : Nat.pair a b ≤ k) :
    Nat.Partrec.Code.evaln (k + 1) swapCode (Nat.pair a b) = some (Nat.pair b a) := by
  have hr : Nat.Partrec.Code.evaln (k + 1) .right (Nat.pair a b) = some b := by
    have hh := evaln_right_of h
    rwa [Nat.unpair_pair] at hh
  have hl : Nat.Partrec.Code.evaln (k + 1) .left (Nat.pair a b) = some a := by
    have hh := evaln_left_of h
    rwa [Nat.unpair_pair] at hh
  exact evaln_pair_of h hr hl

theorem evaln_eqCode {k a b : Nat}
    (hpair : Nat.pair a b ≤ k)
    (hsub1 : Nat.pair a (Nat.pair (b + 1) a) + (b + 1) ≤ k)
    (hsub2 : Nat.pair (a + 1) (Nat.pair (a + 1) (a + 1)) + (a + 1) + b ≤ k)
    (hsub1' : Nat.pair b (Nat.pair (a + 1) b) + (a + 1) ≤ k)
    (hsub2' : Nat.pair (b + 1) (Nat.pair (b + 1) (b + 1)) + (b + 1) + a ≤ k)
    (hadd : Nat.pair (a - b) (Nat.pair (b - a) ((a - b) + (b - a))) < k + 1) :
    Nat.Partrec.Code.evaln (k + 1) eqCode (Nat.pair a b)
      = some ((a - b) + (b - a)) := by
  have hswapsub : Nat.Partrec.Code.evaln (k + 1) (.comp subCode swapCode) (Nat.pair a b)
      = some (b - a) :=
    evaln_comp_of hpair (evaln_swapCode hpair) (evaln_subCode a b k hsub1' hsub2')
  have hsub : Nat.Partrec.Code.evaln (k + 1) subCode (Nat.pair a b) = some (a - b) :=
    evaln_subCode b a k hsub1 hsub2
  have hpairc : Nat.Partrec.Code.evaln (k + 1)
      (.pair subCode (.comp subCode swapCode)) (Nat.pair a b)
      = some (Nat.pair (a - b) (b - a)) :=
    evaln_pair_of hpair hsub hswapsub
  have haddc : Nat.Partrec.Code.evaln (k + 1) addCode (Nat.pair (a - b) (b - a))
      = some ((a - b) + (b - a)) :=
    evaln_addCode (k + 1) (a - b) (b - a) hadd
  exact evaln_comp_of hpair hpairc haddc

/-- Domination bound: a nested pair with all components `≤ s + 2`, plus a
slack term `t ≤ s + 2`, is below `(4(s+2)^2+3)^2 + s + 2`. Two applications
of `Nat.pair_lt_max_add_one_sq`. -/
theorem pair_nested_le {x y z s t : Nat}
    (hx : x ≤ s + 2) (hy : y ≤ s + 2) (hz : z ≤ s + 2) (ht : t ≤ s + 2) :
    Nat.pair x (Nat.pair y z) + t ≤ (4 * (s + 2) ^ 2 + 3) ^ 2 + s + 2 := by
  have h1 : Nat.pair y z < (s + 3) ^ 2 := by
    have h := Nat.pair_lt_max_add_one_sq y z
    have hmax : max y z ≤ s + 2 := max_le hy hz
    calc Nat.pair y z < (max y z + 1) ^ 2 := h
      _ ≤ (s + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h3 : (s + 3) ^ 2 ≤ 4 * (s + 2) ^ 2 := by
    calc (s + 3) ^ 2 ≤ (2 * (s + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * (s + 2) ^ 2 := by ring
  have hsq : s + 2 ≤ (s + 2) ^ 2 := by
    calc s + 2 = (s + 2) * 1 := (mul_one _).symm
      _ ≤ (s + 2) * (s + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (s + 2) ^ 2 := (pow_two _).symm
  have hle1 : x ≤ 4 * (s + 2) ^ 2 + 2 := by omega
  have hle2 : Nat.pair y z ≤ 4 * (s + 2) ^ 2 + 2 := by omega
  have hmax1 : max x (Nat.pair y z) + 1 ≤ 4 * (s + 2) ^ 2 + 3 := by
    have hmax := max_le hle1 hle2
    omega
  have h2 : Nat.pair x (Nat.pair y z) < (max x (Nat.pair y z) + 1) ^ 2 :=
    Nat.pair_lt_max_add_one_sq _ _
  have h5 : (max x (Nat.pair y z) + 1) ^ 2 ≤ (4 * (s + 2) ^ 2 + 3) ^ 2 :=
    Nat.pow_le_pow_left hmax1 2
  omega

/-- The polynomial used for the eq/le exhibits: fuel
`2 * (4(s+2)^2+3)^2 + 2s + 6` at input size `s`, dominating two nested-pair
bounds (each `≤ (4(s+2)^2+3)^2 + s + 2`) plus slack. -/
noncomputable def eqLePoly : Polynomial Nat :=
  2 * (4 * (Polynomial.X + 2) ^ 2 + 3) ^ 2 + 2 * Polynomial.X + 6

theorem eqLePoly_eval (s : Nat) :
    eqLePoly.eval s = 2 * (4 * (s + 2) ^ 2 + 3) ^ 2 + 2 * s + 6 := by
  simp [eqLePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]

/-- Equality property at TMConstructivePoly grade via `eqCode` and
`of_code_poly`: output `(a-b)+(b-a) = 0` iff `a = b`, fuel `eqLePoly`. -/
theorem tmConstructivePoly_eqProp (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = c.2)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S eqCode eqLePoly
  intro c
  set s := c.1 + c.2 with hs
  have hF : eqLePoly.eval s = 2 * (4 * (s + 2) ^ 2 + 3) ^ 2 + 2 * s + 6 :=
    eqLePoly_eval s
  have hF1 : 0 < eqLePoly.eval s := by rw [hF]; omega
  have hk : eqLePoly.eval s - 1 + 1 = eqLePoly.eval s := by omega
  refine ⟨(c.1 - c.2) + (c.2 - c.1), ?_, ?_⟩
  · rw [← hk]
    apply evaln_eqCode
    · have hD := pair_nested_le (x := c.1) (y := c.2) (z := 0) (s := s) (t := 0)
        (by omega) (by omega) (by omega) (by omega)
      have hmono : Nat.pair c.1 c.2 ≤ Nat.pair c.1 (Nat.pair c.2 0) :=
        pair_le_pair' le_rfl (Nat.left_le_pair _ _)
      omega
    · have hD := pair_nested_le (x := c.1) (y := c.2 + 1) (z := c.1) (s := s) (t := c.2 + 1)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have hD := pair_nested_le (x := c.1 + 1) (y := c.1 + 1) (z := c.1 + 1) (s := s)
        (t := (c.1 + 1) + c.2) (by omega) (by omega) (by omega) (by omega)
      omega
    · have hD := pair_nested_le (x := c.2) (y := c.1 + 1) (z := c.2) (s := s) (t := c.1 + 1)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have hD := pair_nested_le (x := c.2 + 1) (y := c.2 + 1) (z := c.2 + 1) (s := s)
        (t := (c.2 + 1) + c.1) (by omega) (by omega) (by omega) (by omega)
      omega
    · have hD := pair_nested_le (x := c.1 - c.2) (y := c.2 - c.1) (z := (c.1 - c.2) + (c.2 - c.1))
        (s := s) (t := 0) (by omega) (by omega) (by omega) (by omega)
      omega
  · rw [hS c]
    omega

/-- `≤` property at TMConstructivePoly grade via `subCode` (`a - b = 0`
iff `a ≤ b`) and `of_code_poly`, fuel `eqLePoly`. -/
theorem tmConstructivePoly_leProp (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 ≤ c.2)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_code_poly S subCode eqLePoly
  intro c
  set s := c.1 + c.2 with hs
  have hF : eqLePoly.eval s = 2 * (4 * (s + 2) ^ 2 + 3) ^ 2 + 2 * s + 6 :=
    eqLePoly_eval s
  have hF1 : 0 < eqLePoly.eval s := by rw [hF]; omega
  have hk : eqLePoly.eval s - 1 + 1 = eqLePoly.eval s := by omega
  refine ⟨c.1 - c.2, ?_, ?_⟩
  · rw [← hk]
    apply evaln_subCode
    · have hD := pair_nested_le (x := c.1) (y := c.2 + 1) (z := c.1) (s := s) (t := c.2 + 1)
        (by omega) (by omega) (by omega) (by omega)
      omega
    · have hD := pair_nested_le (x := c.1 + 1) (y := c.1 + 1) (z := c.1 + 1) (s := s)
        (t := (c.1 + 1) + c.2) (by omega) (by omega) (by omega) (by omega)
      omega
  · rw [hS c]
    omega

/-! ## 34. TM2SimByOCode instances for eq/le, concrete bridge

The eq/le OCode codes from increment 05 simulate `eqChkTM2`/`leChkTM2`
via halt uniqueness (increment 04) over `tm2_eqChecker_sim` /
`tm2_leChecker_sim`. With the concrete bridge `of_tm2_of_sim'`, each of
the three TM2 exhibits (increment 03) yields a proved one-direction
TM2-to-OCode translation for its property. -/

theorem eqChkTM2_step_none_of_halted (cfg : eqChkTM2.Cfg) (hcfg : cfg.1 = none) :
    eqChkTM2.step (fun _ => false) cfg = none := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => rfl
  | some l => simp at hcfg

theorem leChkTM2_step_none_of_halted (cfg : leChkTM2.Cfg) (hcfg : cfg.1 = none) :
    leChkTM2.step (fun _ => false) cfg = none := by
  obtain ⟨l, v, S⟩ := cfg
  cases l with
  | none => rfl
  | some l => simp at hcfg

theorem evaln_eqCode_poly (a b : Nat) :
    Nat.Partrec.Code.evaln (eqLePoly.eval (a + b)) eqCode (Nat.pair a b)
      = some ((a - b) + (b - a)) := by
  have hF : eqLePoly.eval (a + b)
      = 2 * (4 * (a + b + 2) ^ 2 + 3) ^ 2 + 2 * (a + b) + 6 :=
    eqLePoly_eval (a + b)
  have hF1 : 0 < eqLePoly.eval (a + b) := by rw [hF]; omega
  have hk : eqLePoly.eval (a + b) - 1 + 1 = eqLePoly.eval (a + b) := by omega
  rw [← hk]
  apply evaln_eqCode
  · have hD := pair_nested_le (x := a) (y := b) (z := 0) (s := a + b) (t := 0)
      (by omega) (by omega) (by omega) (by omega)
    have hmono : Nat.pair a b ≤ Nat.pair a (Nat.pair b 0) :=
      pair_le_pair' le_rfl (Nat.left_le_pair _ _)
    omega
  · have hD := pair_nested_le (x := a) (y := b + 1) (z := a) (s := a + b) (t := b + 1)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have hD := pair_nested_le (x := a + 1) (y := a + 1) (z := a + 1) (s := a + b)
      (t := (a + 1) + b) (by omega) (by omega) (by omega) (by omega)
    omega
  · have hD := pair_nested_le (x := b) (y := a + 1) (z := b) (s := a + b) (t := a + 1)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have hD := pair_nested_le (x := b + 1) (y := b + 1) (z := b + 1) (s := a + b)
      (t := (b + 1) + a) (by omega) (by omega) (by omega) (by omega)
    omega
  · have hD := pair_nested_le (x := a - b) (y := b - a) (z := (a - b) + (b - a))
      (s := a + b) (t := 0) (by omega) (by omega) (by omega) (by omega)
    omega

theorem evaln_subCode_poly (a b : Nat) :
    Nat.Partrec.Code.evaln (eqLePoly.eval (a + b)) subCode (Nat.pair a b)
      = some (a - b) := by
  have hF : eqLePoly.eval (a + b)
      = 2 * (4 * (a + b + 2) ^ 2 + 3) ^ 2 + 2 * (a + b) + 6 :=
    eqLePoly_eval (a + b)
  have hF1 : 0 < eqLePoly.eval (a + b) := by rw [hF]; omega
  have hk : eqLePoly.eval (a + b) - 1 + 1 = eqLePoly.eval (a + b) := by omega
  rw [← hk]
  apply evaln_subCode
  · have hD := pair_nested_le (x := a) (y := b + 1) (z := a) (s := a + b) (t := b + 1)
      (by omega) (by omega) (by omega) (by omega)
    omega
  · have hD := pair_nested_le (x := a + 1) (y := a + 1) (z := a + 1) (s := a + b)
      (t := (a + 1) + b) (by omega) (by omega) (by omega) (by omega)
    omega

/-- Instance (unconditional): `eqChkTM2` is simulated by `embed eqCode`
at the `eqLePoly` fuel bound, via halt uniqueness over
`tm2_eqChecker_sim`. -/
theorem tm2SimByOCode_eqChkTM2 :
    TM2SimByOCode eqChkTM2
      (fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
      ((0 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁) := by
  refine ⟨OCode.embed eqCode, eqLePoly, fun c cfg t hrun hhalt => ?_⟩
  have huniq := tm2Run_halt_unique eqChkTM2_step_none_of_halted
    (halt := eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2))
    (t0 := c.1 + c.2 + 3) (tm2_eqChecker_sim c.1 c.2) rfl hrun hhalt
  obtain ⟨-, rfl⟩ := huniq
  have hagree := embed_evalnQ_fst_eq_evaln (eqLePoly.eval (c.1 + c.2)) eqCode
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [evaln_eqCode_poly c.1 c.2] at hagree
  obtain ⟨⟨out', qq⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  have hout'eq : out' = (c.1 - c.2) + (c.2 - c.1) := hout'
  subst hout'eq
  refine ⟨(c.1 - c.2) + (c.2 - c.1), qq, hq, ?_⟩
  constructor
  · intro hsum
    have hp : c.1 = c.2 := by omega
    change (eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk eqChkTM2.k₁ = [(0 : Fin 2)]
    simp [eqHaltCfg, eqChkTM2, hp]
  · intro hstk
    by_cases hp : c.1 = c.2
    · omega
    · have hstk1 : (eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk eqChkTM2.k₁
          = [(1 : Fin 2)] := by
        change (eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk eqChkTM2.k₁
          = [(1 : Fin 2)]
        simp [eqHaltCfg, eqChkTM2, hp]
      rw [hstk1] at hstk
      change [(1 : Fin 2)] = [(0 : Fin 2)] at hstk
      simp at hstk

/-- Instance (unconditional): `leChkTM2` is simulated by `embed subCode`
at the `eqLePoly` fuel bound, via halt uniqueness over
`tm2_leChecker_sim`. -/
theorem tm2SimByOCode_leChkTM2 :
    TM2SimByOCode leChkTM2
      (fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
      ((0 : Fin 2) : leChkTM2.Γ leChkTM2.k₁) := by
  refine ⟨OCode.embed subCode, eqLePoly, fun c cfg t hrun hhalt => ?_⟩
  have huniq := tm2Run_halt_unique leChkTM2_step_none_of_halted
    (halt := leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2))
    (t0 := c.1 + c.2 + 3) (tm2_leChecker_sim c.1 c.2) rfl hrun hhalt
  obtain ⟨-, rfl⟩ := huniq
  have hagree := embed_evalnQ_fst_eq_evaln (eqLePoly.eval (c.1 + c.2)) subCode
    (Nat.pair c.1 c.2) (fun _ => false)
  rw [evaln_subCode_poly c.1 c.2] at hagree
  obtain ⟨⟨out', qq⟩, hq, hout'⟩ := Option.map_eq_some_iff.mp hagree
  have hout'eq : out' = c.1 - c.2 := hout'
  subst hout'eq
  refine ⟨c.1 - c.2, qq, hq, ?_⟩
  constructor
  · intro hsub
    have hp : c.1 ≤ c.2 := by omega
    change (leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
      ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk leChkTM2.k₁ = [(0 : Fin 2)]
    simp [leHaltCfg, leChkTM2, hp]
  · intro hstk
    by_cases hp : c.1 ≤ c.2
    · omega
    · have hstk1 : (leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk leChkTM2.k₁
          = [(1 : Fin 2)] := by
        change (leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk leChkTM2.k₁
          = [(1 : Fin 2)]
        simp [leHaltCfg, leChkTM2, hp]
      rw [hstk1] at hstk
      change [(1 : Fin 2)] = [(0 : Fin 2)] at hstk
      simp at hstk

/-- Concrete bridge (CONDITIONAL on the single-machine simulation
hypothesis `hsim`, here instantiated in the corollaries below): an
exhibit clause for one machine plus its OCode simulation yields
`TMConstructivePoly`. -/
theorem TMConstructivePoly.of_tm2_of_sim' (S : SlotData)
    {tm : Turing.BoolOracleFinTM2} {p : Polynomial Nat}
    {enc : Cost → List (tm.Γ tm.k₀)} {z o : tm.Γ tm.k₁} (hz : z ≠ o)
    (hTM : ∀ c, ∃ (cfg : tm.Cfg) (t : Nat),
      t ≤ p.eval (c.1 + c.2 + 1) ∧
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg ∧
      cfg.stk tm.k₁ = [if S.Qb c = true then z else o] ∧ cfg.1 = none)
    (hsim : TM2SimByOCode tm enc z) :
    TMConstructivePoly S := by
  obtain ⟨chk, q, hsim'⟩ := hsim
  refine ⟨chk, q, fun c => ?_⟩
  obtain ⟨cfg, t, -, hrun, hstk, hhalt⟩ := hTM c
  obtain ⟨out, qq, heval, hiff⟩ := hsim' c cfg t hrun hhalt
  refine ⟨out, qq, heval, ?_⟩
  by_cases hq : S.Qb c = true
  · have h1 : cfg.stk tm.k₁ = [z] := by rw [hstk]; simp [hq]
    have hout0 : out = 0 := hiff.mpr h1
    simp [hq, hout0]
  · have h1 : cfg.stk tm.k₁ = [o] := by rw [hstk]; simp [hq]
    have hne : cfg.stk tm.k₁ ≠ [z] := by
      rw [h1]
      intro hcon
      exact hz (List.singleton_inj.mp hcon).symm
    have hout0 : out ≠ 0 := fun h => hne (hiff.mp h)
    simp [hq, hout0]

/-- Proved one-direction translation, zero-pair property: the S20 TM2
exhibit clause plus the `checkerTM2` simulation instance (13c-04)
compose to `TMConstructivePoly` through the concrete bridge. -/
theorem tmConstructivePoly_zeroPair_of_tm2 (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = 0 ∧ c.2 = 0)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_tm2_of_sim' S
    (tm := checkerTM2) (p := Polynomial.X + 1)
    (enc := fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
    (z := ((0 : Fin 2) : checkerTM2.Γ checkerTM2.k₁))
    (o := ((1 : Fin 2) : checkerTM2.Γ checkerTM2.k₁))
  · intro h
    have h' : (0 : Fin 2) = 1 := h
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · intro c
    refine ⟨checkerTM2.haltList [if c.1 = 0 ∧ c.2 = 0 then (0 : Fin 2) else (1 : Fin 2)],
      c.1 + c.2 + 2, ?_, tm2_checker_zeroPair c.1 c.2, ?_, rfl⟩
    · have hev : (Polynomial.X + 1 : Polynomial Nat).eval (c.1 + c.2 + 1)
          = c.1 + c.2 + 2 := by simp
      omega
    · by_cases hq : S.Qb c = true
      · have hp : c.1 = 0 ∧ c.2 = 0 := (hS c).mp hq
        simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hq, hp]
      · have hp : ¬ (c.1 = 0 ∧ c.2 = 0) := fun h => hq ((hS c).mpr h)
        simp [Turing.BoolOracleFinTM2.haltList, checkerTM2, hq, hp]
  · exact tm2SimByOCode_checkerTM2

/-- Proved one-direction translation, equality property: the S23 TM2
exhibit clause plus the `eqChkTM2` simulation instance compose to
`TMConstructivePoly` through the concrete bridge. -/
theorem tmConstructivePoly_eqProp_of_tm2 (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 = c.2)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_tm2_of_sim' S
    (tm := eqChkTM2) (p := Polynomial.X + 2)
    (enc := fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
    (z := ((0 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁))
    (o := ((1 : Fin 2) : eqChkTM2.Γ eqChkTM2.k₁))
  · intro h
    have h' : (0 : Fin 2) = 1 := h
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · intro c
    refine ⟨eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
        ((List.replicate c.1 (1 : Fin 2)).drop c.2),
      c.1 + c.2 + 3, ?_, tm2_eqChecker_sim c.1 c.2, ?_, rfl⟩
    · have hev : (Polynomial.X + 2 : Polynomial Nat).eval (c.1 + c.2 + 1)
          = c.1 + c.2 + 3 := by simp
      omega
    · have hstk : (eqHaltCfg [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk eqChkTM2.k₁
          = [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)] := by
        simp [eqHaltCfg, eqChkTM2]
      rw [hstk]
      change [if c.1 = c.2 then (0 : Fin 2) else (1 : Fin 2)]
        = [if S.Qb c = true then (0 : Fin 2) else (1 : Fin 2)]
      by_cases hq : S.Qb c = true
      · have hp : c.1 = c.2 := (hS c).mp hq
        simp [hq, hp]
      · have hp : ¬ c.1 = c.2 := fun h => hq ((hS c).mpr h)
        simp [hq, hp]
  · exact tm2SimByOCode_eqChkTM2

/-- Proved one-direction translation, `≤` property: the S24 TM2 exhibit
clause plus the `leChkTM2` simulation instance compose to
`TMConstructivePoly` through the concrete bridge. -/
theorem tmConstructivePoly_leProp_of_tm2 (S : SlotData)
    (hS : ∀ c : Cost, (S.Qb c = true ↔ c.1 ≤ c.2)) :
    TMConstructivePoly S := by
  apply TMConstructivePoly.of_tm2_of_sim' S
    (tm := leChkTM2) (p := Polynomial.X + 2)
    (enc := fun c => List.replicate c.1 (1 : Fin 2) ++ [0] ++ List.replicate c.2 (1 : Fin 2))
    (z := ((0 : Fin 2) : leChkTM2.Γ leChkTM2.k₁))
    (o := ((1 : Fin 2) : leChkTM2.Γ leChkTM2.k₁))
  · intro h
    have h' : (0 : Fin 2) = 1 := h
    exact (by decide : (0 : Fin 2) ≠ 1) h'
  · intro c
    refine ⟨leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
        ((List.replicate c.1 (1 : Fin 2)).drop c.2),
      c.1 + c.2 + 3, ?_, tm2_leChecker_sim c.1 c.2, ?_, rfl⟩
    · have hev : (Polynomial.X + 2 : Polynomial Nat).eval (c.1 + c.2 + 1)
          = c.1 + c.2 + 3 := by simp
      omega
    · have hstk : (leHaltCfg [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
          ((List.replicate c.1 (1 : Fin 2)).drop c.2)).stk leChkTM2.k₁
          = [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)] := by
        simp [leHaltCfg, leChkTM2]
      rw [hstk]
      change [if c.1 ≤ c.2 then (0 : Fin 2) else (1 : Fin 2)]
        = [if S.Qb c = true then (0 : Fin 2) else (1 : Fin 2)]
      by_cases hq : S.Qb c = true
      · have hp : c.1 ≤ c.2 := (hS c).mp hq
        simp [hq, hp]
      · have hp : ¬ c.1 ≤ c.2 := fun h => hq ((hS c).mpr h)
        simp [hq, hp]
  · exact tm2SimByOCode_leChkTM2

/-! ## 35. Simultaneous impossibility at TM grade (single-fuel, scoped)

Scope, exactly: the single global fuel of `TMCodeSlot`/`TMBarrierSlot`
(§10-12) is a modelling choice of this TM formalization, not RUN 1607
text. The simultaneity and one-`Q` requirements are RUN 1607 spec
(`record/TETHER_VPVNP_TRANSFER_RECORD.md:24457` conjunction,
`:24460` one-Q, `:24467` not-filled-by-staging). The pump below needs,
in every regime, the extra attainability axiom A4 (for every breaking
candidate and every query count, some code in the universal class
attains the breaking clock with that query count at the empty
oracle); A4 is named, not derived here. Its independence is witnessed
by the evasion separating model in `lean/CandidateCoverageShadow.lean`
(loop item1_07, `evasionBarrier`/`evasion_not_attainable`), so in
generalized clock regimes the coverage conclusion is conditional on
A4. Phase variants that split the clocks, preds, or `Q` are
spec-changes elsewhere, not filled or refuted here.

Claim made here, and only here: `TMBarrierSlot` as defined in §12 is
empty (`no_tmBarrierSlot`), because its single fuel pins every cost
to that fuel and the pump codes attain every query count there. No
claim that slot (ii) in general is impossible, and no filler existence
is claimed. The behaviour-grade toy inhabitant
`engineeredCodeBarrierSlot` stays in `lean/CandidateShadow.lean`
(a stipulated toy, not ported here). -/

/-- Pump code: `q` executed queries, unconditional, on input 0. -/
def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval :
    ∀ (k n : Nat), ∃ y,
      OEvalnQ (fun _ => false) (k + 1) (pumpCode n) 0 = some (y, n) := by
  intro k n
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ]
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨Nat.pair 0 y, ?_⟩
    simp [pumpCode, OEvalnQ, hy]
    omega

theorem pump_tmCost (k q : Nat) :
    tmCost (fun _ => false) (k + 1) (pumpCode q) 0 = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval k q
  simp [tmCost, hy]

theorem tmCost_zero (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O 0 c x = (0, 0) := by
  simp [tmCost, OEvalnQ]

/-- Every TM cost has the fixed bits coordinate `fuel`. -/
theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases h : OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

/-- `TMBarrierSlot` as defined (§12, single fuel) is empty: at fuel
`k + 1` the pump codes attain every cost `(k + 1, q)` at the empty
oracle, so `universalProofTM` forces `Qb (k + 1, q) = true` for every
`q`, contradicting `breakRel`; at fuel 0 every cost is `(0, 0)`,
contradicting `cost_nonconstant`. Scoped as in the §35 header: this
is the single-fuel definition, not slot (ii) in general. -/
theorem no_tmBarrierSlot : ¬ Nonempty TMBarrierSlot := by
  rintro ⟨C⟩
  cases hfuel : C.fuel with
  | zero =>
    obtain ⟨p, q, hpq⟩ := C.cost_nonconstant
    apply hpq
    have hp : C.oracleCost (fun _ => false) p = (0, 0) := by
      rw [C.tm_consistent]
      simp [hfuel, tmCost_zero]
    have hq : C.oracleCost (fun _ => false) q = (0, 0) := by
      rw [C.tm_consistent]
      simp [hfuel, tmCost_zero]
    rw [hp, hq]
  | succ k =>
    obtain ⟨O, p, hbreak⟩ := C.breakRel
    -- Name the query count of the breaking evaluation.
    obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) (k + 1) p.1 p.2
    have hcost : C.oracleCost O p = (k + 1, q') := by
      rw [C.tm_consistent]
      simp [hfuel, hq']
    have huniv := C.universalProofTM (pumpCode q', 0)
    have hemp : C.oracleCost (fun _ => false) (pumpCode q', 0) = (k + 1, q') := by
      rw [C.tm_consistent]
      simp [hfuel, pump_tmCost k q']
    rw [hemp] at huniv
    rw [hcost] at hbreak
    rw [huniv] at hbreak
    exact Bool.noConfusion hbreak

/-! ## 36. TM-BETA slots (EXT-G adoption) and candidate N2

TM-BETA is an EXT-G adoption (`papers/loop_labelling_watson_03.md`,
section 3): EXT-G was adopted 2026-12-21 at user direction, is not
RUN 1607 text, and does not amend RUN 1607 (:24457), RUN 1610
(:24460) or RUN 1617 (:24467), which stand unchanged beside it; its
premises were underivable from that text and are supplied by the
adoption. Grade analysis (labelling_03 section 4): at SlotData and
OracleSlot grade EXT-G is conservative (cost is already a free
field there), and it is a genuine widening only at TM grade, where
`TMBetaSlot` below replaces the single `fuel` of `TMCodeSlot`
(section 10) by a builder-chosen `beta : OCode x Nat -> Nat` and
`tm_consistent` by `tm_consistent_beta`. Constant beta is a beta,
so original TM instances remain instances; the extension is
monotone over TM grade.

No contradiction with section 35: the single-fuel
`TMBarrierSlot` (sections 10 and 35) remains empty by
`no_tmBarrierSlot`. That is a statement about the constant-beta
admissibility class. `TMBetaBarrierSlot` below is a different,
wider admissibility class (different beta admissibility), and
section 35 claims nothing about it.

`candidateN2Beta` below is candidate N2 (natural clock
`clockNat3 = size + input + 1`, the P-N2* instance sentence) as an
instance of the completed `TMBetaBarrierSlot`, replayed
mechanically from `lean/CandidateAttainShadow.lean` (its
`candidateN2`, loop item1_17), together with the shadow lemmas
its proof chain depends on (`clock3_complete` and friends,
`AEvalnQ` bool-embed, `AtStar` witness). Its label here is exactly
the labelling_03 verdict: FILLER-UNDER-EXTENDED-SPEC (EXT-G +
P-N2*). Its RUN 1607-original label remains
UNDECIDABLE-FROM-TEXT, unchanged. No filler claim beyond the
candidateN2-under-EXT-G labelling, no claim about P vs NP, and
no circuit lower bound. The sister shadow rooms
(`lean/SquaredBoundShadow.lean`, `lean/BothCollapseShadow.lean`)
are read-only sources for this pass and are not edited. -/

/-- TM-grade slot data with a builder-chosen per-code/input clock
`beta` in place of the single `fuel` of `TMCodeSlot` (section 10):
the TM-BETA form of EXT-G (loop_labelling_watson_03 section 3).
`tm_consistent_beta` is the beta form of `tm_consistent`: the
Boolean cost is computed by `tmCost` at clock `beta p`. -/
structure TMBetaSlot where
  beta : OCode × Nat → Nat
  oracleCost : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent_beta : ∀ (O : OCode × Nat → Bool) (p : OCode × Nat),
    oracleCost O p = tmCost (fun n => O (OCode.query, n)) (beta p) p.1 p.2
  universalProofTM : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCost O p

/-- Completed TM-BETA barrier slot: `TMBetaSlot` plus the three
barrier-evasion fields of `TMBarrierSlot` (section 12), verbatim. -/
structure TMBetaBarrierSlot extends TMBetaSlot where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-! ### Replayed candidate-N2 machinery

The definitions and lemmas below are replayed mechanically from
`lean/CandidateAttainShadow.lean` (attribution there: machinery
copied from the item1 shadow files), as the dependency closure of
`candidateN2Beta`: syntactic `codeSize` with its decidable
equality and positivity, the `evalB` replica with
`costB_eq_tmCost`, the generated code table with completeness
(`mem_codesUpTo_self`), the clock-3 completeness and gap
(`clock3_complete`, `clock3_gap`, `clock3_witness_oracle`), the
natural clock `clockNat3`, the algebraic evaluator `AEvalnQ` with
its bool-embed lemma read off as `algCostNat`, and the `AtStar`
breakAlg witness. Statements and proofs are unchanged; the only
adaptations are in `candidateN2Beta` itself (structure and field
names, see its docstring) and the use of section 35's
`tmCost_mem` in place of the shadow's copy. -/

def codeSize : OCode → Nat
  | .zero => 1
  | .succ => 1
  | .left => 1
  | .right => 1
  | .query => 1
  | .pair cf cg => 1 + codeSize cf + codeSize cg
  | .comp cf cg => 1 + codeSize cf + codeSize cg
  | .prec cf cg => 1 + codeSize cf + codeSize cg
  | .rfind' cf => 1 + codeSize cf

theorem codeSize_pos : ∀ c, 1 ≤ codeSize c := by
  intro c
  cases c <;> simp [codeSize] <;> omega

def codeEqB : OCode → OCode → Bool
  | .zero, .zero => true
  | .succ, .succ => true
  | .left, .left => true
  | .right, .right => true
  | .query, .query => true
  | .pair a b, .pair c d => codeEqB a c && codeEqB b d
  | .comp a b, .comp c d => codeEqB a c && codeEqB b d
  | .prec a b, .prec c d => codeEqB a c && codeEqB b d
  | .rfind' a, .rfind' c => codeEqB a c
  | _, _ => false

theorem codeEqB_eq_true {a b : OCode} : codeEqB a b = true ↔ a = b := by
  induction a generalizing b with
  | zero => cases b <;> simp [codeEqB]
  | succ => cases b <;> simp [codeEqB]
  | left => cases b <;> simp [codeEqB]
  | right => cases b <;> simp [codeEqB]
  | query => cases b <;> simp [codeEqB]
  | pair cf cg ihf ihg => cases b <;> simp_all [codeEqB]
  | comp cf cg ihf ihg => cases b <;> simp_all [codeEqB]
  | prec cf cg ihf ihg => cases b <;> simp_all [codeEqB]
  | rfind' cf ihf => cases b <;> simp_all [codeEqB]

instance : DecidableEq OCode := fun a b =>
  if h : codeEqB a b = true then Decidable.isTrue (codeEqB_eq_true.mp h)
  else Decidable.isFalse (fun heq => h (codeEqB_eq_true.mpr heq))

def evalB (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cf x
    let (z, qz) ← evalB O B (F + 1) cg x
    return (Nat.pair y z, qy + qz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy) ← evalB O B (F + 1) cg x
    let (z, qz) ← evalB O B (F + 1) cf y
    return (z, qy + qz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB O B (F + 1) cf a) fun y => do
        let (_base, qb) ← evalB O B (F + 1) cf a
        let (i, qi) ← evalB O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← evalB O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx) ← evalB O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx)
      else do
        let (res, qr) ← evalB O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

theorem evalB_eq_OEvalnQ (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      F + codeSize c ≤ B → evalB O B F c x = OEvalnQ O F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x h
    have := codeSize_pos c
    omega
  | succ B ih =>
    intro F c x hbound
    cases F with
    | zero => simp [evalB, OEvalnQ]
    | succ F =>
      cases c with
      | zero => simp [evalB, OEvalnQ]
      | succ => simp [evalB, OEvalnQ]
      | left => simp [evalB, OEvalnQ]
      | right => simp [evalB, OEvalnQ]
      | query => simp [evalB, OEvalnQ]
      | pair cf cg =>
        have h1 := ih (F + 1) cf x (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | comp cf cg =>
        have h1 : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have h2 := ih (F + 1) cg x (by simp [codeSize] at hbound ⊢; omega)
        simp [evalB, OEvalnQ, h1, h2]
      | prec cf cg =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hcg : ∀ y, evalB O B (F + 1) cg y = OEvalnQ O (F + 1) cg y :=
          fun y => ih (F + 1) cg y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.prec cf cg) y
            = OEvalnQ O F (.prec cf cg) y :=
          fun y => ih F (.prec cf cg) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases m with
        | zero => simp [evalB, OEvalnQ, hcf]
        | succ m => simp [evalB, OEvalnQ, hcf, hcg, hrec]
      | rfind' cf =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = OEvalnQ O (F + 1) cf y :=
          fun y => ih (F + 1) cf y (by simp [codeSize] at hbound ⊢; omega)
        have hrec : ∀ y, evalB O B F (.rfind' cf) y
            = OEvalnQ O F (.rfind' cf) y :=
          fun y => ih F (.rfind' cf) y (by simp [codeSize] at hbound ⊢; omega)
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases hcfv : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [evalB, OEvalnQ, hcf, hcfv]
        | some p =>
          obtain ⟨y, qx⟩ := p
          cases y with
          | zero => simp [evalB, OEvalnQ, hcf, hcfv]
          | succ y => simp [evalB, OEvalnQ, hcf, hrec, hcfv]

def costB (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) : Cost :=
  match evalB O (F + codeSize c + 1) F c x with
  | some (_y, q) => (F, q)
  | none => (F, 0)

theorem costB_eq_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    costB O F c x = tmCost O F c x := by
  have h := evalB_eq_OEvalnQ O (F + codeSize c + 1) F c x (by omega)
  cases h2 : evalB O (F + codeSize c + 1) F c x with
  | none =>
    have h3 : OEvalnQ O F c x = none := by rw [← h]; exact h2
    simp [costB, tmCost, h2, h3]
  | some p =>
    obtain ⟨y, q⟩ := p
    have h3 : OEvalnQ O F c x = some (y, q) := by rw [← h]; exact h2
    simp [costB, tmCost, h2, h3]

def exactOf (prev : List (List OCode)) (i : Nat) : List OCode :=
  prev.getD i []

def codesExactSucc (prev : List (List OCode)) (m : Nat) : List OCode :=
  ((List.range (m + 2)).flatMap fun i =>
    let j := m + 1 - i
    if i = 0 ∨ j = 0 then []
    else
      (((exactOf prev (i - 1)).flatMap fun a =>
        (exactOf prev (j - 1)).map fun b => OCode.pair a b)
      ++ ((exactOf prev (i - 1)).flatMap fun a =>
        (exactOf prev (j - 1)).map fun b => OCode.comp a b)
      ++ ((exactOf prev (i - 1)).flatMap fun a =>
        (exactOf prev (j - 1)).map fun b => OCode.prec a b)))
  ++ (exactOf prev m).map OCode.rfind'

def codesBySize : Nat → List (List OCode)
  | 0 => []
  | 1 => [[.zero, .succ, .left, .right, .query]]
  | n + 2 =>
    let prev := codesBySize (n + 1)
    prev ++ [codesExactSucc prev n]

def codesUpTo (n : Nat) : List OCode := (codesBySize n).flatten

theorem getD_append_left {α : Type} (l l' : List α) (i : Nat)
    (h : i < l.length) (d : α) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]

theorem getD_append_last {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

theorem getD_mem_of_lt {α : Type} (l : List α) (i : Nat)
    (h : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [Option.getD_some]
  exact List.getElem_mem h

theorem codesBySize_length : ∀ n, (codesBySize n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m => simp [codesBySize, ih]

theorem codesBySize_succ_eq {n : Nat} (hn : 1 ≤ n) :
    codesBySize (n + 1)
      = codesBySize n ++ [codesExactSucc (codesBySize n) (n - 1)] := by
  conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
  simp [codesBySize, show (n - 1) + 1 = n by omega]

def exactList (i : Nat) : List OCode := (codesBySize i).getD (i - 1) []

theorem exactList_succ {i : Nat} (hi : 1 ≤ i) :
    exactList (i + 1) = codesExactSucc (codesBySize i) (i - 1) := by
  unfold exactList
  rw [codesBySize_succ_eq hi]
  have h := getD_append_last (codesBySize i)
    (codesExactSucc (codesBySize i) (i - 1)) []
  rw [codesBySize_length] at h
  exact h

theorem exactOf_codesBySize :
    ∀ (n i : Nat), 1 ≤ i → i ≤ n →
      exactOf (codesBySize n) (i - 1) = exactList i := by
  intro n
  induction n with
  | zero =>
    intro i hi1 hin
    omega
  | succ n ih =>
    intro i hi1 hin
    by_cases htop : i = n + 1
    · subst htop
      rfl
    · have hin' : i ≤ n := by omega
      cases n with
      | zero => omega
      | succ m =>
        unfold exactOf exactList
        rw [codesBySize_succ_eq (by omega : 1 ≤ m + 1)]
        have hlt : i - 1 < (codesBySize (m + 1)).length := by
          rw [codesBySize_length]; omega
        rw [getD_append_left _ _ _ hlt]
        exact ih i hi1 hin'

theorem mem_codesExactSucc_rfind' {prev : List (List OCode)} {m : Nat}
    {a : OCode} (ha : a ∈ exactOf prev m) :
    OCode.rfind' a ∈ codesExactSucc prev m := by
  simp [codesExactSucc, ha]

theorem mem_codesExactSucc_pair {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.pair a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_codesExactSucc_comp {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.comp a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_codesExactSucc_prec {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.prec a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_exactList : ∀ c : OCode, c ∈ exactList (codeSize c) := by
  intro c
  induction c with
  | zero => decide
  | succ => decide
  | left => decide
  | right => decide
  | query => decide
  | pair cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.pair cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_pair hf hg (by omega) (by omega)
      (by omega) (by omega)
  | comp cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.comp cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_comp hf hg (by omega) (by omega)
      (by omega) (by omega)
  | prec cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.prec cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_prec hf hg (by omega) (by omega)
      (by omega) (by omega)
  | rfind' cf ihf =>
    have hs := codeSize_pos cf
    have hsize : codeSize (OCode.rfind' cf) = codeSize cf + 1 := by
      simp only [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    apply mem_codesExactSucc_rfind'
    rw [exactOf_codesBySize _ _ hs (by omega)]
    exact ihf

theorem mem_codesUpTo_self : ∀ c : OCode, c ∈ codesUpTo (codeSize c) := by
  intro c
  unfold codesUpTo
  apply List.mem_flatten.mpr
  refine ⟨exactList (codeSize c), ?_, mem_exactList c⟩
  unfold exactList
  apply getD_mem_of_lt
  rw [codesBySize_length]
  have := codeSize_pos c
  omega

theorem mem_codesUpTo2_of_size_le {c : OCode} (h : codeSize c ≤ 2) :
    c ∈ codesUpTo 2 := by
  have hpos := codeSize_pos c
  have hmem := mem_codesUpTo_self c
  have hcases : codeSize c = 1 ∨ codeSize c = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1] at hmem
    have hsucc : codesBySize 2
        = codesBySize 1 ++ [codesExactSucc (codesBySize 1) 0] :=
      codesBySize_succ_eq (by norm_num)
    unfold codesUpTo at hmem ⊢
    rw [hsucc]
    simp only [List.flatten_append, List.mem_append]
    exact Or.inl hmem
  · rwa [h2] at hmem

/-- Clock-3 spectrum table: codes of size <= 2 at their determined
input `2 - size` (natural clock size+input+1 = 3). -/
def clock3Costs (O : Nat → Bool) : List Cost :=
  (codesUpTo 2).flatMap fun c =>
    if codeSize c ≤ 2 then [costB O 3 c (2 - codeSize c)] else []

/-- Completeness: every clock-3 cost is in the generated table
(via `mem_codesUpTo_self` completeness from item1_08). -/
theorem clock3_complete {c : OCode} {x : Nat}
    (h : codeSize c + x + 1 = 3) :
    tmCost (fun _ => false) 3 c x ∈ clock3Costs (fun _ => false) := by
  have hsize : codeSize c ≤ 2 := by omega
  have hx : 2 - codeSize c = x := by omega
  rw [← costB_eq_tmCost]
  unfold clock3Costs
  apply List.mem_flatMap.mpr
  refine ⟨c, mem_codesUpTo2_of_size_le hsize, ?_⟩
  simp only [hsize, if_true, hx]
  exact List.mem_singleton_self _

/-- The clock-3 gap is genuine over ALL codes (completeness above),
not only over the generated table. -/
theorem clock3_gap : (3, 2) ∉ clock3Costs (fun _ => false) := by
  decide

theorem clock3_witness_oracle :
    tmCost (fun n => Nat.testBit 1 n) 3 (.rfind' .query) 0 = (3, 2) := by
  rw [← costB_eq_tmCost]
  decide

def clockNat3 (p : OCode × Nat) : Nat := codeSize p.1 + p.2 + 1

def witness3Pair : OCode × Nat := (.rfind' .query, 0)

def AEvalnQ (At : Nat → Int) : Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _ => fun _ => none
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
    return ((if At n = 1 then 1 else if At n = 2 then 2 else 0), 1)
  | k + 1, .pair cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx) ← AEvalnQ At (k + 1) cf n
    let (y, qy) ← AEvalnQ At (k + 1) cg n
    return (Nat.pair x y, qx + qy)
  | k + 1, .comp cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx) ← AEvalnQ At (k + 1) cg n
    let (y, qy) ← AEvalnQ At (k + 1) cf x
    return (y, qx + qy)
  | k + 1, .prec cf cg => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m =>
      m.casesOn (AEvalnQ At (k + 1) cf a) fun y => do
        let (_base, qb) ← AEvalnQ At (k + 1) cf a
        let (i, qi) ← AEvalnQ At k (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← AEvalnQ At (k + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | k + 1, .rfind' cf => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m => do
      let (x, qx) ← AEvalnQ At (k + 1) cf (Nat.pair a m)
      if x = 0 then
        return (m, qx)
      else do
        let (res, qr) ← AEvalnQ At k (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

/-- Bool-embedded algebraic access reproduces Boolean evaluation
(costA_bool at evaluator grade, by induction on fuel/code). -/
theorem AEvalnQ_bool_embed (O : Nat → Bool) :
    ∀ (k : Nat) (c : OCode) (x : Nat),
      AEvalnQ (fun n => if O n then (1 : Int) else 0) k c x
        = OEvalnQ O k c x := by
  intro k
  induction k with
  | zero => intro c x; simp [AEvalnQ, OEvalnQ]
  | succ k ihk =>
    intro c
    induction c with
    | zero => intro x; simp [AEvalnQ, OEvalnQ]
    | succ => intro x; simp [AEvalnQ, OEvalnQ]
    | left => intro x; simp [AEvalnQ, OEvalnQ]
    | right => intro x; simp [AEvalnQ, OEvalnQ]
    | query =>
      intro x
      cases hO : O x <;> simp [AEvalnQ, OEvalnQ, hO]
    | pair cf cg ihf ihg =>
      intro x
      simp only [AEvalnQ, OEvalnQ, ihf, ihg]
    | comp cf cg ihf ihg =>
      intro x
      simp only [AEvalnQ, OEvalnQ, ihf, ihg]
    | prec cf cg ihf ihg =>
      intro x
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have hrec : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
            (.prec cf cg) (Nat.pair a m)
          = OEvalnQ O k (.prec cf cg) (Nat.pair a m) := ihk _ _
      cases hg : (guard (Nat.pair a m ≤ k) : Option Unit) with
      | none => simp [AEvalnQ, OEvalnQ, hg]
      | some _ =>
        cases hcf : AEvalnQ (fun n => if O n then (1 : Int) else 0)
            (k + 1) cf a with
        | none =>
          have h1 : OEvalnQ O (k + 1) cf a = none := by
            rw [← ihf a]; exact hcf
          simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
        | some p =>
          obtain ⟨base, qb⟩ := p
          have h1 : OEvalnQ O (k + 1) cf a = some (base, qb) := by
            rw [← ihf a]; exact hcf
          cases m with
          | zero => simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
          | succ m =>
            have hrec' : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                  (.prec cf cg) (Nat.pair a m)
                = OEvalnQ O k (.prec cf cg) (Nat.pair a m) := ihk _ _
            cases hprec : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                (.prec cf cg) (Nat.pair a m) with
            | none =>
              have h2 : OEvalnQ O k (.prec cf cg) (Nat.pair a m) = none := by
                rw [← hrec']; exact hprec
              simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hprec, h2]
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have h2 : OEvalnQ O k (.prec cf cg) (Nat.pair a m)
                  = some (i, qi) := by
                rw [← hrec']; exact hprec
              cases hcg : AEvalnQ (fun n => if O n then (1 : Int) else 0)
                  (k + 1) cg (Nat.pair a (Nat.pair m i)) with
              | none =>
                have h3 : OEvalnQ O (k + 1) cg (Nat.pair a (Nat.pair m i))
                    = none := by
                  rw [← ihg]; exact hcg
                simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hprec, h2, hcg, h3]
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have h3 : OEvalnQ O (k + 1) cg (Nat.pair a (Nat.pair m i))
                    = some (z, qz) := by
                  rw [← ihg]; exact hcg
                simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hprec, h2, hcg, h3]
    | rfind' cf ihf =>
      intro x
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      cases hg : (guard (Nat.pair a m ≤ k) : Option Unit) with
      | none => simp [AEvalnQ, OEvalnQ, hg]
      | some _ =>
        cases hcf : AEvalnQ (fun n => if O n then (1 : Int) else 0)
            (k + 1) cf (Nat.pair a m) with
        | none =>
          have h1 : OEvalnQ O (k + 1) cf (Nat.pair a m) = none := by
            rw [← ihf]; exact hcf
          simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
        | some p =>
          obtain ⟨y0, qx⟩ := p
          have h1 : OEvalnQ O (k + 1) cf (Nat.pair a m) = some (y0, qx) := by
            rw [← ihf]; exact hcf
          cases y0 with
          | zero => simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
          | succ y0 =>
            have hrec : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                  (.rfind' cf) (Nat.pair a (m + 1))
                = OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1)) := ihk _ _
            cases hrec' : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                (.rfind' cf) (Nat.pair a (m + 1)) with
            | none =>
              have h2 : OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1)) = none := by
                rw [← hrec]; exact hrec'
              simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hrec', h2]
            | some pp =>
              obtain ⟨res, qr⟩ := pp
              have h2 : OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1))
                  = some (res, qr) := by
                rw [← hrec]; exact hrec'
              simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hrec', h2]

/-- Algebraic cost at natural clock, via AEvalnQ (tmCost shape). -/
def algCostNat (At : (OCode × Nat) → Int) (p : OCode × Nat) : Cost :=
  match AEvalnQ (fun n => At (OCode.query, n)) (clockNat3 p) p.1 p.2 with
  | some (_y, q) => (clockNat3 p, q)
  | none => (clockNat3 p, 0)

theorem algCostNat_bool (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostNat (fun a => if O a then (1 : Int) else 0) p
      = tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2 := by
  unfold algCostNat tmCost
  rw [AEvalnQ_bool_embed]

def qBFin : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (3, 2) then false else true

theorem qBFin_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h3 : c ≠ (3, 2)) :
    qBFin c = true := by
  simp [qBFin, h1, h3]

/-- Algebraic oracle pattern for the breakAlg witness: value 2
exactly at the first query point (query,0), else 0. -/
def AtStar : (OCode × Nat) → Int :=
  fun a => if a = (OCode.query, 0) then 2 else 0

theorem AEvalnQ_atStar_witness :
    AEvalnQ (fun n => AtStar (OCode.query, n)) 3 (.rfind' .query) 0
      = some (1, 2) := by
  simp [AEvalnQ, AtStar]
  decide

theorem algCostNat_atStar_witness :
    algCostNat AtStar witness3Pair = (3, 2) := by
  unfold algCostNat
  have hclock : clockNat3 witness3Pair = 3 := rfl
  rw [hclock]
  simp [witness3Pair, AEvalnQ_atStar_witness]

/-- Candidate N2 as a `TMBetaBarrierSlot` instance (EXT-G + P-N2*
labelling, see section 36 header): `beta := clockNat3`
(size + input + 1, P-N2* sentence of loop_labelling_watson_03
section 3), `Qb := qBFin` with false-set `{(1, 0), (3, 2)}`,
`oracleCost` computed by `tmCost` at `beta p`, `algCost :=
algCostNat` via `AEvalnQ`, `f := (1, 0)`, bounded violators at
`N = 6`, `breakAlg` witnessed by `AtStar`. Proof text is the
shadow `candidateN2` verbatim apart from the structure and
field adaptations named here (`beta`, `tm_consistent_beta`,
`universalProofTM`). Labelled FILLER-UNDER-EXTENDED-SPEC
(EXT-G + P-N2*) only, per loop_labelling_watson_03 section 5;
its RUN 1607-original label is UNDECIDABLE-FROM-TEXT,
unchanged. No filler claim beyond that labelling. -/
def candidateN2Beta : TMBetaBarrierSlot where
  beta := clockNat3
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2
  algCost := algCostNat
  Qb := qBFin
  f := (1, 0)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockNat3 p) p.1 p.2
    show qBFin (tmCost (fun _ => false) (clockNat3 p) p.1 p.2) = true
    rw [hq]
    apply qBFin_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [clockNat3] at h1
      have := codeSize_pos p.1
      omega
    · intro hcon
      have hclock : clockNat3 p = 3 := congrArg Prod.fst hcon
      have hq3 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 3 p.1 p.2 = (3, 2) := by
        have htmp := hq
        rw [hclock, hq3] at htmp
        exact htmp
      have hmem := clock3_complete (c := p.1) (x := p.2) hclock
      rw [hcost] at hmem
      exact clock3_gap hmem
  hf_notQ := by simp [qBFin]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨witness3Pair, (.zero, 1), by simp [witness3Pair]⟩
  cost_nonconstant := by
    refine ⟨(.zero, 1), (.query, 1), ?_⟩
    have h1 : clockNat3 (OCode.zero, 1) = 3 := rfl
    have h2 : clockNat3 (OCode.query, 1) = 3 := rfl
    show tmCost (fun _ => false) (clockNat3 (OCode.zero, 1)) OCode.zero 1
      ≠ tmCost (fun _ => false) (clockNat3 (OCode.query, 1)) OCode.query 1
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostNat (fun a => if O a then (1 : Int) else 0) p = _
    exact algCostNat_bool O p
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, witness3Pair, ?_⟩
    show qBFin (tmCost (fun n => Nat.testBit 1 n) (clockNat3 witness3Pair)
      (.rfind' .query) 0) = false
    have h1 : clockNat3 witness3Pair = 3 := rfl
    rw [h1, clock3_witness_oracle]
    simp [qBFin]
  breakAlg := by
    refine ⟨AtStar, witness3Pair, ?_, ?_⟩
    · intro a ha
      by_cases h : a = (OCode.query, 0)
      · subst h
        simp [AtStar] at ha
      · simp [AtStar, h]
    · show qBFin (algCostNat AtStar witness3Pair) = false
      rw [algCostNat_atStar_witness]
      simp [qBFin]
  boundedViolators := by
    refine ⟨6, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h3 : c = (3, 2)
      · subst h3; simp [bits, actions] at hc
      · exact qBFin_true_of_ne h1 h3

/-! ## 37. Candidate N3 at TM-BETA (size clock)

`candidateN3Beta` below is candidate N3 as a `TMBetaBarrierSlot`
instance (section 36): one beta on both sides, `beta := sizeClock`,
i.e. `beta p = codeSize p.1`, the P-N3* instance sentence of
loop_labelling_watson_03 section 3 ("cost(p,O) := tmCost(O,
codeSize(code)) on OCode x Nat, one fuel for universal and breaking
sides"). `Qb := sizeQb` with false-set `{(0, 1), (4, 4)}` and
`f := (0, 1)`; `oracleCost` is `tmCost` at `beta p`
(`tm_consistent_beta` by `rfl`); `algCost := algCostSizeEv` via the
section 36 `AEvalnQ` evaluator, exactly as in the shadow
`candidateN3`. The universal proof is the size-4 completeness
argument: at size 4 the empty-oracle spectrum chunk is kernel
`decide +kernel` (`size4_all_ok`, loop item1_20, standard trio),
inputs at or above the guard bound exhaust by `tmCost_guard`, so
`(4, 4)` is empty-unattainable while the oracle witness
`rfind' (pair query query)` attains it (`witness_oracle_cost`,
`breakRel`), and `AtStar` attains it algebraically (`breakAlg`).

Replayed mechanically from `lean/CandidateAttainShadow.lean`
(`candidateN3` and the `sizeEvasionBase` proof components it
reused), reusing section 36 machinery (`codeSize`, `costB` with
`costB_eq_tmCost`, the generated table with `exactList`,
`AEvalnQ` with `AEvalnQ_bool_embed`, `AtStar`). Adaptations are
only the structure/field names of section 36 (`beta`,
`tm_consistent_beta`, `universalProofTM`, `two_codes`,
`cost_nonconstant`) and dropping the shadow schema's trivial
predicates. Labelled FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-N3*)
only, per loop_labelling_watson_03 section 5; its RUN
1607-original label remains UNDECIDABLE-FROM-TEXT, unchanged. No
filler claim beyond that labelling, no claim about P vs NP, and
no circuit lower bound. -/

/-- Top-level fuel guard: input above the guard bound exhausts. -/
theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

set_option maxRecDepth 100000 in
/-- Kernel spectrum fact at size 4, clock = size: no size-4 code
at input < 4 attains (4,4) at the empty oracle.

PROOF NOTE (updated loop item1_20): plain `decide` over the
generated table fails to reduce (stuck on beta-redex code terms
from generation), but `decide +kernel` at raised maxRecDepth
succeeds kernel-side; standard trio only (see #print axioms). -/
theorem size4_all_ok :
    (exactList 4).all (fun c =>
      [0, 1, 2, 3].all (fun x => costB (fun _ => false) 4 c x != (4, 4)))
      = true := by
  decide +kernel

theorem size4_empty_ne {c : OCode} {x : Nat}
    (hc : codeSize c = 4) (hx : x < 4) :
    costB (fun _ => false) 4 c x ≠ (4, 4) := by
  have hmem : c ∈ exactList 4 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hxmem : x ∈ ([0, 1, 2, 3] : List Nat) := by
    interval_cases x <;> simp
  have hall := List.all_eq_true.mp size4_all_ok c hmem
  have hallx := List.all_eq_true.mp hall x hxmem
  simpa using hallx

def sizeClock (p : OCode × Nat) : Nat := codeSize p.1

def witnessCode : OCode := .rfind' (.prec .query .query)

def witnessPair : OCode × Nat := (witnessCode, 0)

theorem witnessCode_size : codeSize witnessCode = 4 := rfl

theorem witness_oracle_cost :
    tmCost (fun n => Nat.testBit 1 n) 4 witnessCode 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

def sizeQb : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 4) then false else true

theorem sizeQb_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 4)) :
    sizeQb c = true := by
  simp [sizeQb, h1, h4]

def sizeWitnessPair : OCode × Nat := (.rfind' (.pair .query .query), 0)

theorem AEvalnQ_atStar_size4 :
    AEvalnQ (fun n => AtStar (OCode.query, n)) 4
        (.rfind' (.pair .query .query)) 0
      = some (1, 4) := by
  simp [AEvalnQ, AtStar]
  decide

def algCostSizeEv : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    match AEvalnQ (fun n => At (OCode.query, n)) (sizeClock p) p.1 p.2 with
    | some (_y, q) => (sizeClock p, q)
    | none => (sizeClock p, 0)

theorem algCostSizeEv_atStar :
    algCostSizeEv AtStar sizeWitnessPair = (4, 4) := by
  unfold algCostSizeEv
  have hclock : sizeClock sizeWitnessPair = 4 := rfl
  rw [hclock]
  simp [sizeWitnessPair, AEvalnQ_atStar_size4]

/-- Candidate N3 as a `TMBetaBarrierSlot` instance (EXT-G + P-N3*
labelling, see section 37 header): `beta := sizeClock` with
`sizeClock p = codeSize p.1`, `Qb := sizeQb` false exactly at
`(0, 1)` and `(4, 4)`, `f := (0, 1)`, `algCost := algCostSizeEv`
via `AEvalnQ`, bounded violators at `N = 9`. -/
def candidateN3Beta : TMBetaBarrierSlot where
  beta := sizeClock
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (sizeClock p) p.1 p.2
  algCost := algCostSizeEv
  Qb := sizeQb
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (sizeClock p) p.1 p.2
    show sizeQb (tmCost (fun _ => false) (sizeClock p) p.1 p.2) = true
    rw [hq]
    apply sizeQb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [sizeClock] at h1
      have := codeSize_pos p.1
      omega
    · intro hcon
      have hsize : sizeClock p = 4 := congrArg Prod.fst hcon
      have hq4 : q = 4 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) (sizeClock p) p.1 p.2 = (4, 4) := by
        rw [hq, hsize, hq4]
      rw [hsize] at hcost
      have hsize' : codeSize p.1 = 4 := hsize
      by_cases hx : p.2 < 4
      · have hne := size4_empty_ne hsize' hx
        rw [costB_eq_tmCost] at hne
        exact hne hcost
      · have hg := tmCost_guard (O := fun _ => false) (k := 3)
          (c := p.1) (x := p.2) (by omega)
        rw [hg] at hcost
        simp at hcost
  hf_notQ := by simp [sizeQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨witnessPair, (.zero, 0), by simp [witnessPair, witnessCode]⟩
  cost_nonconstant := by
    refine ⟨witnessPair, (.zero, 0), ?_⟩
    have h1 : sizeClock witnessPair = 4 := witnessCode_size
    have h2 : sizeClock (OCode.zero, 0) = 1 := rfl
    show tmCost (fun _ => false) (sizeClock witnessPair) witnessCode 0
      ≠ tmCost (fun _ => false) (sizeClock (OCode.zero, 0)) OCode.zero 0
    rw [h1, h2]
    intro hcon
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) 4 witnessCode 0
    have hz : tmCost (fun _ => false) 1 OCode.zero 0 = (1, 0) := by
      simp [tmCost, OEvalnQ]
    rw [hq, hz] at hcon
    simp at hcon
  costA_bool := by
    intro O p
    show algCostSizeEv (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostSizeEv tmCost
    rw [AEvalnQ_bool_embed]
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, witnessPair, ?_⟩
    show sizeQb (tmCost (fun n => Nat.testBit 1 n) (sizeClock witnessPair)
      witnessCode 0) = false
    have h1 : sizeClock witnessPair = 4 := witnessCode_size
    rw [h1, witness_oracle_cost]
    simp [sizeQb]
  breakAlg := by
    refine ⟨AtStar, sizeWitnessPair, ?_, ?_⟩
    · intro a ha
      by_cases h : a = (OCode.query, 0)
      · subst h
        simp [AtStar] at ha
      · simp [AtStar, h]
    · show sizeQb (algCostSizeEv AtStar sizeWitnessPair) = false
      rw [algCostSizeEv_atStar]
      simp [sizeQb]
  boundedViolators := by
    refine ⟨9, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (4, 4)
      · subst h4; simp [bits, actions] at hc
      · exact sizeQb_true_of_ne h1 h4


/-! ## 38. Consumed-clock variant (P-N4*) and candidate N4

`ConsumedBetaSlot`/`ConsumedBetaBarrierSlot` below mirror the
fields of `TMBetaSlot`/`TMBetaBarrierSlot` (section 36) with the
P-N4* cost clause in place of `tm_consistent_beta`. The clause is
NOT `tmCost`-at-beta, and there is no free `beta` field. Exactly,
as in the shadow `candidateN4` cost definition being replayed:
`oracleCost` is the `evalB2`-based `costFun`, with the
empty-oracle consumed steps frozen as the bits coordinate and the
actual-oracle `evalB2` queries as actions. In full:
`fuelOf p = 2 ^ (codeSize p.1 + p.2 + 4)`,
`budgetOf p = fuelOf p + codeSize p.1 + 1`,
`clockFun p` is the consumed-step count of the empty-oracle
`evalB2` run of `p` at `(budgetOf p, fuelOf p)` (the whole budget
if that run exhausts), and
`costFun O p = (clockFun p, queries of the `evalB2` run of `p`
under `O` at `(budgetOf p, fuelOf p)`, zero on exhaustion)`.
The slot clause `tm_consistent_consumed` states
`oracleCost O p = costFun (fun n => O (OCode.query, n)) p` for
all `O` and `p`: the Boolean oracle of the slot is projected to
query inputs exactly as in `tm_consistent` (section 10), but the
cost itself is `costFun`, not `tmCost` at any clock. This is the
P-N4* instance sentence of loop_labelling_watson_03 section 3:
"cost(p,O) := (steps consumed by the empty-oracle evalB2 run of
p at fuelOf/budgetOf, queries of the O run)". Under labelling_03,
EXT-G/TM-BETA alone does not cover N4; P-N4* supplies exactly
this evaluator clause, so the candidate below is labelled under
the full EXT-G + P-N4* package.

`candidateN4Consumed` is candidate N4 as a
`ConsumedBetaBarrierSlot` instance, replayed mechanically from
`lean/CandidateAttainShadow.lean` (`candidateN4`, loop item1_18;
the same `evalB2A` machinery as in
`lean/ConsumedCandidateShadow.lean`, read-only there): `Qb :=
qBCons` with false-set `{(0, 1), (4, 16)}`, `f := (0, 1)`,
`algCost := algCostCons` via the Int-oracle evaluator `evalB2A`
with its bool-embed lemma. The universal side is the
queries-at-most-consumed bound (`evalB2_queries_le_consumed`,
read off at the empty oracle as
`costFun_empty_queries_le_clock`, plus `clockFun_pos`):
empty-oracle costs never attain `(4, 16)` nor `(0, 1)`
(`costFun_empty_ne`). The breaking side is the rfind loop pair:
`loop_oracle_cost` attains `(4, 16)` under the `< 15` oracle
(`breakRel`), and `AtLoop` attains it algebraically
(`algCostCons_atLoop`, `breakAlg`); bounded violators at
`N = 21`.

Labelled FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-N4*) only, per
loop_labelling_watson_03 section 5; its RUN 1607-original label
remains UNDECIDABLE-FROM-TEXT, unchanged. No filler claim beyond
that labelling, no claim about P vs NP, and no circuit lower
bound. -/

/-! ### Replayed consumed-clock machinery

The definitions and lemmas below are replayed mechanically from
`lean/CandidateAttainShadow.lean` (class 4 and loop item1_18
segments), as the dependency closure of `candidateN4Consumed`:
the steps-counting evaluator `evalB2` with
`evalB2_queries_le_consumed` and `evalB2_consumed_pos` (hence
`clockFun_pos`), `fuelOf`/`budgetOf`/`clockFun`/`costFun` with
`costFun_empty_queries_le_clock` and `costFun_empty_ne`, the
loop witness (`loopCode`, `loopPair`, `loopClock`,
`loop_oracle_cost`), the Int-oracle evaluator `evalB2A` with
`evalB2A_bool_embed` read off as `algCostCons`, and the `AtLoop`
breakAlg witness. Statements and proofs are unchanged; the only
adaptations are in `candidateN4Consumed` itself (structure and
field names, the projected-oracle form of `oracleCost`, see its
docstring). Uses section 36 machinery (`codeSize`). -/

def evalB2 (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0, 1)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0, 1)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0, 1)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0, 1)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2 O B (F + 1) cf x
    let (z, qz, cz) ← evalB2 O B (F + 1) cg x
    return (Nat.pair y z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2 O B (F + 1) cg x
    let (z, qz, cz) ← evalB2 O B (F + 1) cf y
    return (z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB2 O B (F + 1) cf a) fun y => do
        let (_b, qb, cb) ← evalB2 O B (F + 1) cf a
        let (i, qi, ci) ← evalB2 O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz, cz) ← evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz, 1 + cb + ci + cz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx, cx) ← evalB2 O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx, 1 + cx)
      else do
        let (res, qr, cr) ← evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr, 1 + cx + cr)

/-- Queries never exceed consumed steps, for any oracle. -/
theorem evalB2_queries_le_consumed :
    ∀ (B F : Nat) (c : OCode) (x : Nat) (O : Nat → Bool)
      (y q cons : Nat),
      evalB2 O B F c x = some (y, q, cons) → q ≤ cons := by
  intro B
  induction B with
  | zero =>
    intro F c x O y q cons h
    simp [evalB2] at h
  | succ B ih =>
    intro F c x O y q cons h
    cases F with
    | zero => simp [evalB2] at h
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | query =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cf x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cg x with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              have i1 := ih (F + 1) cf x O y1 q1 c1 h1
              have i2 := ih (F + 1) cg x O y2 q2 c2 h2
              omega
        · simp [evalB2, hx] at h
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cg x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cf y1 with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              have i1 := ih (F + 1) cf y1 O y2 q2 c2 h2
              have i2 := ih (F + 1) cg x O y1 q1 c1 h1
              omega
        · simp [evalB2, hx] at h
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2, hx, guard_true, Nat.unpaired, Nat.unpair_pair] at h
            exact ih (F + 1) cf a O y q cons h
          | succ n =>
            cases h1 : evalB2 O B (F + 1) cf a with
            | none => simp [evalB2, hx, h1] at h
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              cases h2 : evalB2 O B F (.prec cf cg) (Nat.pair a n) with
              | none => simp [evalB2, hx, h1, h2] at h
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                cases h3 : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none => simp [evalB2, hx, h1, h2, h3] at h
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  simp [evalB2, hx, h1, h2, h3] at h
                  have i1 := ih (F + 1) cf a O _ qb cb h1
                  have i2 := ih F (.prec cf cg) (Nat.pair a n) O i qi ci h2
                  have i3 := ih (F + 1) cg (Nat.pair a (Nat.pair n i)) O z qz cz h3
                  omega
        · simp [evalB2, hx] at h
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2 O B (F + 1) cf (Nat.pair a m) with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            have icf := ih (F + 1) cf (Nat.pair a m) O y0 qx cx h1
            by_cases hy : y0 = 0
            · simp [evalB2, hx, h1, hy] at h
              omega
            · cases h2 : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalB2, hx, h1, h2, hy] at h
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                simp [evalB2, hx, h1, h2, hy] at h
                have irec := ih F (.rfind' cf) (Nat.pair a (m + 1)) O res qr cr h2
                omega
        · simp [evalB2, hx] at h

def fuelOf (p : OCode × Nat) : Nat := 2 ^ (codeSize p.1 + p.2 + 4)

def budgetOf (p : OCode × Nat) : Nat := fuelOf p + codeSize p.1 + 1

/-- Evaluator-computed clock: steps consumed at the empty oracle
(all of the budget if evaluation exhausts). -/
def clockFun (p : OCode × Nat) : Nat :=
  match evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | some (_, _, c) => c
  | none => budgetOf p

/-- Class-4 cost: (evaluator-consumed clock, oracle queries). -/
def costFun (O : Nat → Bool) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2 O (budgetOf p) (fuelOf p) p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

/-- Empty-oracle queries never exceed the empty-oracle consumed
clock (same evaluator, same oracle): the bound the evasion uses. -/
theorem costFun_empty_queries_le_clock {p : OCode × Nat} :
    (costFun (fun _ => false) p).2 ≤ clockFun p := by
  unfold costFun clockFun
  cases h1 : evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | none => simp
  | some r =>
    obtain ⟨y, q, c⟩ := r
    have hle := evalB2_queries_le_consumed (budgetOf p) (fuelOf p) p.1 p.2
      (fun _ => false) y q c h1
    simp [h1]
    exact hle

theorem evalB2_consumed_pos :
    ∀ (B F : Nat) (c : OCode) (x : Nat) (O : Nat → Bool)
      (y q cons : Nat),
      evalB2 O B F c x = some (y, q, cons) → 1 ≤ cons := by
  intro B
  induction B with
  | zero =>
    intro F c x O y q cons h
    simp [evalB2] at h
  | succ B ih =>
    intro F c x O y q cons h
    cases F with
    | zero => simp [evalB2] at h
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | query =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cf x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cg x with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              omega
        · simp [evalB2, hx] at h
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cg x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cf y1 with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              omega
        · simp [evalB2, hx] at h
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2, hx, guard_true, Nat.unpaired, Nat.unpair_pair] at h
            exact ih (F + 1) cf a O y q cons h
          | succ n =>
            cases h1 : evalB2 O B (F + 1) cf a with
            | none => simp [evalB2, hx, h1] at h
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              cases h2 : evalB2 O B F (.prec cf cg) (Nat.pair a n) with
              | none => simp [evalB2, hx, h1, h2] at h
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                cases h3 : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none => simp [evalB2, hx, h1, h2, h3] at h
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  simp [evalB2, hx, h1, h2, h3] at h
                  omega
        · simp [evalB2, hx] at h
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2 O B (F + 1) cf (Nat.pair a m) with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            by_cases hy : y0 = 0
            · simp [evalB2, hx, h1, hy] at h
              omega
            · cases h2 : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalB2, hx, h1, h2, hy] at h
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                simp [evalB2, hx, h1, h2, hy] at h
                omega
        · simp [evalB2, hx] at h

theorem clockFun_pos (p : OCode × Nat) : 1 ≤ clockFun p := by
  unfold clockFun
  cases h : evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | none =>
    simp [budgetOf, fuelOf]
  | some r =>
    obtain ⟨y, q, c⟩ := r
    simp only [h]
    exact evalB2_consumed_pos _ _ _ _ _ _ _ _ h

/-- The rfind loop code: empty oracle stops after 1 iteration
(consumed 4); oracle true below 15 iterates 16 times. -/
def loopCode : OCode := .rfind' (.comp .query .right)

def loopPair : OCode × Nat := (loopCode, 0)

set_option maxRecDepth 100000 in
theorem loopClock : clockFun loopPair = 4 := by
  simp [clockFun, loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

set_option maxRecDepth 100000 in
theorem loop_oracle_cost :
    costFun (fun n => decide (n < 15)) loopPair = (4, 16) := by
  unfold costFun
  rw [loopClock]
  congr 1
  simp [loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

/-- Empty-oracle consumed costs never attain the loop pair (4,16)
nor the cheap point (0,1): the universal side of the evasion. -/
theorem costFun_empty_ne {p : OCode × Nat} :
    costFun (fun _ => false) p ≠ (4, 16)
    ∧ costFun (fun _ => false) p ≠ (0, 1) := by
  constructor
  · intro h
    have hle := costFun_empty_queries_le_clock (p := p)
    have h4 : clockFun p = 4 := congrArg Prod.fst h
    rw [h] at hle
    simp [h4] at hle
  · intro h
    have hpos := clockFun_pos p
    have h0 : clockFun p = 0 := congrArg Prod.fst h
    omega

def evalB2A (At : Nat → Int) : Nat → Nat → OCode → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0, 1)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0, 1)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0, 1)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0, 1)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return ((if At x = 1 then 1 else if At x = 2 then 2 else 0), 1, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2A At B (F + 1) cf x
    let (z, qz, cz) ← evalB2A At B (F + 1) cg x
    return (Nat.pair y z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2A At B (F + 1) cg x
    let (z, qz, cz) ← evalB2A At B (F + 1) cf y
    return (z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB2A At B (F + 1) cf a) fun y => do
        let (_b, qb, cb) ← evalB2A At B (F + 1) cf a
        let (i, qi, ci) ← evalB2A At B F (.prec cf cg) (Nat.pair a y)
        let (z, qz, cz) ← evalB2A At B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz, 1 + cb + ci + cz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx, cx) ← evalB2A At B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx, 1 + cx)
      else do
        let (res, qr, cr) ← evalB2A At B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr, 1 + cx + cr)

theorem evalB2A_bool_embed (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      evalB2A (fun n => if O n then (1 : Int) else 0) B F c x
        = evalB2 O B F c x := by
  intro B
  induction B with
  | zero => intro F c x; simp [evalB2A, evalB2]
  | succ B ih =>
    intro F c x
    cases F with
    | zero => simp [evalB2A, evalB2]
    | succ F =>
      cases c with
      | zero => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | succ => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | left => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | right => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | query =>
        by_cases hx : x ≤ F
        · cases hO : O x <;> simp [evalB2A, evalB2, hx, hO]
        · simp [evalB2A, evalB2, hx]
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cf x with
          | none =>
            have h1' : evalB2 O B (F + 1) cf x = none := by
              rw [← ih (F + 1) cf x]; exact h1
            simp [evalB2A, evalB2, hx, h1, h1']
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            have h1' : evalB2 O B (F + 1) cf x = some (y1, q1, c1) := by
              rw [← ih (F + 1) cf x]; exact h1
            cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cg x with
            | none =>
              have h2' : evalB2 O B (F + 1) cg x = none := by
                rw [← ih (F + 1) cg x]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              have h2' : evalB2 O B (F + 1) cg x = some (y2, q2, c2) := by
                rw [← ih (F + 1) cg x]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
        · simp [evalB2A, evalB2, hx]
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cg x with
          | none =>
            have h1' : evalB2 O B (F + 1) cg x = none := by
              rw [← ih (F + 1) cg x]; exact h1
            simp [evalB2A, evalB2, hx, h1, h1']
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            have h1' : evalB2 O B (F + 1) cg x = some (y1, q1, c1) := by
              rw [← ih (F + 1) cg x]; exact h1
            cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cf y1 with
            | none =>
              have h2' : evalB2 O B (F + 1) cf y1 = none := by
                rw [← ih (F + 1) cf y1]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              have h2' : evalB2 O B (F + 1) cf y1 = some (y2, q2, c2) := by
                rw [← ih (F + 1) cf y1]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
        · simp [evalB2A, evalB2, hx]
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2A, evalB2, hx, guard_true, Nat.unpaired,
              Nat.unpair_pair]
            exact ih (F + 1) cf a
          | succ n =>
            cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cf a with
            | none =>
              have h1' : evalB2 O B (F + 1) cf a = none := by
                rw [← ih (F + 1) cf a]; exact h1
              simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1']
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              have h1' : evalB2 O B (F + 1) cf a = some (_b, qb, cb) := by
                rw [← ih (F + 1) cf a]; exact h1
              cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B F
                  (.prec cf cg) (Nat.pair a n) with
              | none =>
                have h2' : evalB2 O B F (.prec cf cg) (Nat.pair a n) = none := by
                  rw [← ih F (.prec cf cg) (Nat.pair a n)]; exact h2
                simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2']
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                have h2' : evalB2 O B F (.prec cf cg) (Nat.pair a n)
                    = some (i, qi, ci) := by
                  rw [← ih F (.prec cf cg) (Nat.pair a n)]; exact h2
                cases h3 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1)
                    cg (Nat.pair a (Nat.pair n i)) with
                | none =>
                  have h3' : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i))
                      = none := by
                    rw [← ih (F + 1) cg (Nat.pair a (Nat.pair n i))]; exact h3
                  simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', h3, h3']
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  have h3' : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i))
                      = some (z, qz, cz) := by
                    rw [← ih (F + 1) cg (Nat.pair a (Nat.pair n i))]; exact h3
                  simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', h3, h3']
        · simp [evalB2A, evalB2, hx]
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1)
              cf (Nat.pair a m) with
          | none =>
            have h1' : evalB2 O B (F + 1) cf (Nat.pair a m) = none := by
              rw [← ih (F + 1) cf (Nat.pair a m)]; exact h1
            simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1']
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            have h1' : evalB2 O B (F + 1) cf (Nat.pair a m) = some (y0, qx, cx) := by
              rw [← ih (F + 1) cf (Nat.pair a m)]; exact h1
            by_cases hy : y0 = 0
            · simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', hy]
            · cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B F
                  (.rfind' cf) (Nat.pair a (m + 1)) with
              | none =>
                have h2' : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
                    = none := by
                  rw [← ih F (.rfind' cf) (Nat.pair a (m + 1))]; exact h2
                simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', hy]
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                have h2' : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
                    = some (res, qr, cr) := by
                  rw [← ih F (.rfind' cf) (Nat.pair a (m + 1))]; exact h2
                simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', hy]
        · simp [evalB2A, evalB2, hx]

/-- Consumed-clock algebraic cost via evalB2A. -/
def algCostCons (At : (OCode × Nat) → Int) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2A (fun n => At (OCode.query, n)) (budgetOf p) (fuelOf p)
        p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

theorem algCostCons_bool (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostCons (fun a => if O a then (1 : Int) else 0) p
      = costFun (fun n => O (OCode.query, n)) p := by
  unfold algCostCons costFun clockFun
  rw [evalB2A_bool_embed]

def qBCons : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 16) then false else true

theorem qBCons_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 16)) :
    qBCons c = true := by
  simp [qBCons, h1, h4]

/-- Algebraic pattern attaining 16 loop queries: value 2 below 15. -/
def AtLoop : (OCode × Nat) → Int :=
  fun a => if a.2 < 15 then 2 else 0

set_option maxRecDepth 100000 in
theorem evalB2A_atLoop :
    ∃ cz, evalB2A (fun n => AtLoop (OCode.query, n)) (budgetOf loopPair)
        (fuelOf loopPair) loopCode 0 = some (15, 16, cz) := by
  simp only [evalB2A, AtLoop, loopPair, loopCode, fuelOf, budgetOf, codeSize]
  refine ⟨64, ?_⟩
  simp [evalB2A, AtLoop, loopPair, loopCode, fuelOf, budgetOf, codeSize]
  decide

theorem algCostCons_atLoop : algCostCons AtLoop loopPair = (4, 16) := by
  unfold algCostCons
  rw [loopClock]
  obtain ⟨cz, hcz⟩ := evalB2A_atLoop
  simp [loopPair] at hcz ⊢
  rw [hcz]

/-- Slot data at the consumed (P-N4*) cost clause: fields mirror
`TMBetaSlot` (section 36) except that there is no free `beta`
field and `tm_consistent_beta` is replaced by
`tm_consistent_consumed`, stating that `oracleCost` is the
`evalB2`-based `costFun` at the projected oracle (see the
section 38 header for the exact `costFun`/`clockFun`
definition). The bits coordinate is the empty-oracle consumed
clock `clockFun p`, computed by the evaluator, not chosen. -/
structure ConsumedBetaSlot where
  oracleCost : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent_consumed : ∀ (O : OCode × Nat → Bool) (p : OCode × Nat),
    oracleCost O p = costFun (fun n => O (OCode.query, n)) p
  universalProofTM : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCost O p

/-- Completed consumed-clock barrier slot:
`ConsumedBetaSlot` plus the three barrier-evasion fields of
`TMBarrierSlot` (section 12), verbatim. -/
structure ConsumedBetaBarrierSlot extends ConsumedBetaSlot where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- Candidate N4 as a `ConsumedBetaBarrierSlot` instance
(EXT-G + P-N4* labelling, see section 38 header):
`oracleCost := fun O p => costFun (fun n => O (OCode.query, n)) p`
(the shadow `candidateN4` cost `costFun` at the projected
oracle, matching the slot's Boolean-oracle signature),
`algCost := algCostCons` via `evalB2A`, `Qb := qBCons` false
exactly at `(0, 1)` and `(4, 16)`, `f := (0, 1)`, bounded
violators at `N = 21`. Proof text is the shadow `candidateN4`
verbatim apart from the structure/field adaptations named here
(`tm_consistent_consumed`, `universalProofTM`) and the oracle
projection in `oracleCost`/`breakRel`. -/
def candidateN4Consumed : ConsumedBetaBarrierSlot where
  oracleCost := fun O p => costFun (fun n => O (OCode.query, n)) p
  algCost := algCostCons
  Qb := qBCons
  f := (0, 1)
  tm_consistent_consumed := fun _ _ => rfl
  universalProofTM := by
    intro p
    show qBCons (costFun (fun _ => false) p) = true
    exact qBCons_true_of_ne costFun_empty_ne.2 costFun_empty_ne.1
  hf_notQ := by simp [qBCons]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨loopPair, (.zero, 0), by simp [loopPair, loopCode]⟩
  cost_nonconstant := by
    refine ⟨loopPair, (.zero, 0), ?_⟩
    have h1 : clockFun loopPair = 4 := loopClock
    have h2 : clockFun (OCode.zero, 0) = 1 := by
      simp [clockFun, budgetOf, fuelOf, codeSize, evalB2]
    show costFun (fun _ => false) loopPair
      ≠ costFun (fun _ => false) (OCode.zero, 0)
    intro hcon
    have hf := congrArg Prod.fst hcon
    simp [costFun, h1, h2] at hf
  costA_bool := by
    intro O p
    show algCostCons (fun a => if O a then (1 : Int) else 0) p = _
    exact algCostCons_bool O p
  breakRel := by
    refine ⟨fun a => decide (a.2 < 15), loopPair, ?_⟩
    show qBCons (costFun (fun n => decide (n < 15)) loopPair) = false
    rw [loop_oracle_cost]
    simp [qBCons]
  breakAlg := by
    refine ⟨AtLoop, loopPair, ?_, ?_⟩
    · intro a ha
      by_cases h : a.2 < 15
      · simp [AtLoop, h] at ha
      · simp [AtLoop, h]
    · show qBCons (algCostCons AtLoop loopPair) = false
      rw [algCostCons_atLoop]
      simp [qBCons]
  boundedViolators := by
    refine ⟨21, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (4, 16)
      · subst h4; simp [bits, actions] at hc
      · exact qBCons_true_of_ne h1 h4


/-! ## 39. TM2-grade impossibility (both non-halting conventions)

The structures `TM2Slot2`/`TM2BarrierSlot2` and
`TM2Slot2H`/`TM2BarrierSlot2H` below are INVENTED (shadow
`lean/TM2SlotShadow.lean`, tm2slot_01, R2 repair), mirroring
`TMBarrierSlot` (section 12) field for field over
`Alg2 = (machine, input stack)`, with the TM2 oracle
`List Bool -> Bool` and the instrumented evaluator `runQ`
counting steps and queries over section 13-14 `stepAuxQ`.
`algCost` is kept as a stipulated algebraic-access behaviour
function, as in `TMCodeSlot`; there is no literal TM2
`costA_bool` field, because the TM2 Boolean oracle does not
range over `Alg2` (named omission from the shadow, unchanged).

Scoped claim, exactly: the TM2-grade simultaneous form is
empty under BOTH non-halting conventions. Cap-sentinel:
`tm2Cost O cap p` runs `runQ` for at most `cap` steps and
charges `(steps taken, queries-so-far)`, defined for all
machines; `no_tm2BarrierSlot2` shows `TM2BarrierSlot2` empty
at every fuel (fuel 0 collapses to `(0, 0)`; at fuel `k + 1`
the replayed pump machines `tm2_attainable_pos` halt in
exactly the breaking step count `t >= 1` with the breaking
query count at the empty oracle). Halt-only sentinel:
`tm2CostH O p` is the halting pair `(t, q)` if the machine
halts, else `(0, 0)`; `no_tm2BarrierSlot2H` shows
`TM2BarrierSlot2H` empty too, because a halting break is
pump-attained as above and a non-halting break costs
`(0, 0)`, attained at the empty oracle by the never-halting
`loopTM`. The pump machines halt, so their cost is the true
steps-to-halt under either convention; no spectrum gap opens
at either convention.

This complements section 35 (code-grade single-fuel
emptiness at `OCode`/`tmCost`) at TM2 grade; it is not a
restatement of it. The candidates of sections 36-38
(`candidateN2Beta`, `candidateN3Beta`, `candidateN4Consumed`)
are TM-BETA/variant forms (builder-chosen or computed clock,
consumed clause), not instances of the simultaneous
single-fuel TM2 structures here; no contradiction is stated
between this section and sections 36-38, and their EXT-G
labellings stand unchanged. Scoped to these invented
structures, not to slot (ii) in general; no filler existence
is claimed, no claim about P vs NP, and no circuit lower
bound.

Replayed mechanically from `lean/TM2SlotShadow.lean` Task B
only: `runQ` and the pop/chain pump machinery with
`tm2_attainable_pos`, `Alg2`/`tm2Cost` with
`runQ_halt_stable` and `tm2Cost_of_halting`, the halt-only
cost `tm2CostH` with its uniqueness lemmas, `loopTM`, and the
two structures with `tm2BarrierSlot2_all`,
`no_tm2BarrierSlot2`, `no_tm2BarrierSlot2H`. The shadow's
Task A `evalB2`-projection segment and
`tm2_attainable_breaking` are not replayed (not in this
dependency closure); section 36/38 machinery already in this
file (`codeSize`, `evalB`/`evalB2`, `fin2EquivBool`,
`stepAuxQ`) is reused, not duplicated. -/

def runQ (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    Nat → tm.Cfg → tm.Cfg × Nat × Nat
  | 0, cfg => (cfg, 0, 0)
  | fuel + 1, cfg =>
    match cfg with
    | ⟨none, _, _⟩ => (cfg, 0, 0)
    | ⟨some l, v, S⟩ =>
      let r := stepAuxQ O tm.queryAlpha (tm.m l) v S
      let rest := runQ tm O fuel r.1
      (rest.1, r.2 + rest.2.1, rest.2.2 + 1)

/-- Query chain: `q'` query nodes then halt, all in one TM2 step. -/
def chainStmt : Nat → Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2)
    (Fin 2) (Fin 2) 0
  | 0 => .halt
  | n + 1 => .query (fun v _ => v) (chainStmt n)

theorem stepAuxQ_chain (O : List Bool → Bool) :
    ∀ (q' : Nat) (v : Fin 2) (S : ∀ k : Fin 2, List (Fin 2)),
      stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
          (σ := Fin 2) (kq := 0) O fin2EquivBool (chainStmt q') v S
        = (⟨none, v, S⟩, q') := by
  intro q'
  induction q' with
  | zero =>
    intro v S
    simp [chainStmt, stepAuxQ]
  | succ q' ih =>
    intro v S
    simp [chainStmt, stepAuxQ, ih]

/-- Pop-loop statement at label 0: pop one symbol per step, else
goto the chain label 1. -/
def popStmt : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2)
    (Fin 2) (Fin 2) 0 :=
  .peek 0 (fun _ o => if o.isSome then 1 else 0)
    (.branch (fun s => s = 1)
      (.pop 0 (fun _ _ => 0) (.goto (fun _ => 0)))
      (.goto (fun _ => 1)))

/-- Padding machine family: label 0 pops input symbols one per
step (0 queries), label 1 is the query chain. `main` selects the
entry label (0 for >=2 steps via input pops, 1 for 1 step). -/
def popChainTM (main : Fin 2) (q' : Nat) : Turing.BoolOracleFinTM2 where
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
  main := main
  σ := Fin 2
  σFin := inferInstance
  initialState := 0
  m := fun l => if l = 0 then popStmt else chainStmt q'

def popCfg (q' n : Nat) : (popChainTM 0 q').Cfg :=
  ⟨some (0 : Fin 2), (0 : Fin 2),
    fun k : Fin 2 => if k = 0 then List.replicate n (1 : Fin 2) else []⟩

theorem popChain_init (q' a : Nat) :
    (popChainTM 0 q').initList (List.replicate a (1 : Fin 2))
      = popCfg q' a := by
  simp [popChainTM, Turing.BoolOracleFinTM2.initList_def, popCfg]

theorem runQ_none_fuel (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (fuel : Nat) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    runQ tm O fuel ⟨none, v, S⟩ = (⟨none, v, S⟩, 0, 0) := by
  cases fuel <;> rfl

theorem stepAuxQ_pop_empty (O : List Bool → Bool)
    (S : ∀ k : Fin 2, List (Fin 2)) (hS : S 0 = []) :
    stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
        (σ := Fin 2) (kq := 0) O fin2EquivBool popStmt 0 S
      = (⟨some (1 : Fin 2), (0 : Fin 2), S⟩, 0) := by
  simp [popStmt, stepAuxQ, hS]

theorem stepAuxQ_pop_cons (O : List Bool → Bool) (x : Fin 2)
    (rest : List (Fin 2)) (S : ∀ k : Fin 2, List (Fin 2))
    (hS : S 0 = x :: rest) :
    stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
        (σ := Fin 2) (kq := 0) O fin2EquivBool popStmt 0 S
      = (⟨some (0 : Fin 2), (0 : Fin 2), Function.update S 0 rest⟩, 0) := by
  simp [popStmt, stepAuxQ, hS]

theorem update_popCfg_stacks (a : Nat) :
    Function.update
        (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
          else [])
        (0 : Fin 2) (List.replicate a (1 : Fin 2))
      = fun k : Fin 2 => if k = 0 then List.replicate a (1 : Fin 2)
          else [] := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [Function.update]
  · simp [Function.update, hk]

theorem runQ_pop_empty_step (q' : Nat) (O : List Bool → Bool) (fuel : Nat) :
    runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' 0)
      = ((runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).1,
         (runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).2.1,
         (runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).2.2 + 1) := by
  have hm0 : (popChainTM 0 q').m (0 : Fin 2) = popStmt := by
    simp [popChainTM]
  have hqA : (popChainTM 0 q').queryAlpha = fin2EquivBool := rfl
  have hstep : stepAuxQ O (popChainTM 0 q').queryAlpha
        ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
        (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])
      = (⟨some (1 : Fin 2), (0 : Fin 2),
          fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
          else []⟩, 0) := by
    rw [hm0, hqA]
    exact stepAuxQ_pop_empty O
      (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])
      (by decide)
  calc runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' 0)
      = ((runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                else [])).1).1,
         (stepAuxQ O (popChainTM 0 q').queryAlpha
            ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else [])).2
          + (runQ (popChainTM 0 q') O fuel
              (stepAuxQ O (popChainTM 0 q').queryAlpha
                ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
                (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                  else [])).1).2.1,
         (runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                else [])).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep]; simp

theorem runQ_pop_cons_step (q' : Nat) (O : List Bool → Bool)
    (fuel a : Nat) :
    runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' (a + 1))
      = ((runQ (popChainTM 0 q') O fuel (popCfg q' a)).1,
         (runQ (popChainTM 0 q') O fuel (popCfg q' a)).2.1,
         (runQ (popChainTM 0 q') O fuel (popCfg q' a)).2.2 + 1) := by
  have hm0 : (popChainTM 0 q').m (0 : Fin 2) = popStmt := by
    simp [popChainTM]
  have hqA : (popChainTM 0 q').queryAlpha = fin2EquivBool := rfl
  have hcfg : (⟨some (0 : Fin 2), (0 : Fin 2),
        Function.update
          (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
            else [])
          (0 : Fin 2) (List.replicate a (1 : Fin 2))⟩ :
      (popChainTM 0 q').Cfg) = popCfg q' a :=
    congrArg (fun S => (⟨some (0 : Fin 2), (0 : Fin 2), S⟩ :
      (popChainTM 0 q').Cfg)) (update_popCfg_stacks a)
  have hstep : stepAuxQ O (popChainTM 0 q').queryAlpha
        ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
        (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
          else [])
      = (⟨some (0 : Fin 2), (0 : Fin 2),
          Function.update
            (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
              else [])
            (0 : Fin 2) (List.replicate a (1 : Fin 2))⟩, 0) := by
    rw [hm0, hqA]
    exact stepAuxQ_pop_cons O 1 _ _ (by exact List.replicate_succ)
  calc runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' (a + 1))
      = ((runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                else [])).1).1,
         (stepAuxQ O (popChainTM 0 q').queryAlpha
            ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
              else [])).2
          + (runQ (popChainTM 0 q') O fuel
              (stepAuxQ O (popChainTM 0 q').queryAlpha
                ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
                (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                  else [])).1).2.1,
         (runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                else [])).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep, hcfg]; simp

theorem runQ_chain_step (main : Fin 2) (q' : Nat) (O : List Bool → Bool)
    (fuel : Nat) (S : ∀ k : Fin 2, List (Fin 2)) :
    runQ (popChainTM main q') O (fuel + 1)
        ⟨some (1 : Fin 2), (0 : Fin 2), S⟩
      = ((runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).1,
         q' + (runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).2.1,
         (runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).2.2 + 1) := by
  have hm1 : (popChainTM main q').m (1 : Fin 2) = chainStmt q' := by
    simp [popChainTM]
  have hqA : (popChainTM main q').queryAlpha = fin2EquivBool := rfl
  have hstep : stepAuxQ O (popChainTM main q').queryAlpha
        ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S
      = (⟨none, (0 : Fin 2), S⟩, q') := by
    rw [hm1, hqA]
    exact stepAuxQ_chain O q' (0 : Fin 2) S
  calc runQ (popChainTM main q') O (fuel + 1)
        ⟨some (1 : Fin 2), (0 : Fin 2), S⟩
      = ((runQ (popChainTM main q') O fuel
            (stepAuxQ O (popChainTM main q').queryAlpha
              ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).1,
         (stepAuxQ O (popChainTM main q').queryAlpha
            ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).2
          + (runQ (popChainTM main q') O fuel
              (stepAuxQ O (popChainTM main q').queryAlpha
                ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).2.1,
         (runQ (popChainTM main q') O fuel
            (stepAuxQ O (popChainTM main q').queryAlpha
              ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep]

/-- One-step-at-a-time pop phase, by induction on input length:
`a` pops + 1 goto step + 1 chain step = a+2 steps, q' queries. -/
theorem popChain_run (O : List Bool → Bool) :
    ∀ (q' a : Nat),
      runQ (popChainTM 0 q') O (a + 2) (popCfg q' a)
        = (⟨none, (0 : Fin 2),
            fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
            else []⟩, q', a + 2) := by
  intro q' a
  induction a with
  | zero =>
    show runQ (popChainTM 0 q') O (1 + 1) (popCfg q' 0) = _
    have h1 := runQ_pop_empty_step q' O 1
    have h2 : runQ (popChainTM 0 q') O 1
          ⟨some (1 : Fin 2), (0 : Fin 2),
            fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
            else []⟩
        = (⟨none, (0 : Fin 2),
            fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
            else []⟩, q', 1) :=
      (runQ_chain_step 0 q' O 0
        (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])).trans
        (congrArg (fun r => (r.1, q' + r.2.1, r.2.2 + 1))
          (runQ_none_fuel (popChainTM 0 q') O 0 (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else [])))
    exact h1.trans (congrArg (fun r => (r.1, r.2.1, r.2.2 + 1)) h2)
  | succ a ih =>
    show runQ (popChainTM 0 q') O ((a + 2) + 1) (popCfg q' (a + 1)) = _
    rw [runQ_pop_cons_step, ih]

/-- Chain-entry machine (main = chain label): q' queries in
exactly 1 step at any oracle. -/
theorem chain_run (O : List Bool → Bool) (q' : Nat) :
    ∃ cfg', runQ (popChainTM 1 q') O 1
        ((popChainTM 1 q').initList []) = (cfg', q', 1) ∧ cfg'.1 = none := by
  refine ⟨⟨none, (0 : Fin 2), fun k : Fin 2 => []⟩, ?_, rfl⟩
  have hinit : (popChainTM 1 q').initList []
      = ⟨some (1 : Fin 2), (0 : Fin 2), fun k : Fin 2 => []⟩ := by
    simp [popChainTM, Turing.BoolOracleFinTM2.initList_def]
  rw [hinit]
  exact (runQ_chain_step 1 q' O 0 (fun k : Fin 2 => [])).trans
    (congrArg (fun r => (r.1, q' + r.2.1, r.2.2 + 1))
      (runQ_none_fuel (popChainTM 1 q') O 0 (0 : Fin 2)
        (fun k : Fin 2 => [])))

/-- Full TM2 attainability for t >= 1 (every query count). -/
theorem tm2_attainable_pos :
    ∀ (t q' : Nat), 1 ≤ t →
      ∃ (tm' : Turing.BoolOracleFinTM2) (L' : List (tm'.Γ tm'.k₀))
        (cfg' : tm'.Cfg),
        runQ tm' (fun _ => false) t (tm'.initList L') = (cfg', q', t)
        ∧ cfg'.1 = none := by
  intro t q' ht
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨cfg', h1, h2⟩ := chain_run (fun _ => false) q'
      exact ⟨popChainTM 1 q', [], cfg', h1, h2⟩
    | succ a =>
      refine ⟨popChainTM 0 q', List.replicate a (1 : Fin 2),
        ⟨none, (0 : Fin 2),
          fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
          else []⟩, ?_, rfl⟩
      rw [popChain_init]
      exact popChain_run (fun _ => false) q' a

structure Alg2 where
  tm : Turing.BoolOracleFinTM2
  L : List (tm.Γ tm.k₀)

def tm2Cost (O : List Bool → Bool) (cap : Nat) (p : Alg2) : Cost :=
  let r := runQ p.1 O cap (p.1.initList p.2)
  (r.2.2, r.2.1)

theorem tm2Cost_zero_cap (O : List Bool → Bool) (p : Alg2) :
    tm2Cost O 0 p = (0, 0) := rfl

theorem runQ_steps_le (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    ∀ (fuel : Nat) (cfg : tm.Cfg), (runQ tm O fuel cfg).2.2 ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro cfg
    simp [runQ]
  | succ fuel ih =>
    intro cfg
    cases cfg with
    | mk l v S =>
      cases l with
      | none => simp [runQ]
      | some l =>
        have h := ih (stepAuxQ O tm.queryAlpha (tm.m l) v S).1
        simp only [runQ]
        omega

theorem tm2Cost_steps_le (O : List Bool → Bool) (cap : Nat) (p : Alg2) :
    (tm2Cost O cap p).1 ≤ cap :=
  runQ_steps_le p.1 O cap (p.1.initList p.2)

theorem initList_label_some (tm : Turing.BoolOracleFinTM2)
    (L : List (tm.Γ tm.k₀)) :
    (tm.initList L).1 = some tm.main := by
  simp [Turing.BoolOracleFinTM2.initList_def]

theorem tm2Cost_steps_pos (O : List Bool → Bool) {cap : Nat} (hcap : 1 ≤ cap)
    (p : Alg2) :
    1 ≤ (tm2Cost O cap p).1 := by
  cases cap with
  | zero => omega
  | succ k =>
    unfold tm2Cost
    cases hcfg : p.1.initList p.2 with
    | mk l v S =>
      have hl : l = some p.1.main := by
        have h := initList_label_some p.1 p.2
        rw [hcfg] at h
        exact h
      cases hl
      simp only [runQ]
      omega

/-- Halting runs are stable under extra fuel: once halted (label
`none`), more steps change neither configuration, queries, nor the
step count. -/
theorem runQ_halt_stable (tm : Turing.BoolOracleFinTM2)
    (O : List Bool → Bool) :
    ∀ (t d : Nat) (cfg0 cfg' : tm.Cfg) (q : Nat),
      runQ tm O t cfg0 = (cfg', q, t) → cfg'.1 = none →
      runQ tm O (t + d) cfg0 = (cfg', q, t) := by
  intro t
  induction t with
  | zero =>
    intro d cfg0 cfg' q hrun hhalt
    simp only [runQ, Prod.mk.injEq] at hrun
    obtain ⟨h1, h2, -⟩ := hrun
    subst h1
    subst h2
    cases cfg0 with
    | mk l v S =>
      cases l with
      | none => simpa using runQ_none_fuel tm O d v S
      | some l => simp at hhalt
  | succ t ih =>
    intro d cfg0 cfg' q hrun hhalt
    cases cfg0 with
    | mk l v S =>
      cases l with
      | none =>
        have h := congrArg (fun r : tm.Cfg × Nat × Nat => r.2.2) hrun
        simp [runQ] at h
      | some l =>
        cases hr : stepAuxQ O tm.queryAlpha (tm.m l) v S with
        | mk cfg1 q1 =>
          obtain ⟨hc, hqq, hte⟩ :
              (runQ tm O t cfg1).1 = cfg'
                ∧ q1 + (runQ tm O t cfg1).2.1 = q
                ∧ (runQ tm O t cfg1).2.2 + 1 = t + 1 := by
            have h := hrun
            simp only [runQ, hr, Prod.mk.injEq] at h
            exact ⟨h.1, h.2.1, h.2.2⟩
          have hrest : runQ tm O t cfg1 = (cfg', q - q1, t) :=
            Prod.ext hc (Prod.ext
              (by show (runQ tm O t cfg1).2.1 = q - q1; omega)
              (by show (runQ tm O t cfg1).2.2 = t; omega))
          have hstab := ih d cfg1 cfg' (q - q1) hrest hhalt
          have htd : t + 1 + d = (t + d) + 1 := by omega
          rw [htd]
          simp only [runQ, hr]
          rw [hstab]
          show (cfg', q1 + (q - q1), t + 1) = (cfg', q, t + 1)
          have hqle : q1 ≤ q := by omega
          rw [Nat.add_sub_cancel' hqle]

theorem tm2Cost_of_halting {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t q cap : Nat}
    {cfg : tm.Cfg}
    (hrun : runQ tm O t (tm.initList L) = (cfg, q, t))
    (hhalt : cfg.1 = none) (hle : t ≤ cap) :
    tm2Cost O cap ⟨tm, L⟩ = (t, q) := by
  unfold tm2Cost
  have hstab := runQ_halt_stable tm O t (cap - t) (tm.initList L) cfg q
    hrun hhalt
  rw [show t + (cap - t) = cap by omega] at hstab
  rw [hstab]

theorem runQ_halts_unique_data {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)}
    {t1 t2 q1 q2 : Nat} {cfg1 cfg2 : tm.Cfg}
    (h1 : runQ tm O t1 (tm.initList L) = (cfg1, q1, t1))
    (hh1 : cfg1.1 = none)
    (h2 : runQ tm O t2 (tm.initList L) = (cfg2, q2, t2))
    (hh2 : cfg2.1 = none) :
    t1 = t2 ∧ q1 = q2 ∧ cfg1 = cfg2 := by
  cases le_total t1 t2 with
  | inl hle =>
    have hs := runQ_halt_stable tm O t1 (t2 - t1) (tm.initList L) cfg1 q1
      h1 hh1
    rw [show t1 + (t2 - t1) = t2 by omega] at hs
    rw [h2] at hs
    simp only [Prod.mk.injEq] at hs
    exact ⟨hs.2.2.symm, hs.2.1.symm, hs.1.symm⟩
  | inr hle =>
    have hs := runQ_halt_stable tm O t2 (t1 - t2) (tm.initList L) cfg2 q2
      h2 hh2
    rw [show t2 + (t1 - t2) = t1 by omega] at hs
    rw [h1] at hs
    simp only [Prod.mk.injEq] at hs
    exact ⟨hs.2.2, hs.2.1, hs.1⟩

/-- Halting at time `t` under `runQ` (scoped replay model). -/
def TM2HaltsAt (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (L : List (tm.Γ tm.k₀)) (t : Nat) : Prop :=
  ∃ q cfg, runQ tm O t (tm.initList L) = (cfg, q, t) ∧ cfg.1 = none

theorem TM2HaltsAt_pos {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t : Nat}
    (h : TM2HaltsAt tm O L t) :
    1 ≤ t := by
  cases t with
  | zero =>
    obtain ⟨q, cfg, hrun, hhalt⟩ := h
    simp only [runQ, Prod.mk.injEq] at hrun
    rw [← hrun.1] at hhalt
    rw [initList_label_some] at hhalt
    simp at hhalt
  | succ t => omega

/-- Convention 2 cost existence spec: every machine/input has a
cost, either its halting pair or the `(0, 0)` non-halting sentinel.
Uniqueness of the halting pair is `runQ_halts_unique_data`. -/
theorem tm2CostH_exists (O : List Bool → Bool) (p : Alg2) :
    ∃ c : Cost,
      (∃ t q cfg, runQ p.1 O t (p.1.initList p.2) = (cfg, q, t)
        ∧ cfg.1 = none ∧ c = (t, q))
      ∨ (c = (0, 0) ∧ ¬ ∃ t, TM2HaltsAt p.1 O p.2 t) := by
  by_cases hex : ∃ t, TM2HaltsAt p.1 O p.2 t
  · obtain ⟨t, q, cfg, hrun, hhalt⟩ := hex
    exact ⟨(t, q), Or.inl ⟨t, q, cfg, hrun, hhalt, rfl⟩⟩
  · exact ⟨(0, 0), Or.inr ⟨rfl, hex⟩⟩

/-- Convention 2 cost: halting time/queries if the machine halts,
`(0, 0)` sentinel if it never halts. Total on all machines
(noncomputable choice, pinned by `tm2CostH_exists` +
`runQ_halts_unique_data`). -/
noncomputable def tm2CostH (O : List Bool → Bool) (p : Alg2) : Cost :=
  Classical.choose (tm2CostH_exists O p)

theorem tm2CostH_spec (O : List Bool → Bool) (p : Alg2) :
    (∃ t q cfg, runQ p.1 O t (p.1.initList p.2) = (cfg, q, t)
      ∧ cfg.1 = none ∧ tm2CostH O p = (t, q))
    ∨ (tm2CostH O p = (0, 0) ∧ ¬ ∃ t, TM2HaltsAt p.1 O p.2 t) :=
  Classical.choose_spec (tm2CostH_exists O p)

theorem tm2CostH_of_halting {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)} {t q : Nat}
    {cfg : tm.Cfg}
    (hrun : runQ tm O t (tm.initList L) = (cfg, q, t))
    (hhalt : cfg.1 = none) :
    tm2CostH O ⟨tm, L⟩ = (t, q) := by
  cases tm2CostH_spec O ⟨tm, L⟩ with
  | inl h =>
    obtain ⟨t', q', cfg', hrun', hhalt', hc⟩ := h
    obtain ⟨ht, hq, -⟩ := runQ_halts_unique_data hrun hhalt hrun' hhalt'
    rw [hc, ← ht, ← hq]
  | inr h =>
    exact absurd ⟨t, q, cfg, hrun, hhalt⟩ h.2

theorem tm2CostH_of_nonhalting {tm : Turing.BoolOracleFinTM2}
    {O : List Bool → Bool} {L : List (tm.Γ tm.k₀)}
    (h : ¬ ∃ t, TM2HaltsAt tm O L t) :
    tm2CostH O ⟨tm, L⟩ = (0, 0) := by
  cases tm2CostH_spec O ⟨tm, L⟩ with
  | inl h' =>
    obtain ⟨t', q', cfg', hrun', hhalt', -⟩ := h'
    exact absurd ⟨t', q', cfg', hrun', hhalt'⟩ h
  | inr h' => exact h'.1

/-- The never-halting loop machine (goto self at label 0): the
`(0, 0)` sentinel under convention 2 is attained at the empty
oracle, so the halt-only convention does not open a spectrum gap. -/
def loopTM : Turing.BoolOracleFinTM2 where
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
  m := fun _ => .goto (fun _ => 0)

theorem runQ_loopTM_some_cfg (O : List Bool → Bool) :
    ∀ (fuel : Nat) (cfg : loopTM.Cfg), cfg.1 = some loopTM.main →
      (runQ loopTM O fuel cfg).1.1 = some loopTM.main := by
  intro fuel
  induction fuel with
  | zero =>
    intro cfg hcfg
    exact hcfg
  | succ fuel ih =>
    intro cfg hcfg
    cases cfg with
    | mk l v S =>
      have hl : l = some loopTM.main := hcfg
      cases hl
      have hstep : stepAuxQ O loopTM.queryAlpha (loopTM.m loopTM.main) v S
          = (⟨some loopTM.main, v, S⟩, 0) := by
        simp [loopTM, stepAuxQ]
      have hrun : runQ loopTM O (fuel + 1) ⟨some loopTM.main, v, S⟩
          = ((runQ loopTM O fuel ⟨some loopTM.main, v, S⟩).1,
             (runQ loopTM O fuel ⟨some loopTM.main, v, S⟩).2.1,
             (runQ loopTM O fuel ⟨some loopTM.main, v, S⟩).2.2 + 1) := by
        simp [runQ, hstep]
      have hcong := congrArg (fun r : loopTM.Cfg × Nat × Nat => r.1.1) hrun
      exact hcong.trans (ih _ rfl)

theorem loopTM_not_halting (O : List Bool → Bool)
    (L : List (loopTM.Γ loopTM.k₀)) (t : Nat) :
    ¬ TM2HaltsAt loopTM O L t := by
  rintro ⟨q, cfg, hrun, hhalt⟩
  have h3 := congrArg (fun r : loopTM.Cfg × Nat × Nat => r.1.1) hrun
  have h4 := runQ_loopTM_some_cfg O t (loopTM.initList L)
    (initList_label_some loopTM L)
  rw [h4] at h3
  rw [hhalt] at h3
  simp at h3

structure TM2Slot2 where
  fuel : Nat
  oracleCost : (List Bool → Bool) → Alg2 → Cost
  algCost : (Alg2 → Int) → Alg2 → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : List Bool → Bool) (p : Alg2),
    oracleCost O p = tm2Cost O fuel p
  universalProofTM2 : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg2, A ≠ B
  cost_nonconstant : ∃ A B : Alg2,
    oracleCost (fun _ => false) A ≠ oracleCost (fun _ => false) B

structure TM2BarrierSlot2 extends TM2Slot2 where
  breakRel : ∃ (O : List Bool → Bool) (p : Alg2),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : Alg2 → Int) (p : Alg2),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- The §12-style package, conditional on a slot (which the next
theorem shows cannot exist): universal verdict over all
machine/input pairs at the empty oracle, cheap violator, both
breaks, bounded violators. -/
theorem tm2BarrierSlot2_all (C : TM2BarrierSlot2) :
    (∀ p, C.Qb (C.oracleCost (fun _ => false) p) = true)
      ∧ C.Qb C.f = false ∧ bits C.f ≤ 1 ∧ actions C.f ≤ 1
      ∧ (∃ (O : List Bool → Bool) (p : Alg2),
          C.Qb (C.oracleCost O p) = false)
      ∧ (∃ (Atild : Alg2 → Int) (p : Alg2),
          C.Qb (C.algCost Atild p) = false)
      ∧ (∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → C.Qb c = true) :=
  ⟨C.universalProofTM2, C.hf_notQ, C.hf_cheap.1, C.hf_cheap.2,
   C.breakRel, by obtain ⟨Atild, p, -, h⟩ := C.breakAlg; exact ⟨Atild, p, h⟩,
   C.boundedViolators⟩

/-- TM2-grade impossibility, cap-sentinel convention: the replayed
`tm2_attainable_pos` pump machines (halt in exactly `t` steps with
any query count `q'`, at the empty oracle) collide `universalProofTM2`
with `breakRel` at the breaking pair `(t, q')`. At fuel 0 every cost
is `(0, 0)`, contradicting `cost_nonconstant` (the `no_tmBarrierSlot`
shape). Scoped to this invented structure, not to slot (ii) in
general; no filler existence is claimed. -/
theorem no_tm2BarrierSlot2 : ¬ Nonempty TM2BarrierSlot2 := by
  rintro ⟨C⟩
  cases hfuel : C.fuel with
  | zero =>
    obtain ⟨A, B, hne⟩ := C.cost_nonconstant
    apply hne
    have hA : C.oracleCost (fun _ => false) A = (0, 0) := by
      rw [C.tm_consistent, hfuel]
      exact tm2Cost_zero_cap _ _
    have hB : C.oracleCost (fun _ => false) B = (0, 0) := by
      rw [C.tm_consistent, hfuel]
      exact tm2Cost_zero_cap _ _
    rw [hA, hB]
  | succ k =>
    obtain ⟨O, p, hbreak⟩ := C.breakRel
    rw [C.tm_consistent, hfuel] at hbreak
    set t := (tm2Cost O (k + 1) p).1 with ht_def
    set q' := (tm2Cost O (k + 1) p).2 with hq_def
    have htpos : 1 ≤ t := tm2Cost_steps_pos O (by omega) p
    have htle : t ≤ k + 1 := tm2Cost_steps_le O (k + 1) p
    obtain ⟨tm', L', cfg', hrun', hhalt'⟩ := tm2_attainable_pos t q' htpos
    have huniv := C.universalProofTM2 ⟨tm', L'⟩
    rw [C.tm_consistent, hfuel] at huniv
    rw [tm2Cost_of_halting hrun' hhalt' htle] at huniv
    have hpair : tm2Cost O (k + 1) p = (t, q') := rfl
    rw [hpair] at hbreak
    rw [huniv] at hbreak
    exact Bool.noConfusion hbreak

/-! ### Convention 2 slot: halt-only `(0, 0)` sentinel -/

structure TM2Slot2H where
  oracleCost : (List Bool → Bool) → Alg2 → Cost
  algCost : (Alg2 → Int) → Alg2 → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistentH : ∀ (O : List Bool → Bool) (p : Alg2),
    oracleCost O p = tm2CostH O p
  universalProofTM2 : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg2, A ≠ B
  cost_nonconstant : ∃ A B : Alg2,
    oracleCost (fun _ => false) A ≠ oracleCost (fun _ => false) B

structure TM2BarrierSlot2H extends TM2Slot2H where
  breakRel : ∃ (O : List Bool → Bool) (p : Alg2),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : Alg2 → Int) (p : Alg2),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- TM2-grade impossibility, halt-only convention: a halting break
`(t, q)` with `t ≥ 1` is attained at the empty oracle by the pump
machines; a non-halting break costs `(0, 0)`, attained at the empty
oracle by `loopTM`. No fuel-0 degenerate case arises, and no
spectrum gap opens at either convention. -/
theorem no_tm2BarrierSlot2H : ¬ Nonempty TM2BarrierSlot2H := by
  rintro ⟨C⟩
  obtain ⟨O, p, hbreak⟩ := C.breakRel
  rw [C.tm_consistentH] at hbreak
  cases p with
  | mk tm L =>
    by_cases hex : ∃ t, TM2HaltsAt tm O L t
    · obtain ⟨t, ht⟩ := hex
      obtain ⟨q, cfg, hrun, hhalt⟩ := ht
      have htpos : 1 ≤ t := TM2HaltsAt_pos ⟨q, cfg, hrun, hhalt⟩
      obtain ⟨tm', L', cfg', hrun', hhalt'⟩ := tm2_attainable_pos t q htpos
      have huniv := C.universalProofTM2 ⟨tm', L'⟩
      rw [C.tm_consistentH] at huniv
      rw [tm2CostH_of_halting hrun' hhalt'] at huniv
      rw [tm2CostH_of_halting hrun hhalt] at hbreak
      rw [huniv] at hbreak
      exact Bool.noConfusion hbreak
    · have hcostp : tm2CostH O ⟨tm, L⟩ = (0, 0) :=
        tm2CostH_of_nonhalting hex
      have hloop : ¬ ∃ t, TM2HaltsAt loopTM (fun _ => false)
          ([] : List (loopTM.Γ loopTM.k₀)) t := by
        rintro ⟨t, ht⟩
        exact loopTM_not_halting _ _ t ht
      have hcostl : tm2CostH (fun _ => false)
          (⟨loopTM, ([] : List (loopTM.Γ loopTM.k₀))⟩ : Alg2) = (0, 0) :=
        tm2CostH_of_nonhalting hloop
      have huniv := C.universalProofTM2
        (⟨loopTM, ([] : List (loopTM.Γ loopTM.k₀))⟩ : Alg2)
      rw [C.tm_consistentH] at huniv
      rw [hcostl] at huniv
      rw [hcostp] at hbreak
      rw [huniv] at hbreak
      exact Bool.noConfusion hbreak

/-! ## 40. Product-clock candidate (TM-BETA)

`productCandidate` below is the product-clock candidate as a
`TMBetaBarrierSlot` instance (section 36): `beta := prodClock`
with `prodClock p = codeSize p.1 * (p.2 + 1)` (replayed from
`lean/CombinedClockShadow.lean` `clockProd`, loop
combinedclock_01, via `lean/ProductCandidateShadow.lean`),
`Qb := prodQb` with false-set `{(0, 1), (4, 4)}`, `f := (0, 1)`,
`oracleCost` computed by `tmCost` at `beta p`
(`tm_consistent_beta` by `rfl`), `algCost := algCostProd` via
the section 36 `AEvalnQ` evaluator, bounded violators at
`N = 9`, `breakAlg` witnessed by section 36 `AtStar`.

The gap point `(4, 4)` is empty-unattainable at the product
clock by representation case split on `s * (x + 1) = 4`:
`(s, x)` in `{(1, 3), (2, 1), (4, 0)}`; size 4 at input 0
reuses section 37 `size4_empty_ne`, sizes 1 and 2 are kernel
`decide +kernel` checks over `exactList` (`prodSize1_ok`,
`prodSize2_ok`). The oracle witness is
`rfind' (pair query query)` at input 0 attaining `(4, 4)`
under the delta-at-0 oracle (`prodK4_oracle`), and
`algCostProd_atStar` attains it algebraically. This reproves
kernel-side the gap whose CombinedClockShadow table chunk was
compiled-only there (shadow header disclosure); no compiled
evaluation is used here.

Replayed mechanically from
`lean/ProductCandidateShadow.lean` (loop prodcandidate_01),
reusing section 36-37 machinery already in this file
(`codeSize`/`codeSize_pos`, `costB` with `costB_eq_tmCost`,
`exactList` with `mem_exactList`, `AEvalnQ` with
`AEvalnQ_bool_embed`, `AtStar` with
`AEvalnQ_atStar_size4`, section 35 `tmCost_mem`, section 37
`size4_empty_ne`); statements and proofs unchanged. Labelled
FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-prod* premise admitting
`kappa = s * (x + 1)`) only, per the shadow header following
the labelling_03 convention; its RUN 1607-original label
remains UNDECIDABLE-FROM-TEXT, unchanged. No filler claim
beyond that labelling, no claim about P vs NP, and no circuit
lower bound. Sections 35/39 emptiness statements are about
the simultaneous single-fuel forms and are untouched. -/

/-- Product clock: `size * (input + 1)` (replayed from
`CombinedClockShadow.clockProd`). -/
def prodClock : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

/-- Finite false-set predicate: false exactly at `(0, 1)` and `(4, 4)`. -/
def prodQb : Cost → Bool :=
  fun c => !(c = (0, 1) || c = (4, 4))

theorem prodQb_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 4)) :
    prodQb c = true := by
  simp [prodQb, h1, h4]

/-- Algebraic cost at the product clock, via `AEvalnQ` (tmCost shape). -/
def algCostProd (At : (OCode × Nat) → Int) (p : OCode × Nat) : Cost :=
  match AEvalnQ (fun n => At (OCode.query, n)) (prodClock p) p.1 p.2 with
  | some (_y, q) => (prodClock p, q)
  | none => (prodClock p, 0)

theorem algCostProd_bool (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostProd (fun a => if O a then (1 : Int) else 0) p
      = tmCost (fun n => O (OCode.query, n)) (prodClock p) p.1 p.2 := by
  unfold algCostProd tmCost
  rw [AEvalnQ_bool_embed]

theorem prod_cases4 {s x : Nat} (h : s * (x + 1) = 4) :
    (s = 1 ∧ x = 3) ∨ (s = 2 ∧ x = 1) ∨ (s = 4 ∧ x = 0) := by
  have hsle : s ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨x + 1, h.symm⟩
  interval_cases s <;> omega

set_option maxRecDepth 100000 in
/-- Kernel empty spectrum at size 1, input 3, fuel 4: no leaf attains
`(4, 4)` at the empty oracle. -/
theorem prodSize1_ok :
    (exactList 1).all (fun c => costB (fun _ => false) 4 c 3 != (4, 4))
      = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Kernel empty spectrum at size 2, input 1, fuel 4: no size-2 code
attains `(4, 4)` at the empty oracle. -/
theorem prodSize2_ok :
    (exactList 2).all (fun c => costB (fun _ => false) 4 c 1 != (4, 4))
      = true := by
  decide +kernel

theorem prodSize1_empty_ne {c : OCode} (hc : codeSize c = 1) :
    costB (fun _ => false) 4 c 3 ≠ (4, 4) := by
  have hmem : c ∈ exactList 1 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hall := List.all_eq_true.mp prodSize1_ok c hmem
  simpa using hall

theorem prodSize2_empty_ne {c : OCode} (hc : codeSize c = 2) :
    costB (fun _ => false) 4 c 1 ≠ (4, 4) := by
  have hmem : c ∈ exactList 2 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hall := List.all_eq_true.mp prodSize2_ok c hmem
  simpa using hall

/-- `(4, 4)` is empty-unattainable at the product clock: no code/input
with `size * (x + 1) = 4` attains 4 empty queries at fuel 4. -/
theorem prodK4_empty_ne {c : OCode} {x : Nat} (h : prodClock (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 4) := by
  have hcases := prod_cases4 (s := codeSize c) (x := x) h
  intro hh
  have hcost : costB (fun _ => false) 4 c x = (4, 4) := by
    rw [costB_eq_tmCost]; exact hh
  rcases hcases with ⟨hs, hx⟩ | ⟨hs, hx⟩ | ⟨hs, hx⟩
  · subst hx
    exact prodSize1_empty_ne hs hcost
  · subst hx
    exact prodSize2_empty_ne hs hcost
  · subst hx
    exact size4_empty_ne hs (by norm_num) hcost

/-! ## Breaking witnesses at `(4, 4)` -/

/-- Delta-at-0 oracle witness (replayed from `CombinedClockShadow`
`prodK4_oracle`): `rfind' (pair query query)` (size 4) at input 0,
fuel 4, attains 4 queries. Kernel decide. -/
theorem prodK4_oracle :
    tmCost (fun n => Nat.testBit 1 n) 4
      (.rfind' (.pair .query .query)) 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

/-- Algebraic witness: `SlotIIAtom.AtStar` (value 2 at `(query, 0)`,
else 0) on the same code at the product clock `4 * (0 + 1) = 4`,
via `SlotIIAtom.AEvalnQ_atStar_size4`. -/
theorem algCostProd_atStar :
    algCostProd AtStar (.rfind' (.pair .query .query), 0) = (4, 4) := by
  unfold algCostProd
  have hclock : prodClock (.rfind' (.pair .query .query), 0) = 4 := rfl
  rw [hclock]
  simp [AEvalnQ_atStar_size4]

/-- CANDIDATE-COMPLETE (product-clock variant): every
`TMBetaBarrierSlot` field kernel-green in one instance at
`beta p = size(p) * (x + 1)`. Labelled FILLER-UNDER-EXTENDED-SPEC
(EXT-G + P-prod* premise `kappa = s * (x + 1)`) only; no RUN 1607
label is claimed. No P=NP / P!=NP claim, no circuit lower bound. -/
def productCandidate : TMBetaBarrierSlot where
  beta := prodClock
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (prodClock p) p.1 p.2
  algCost := algCostProd
  Qb := prodQb
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨c, x⟩ := p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (prodClock (c, x)) c x
    show prodQb (tmCost (fun _ => false) (prodClock (c, x)) c x) = true
    rw [hq]
    apply prodQb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have hpos : 0 < prodClock (c, x) :=
        Nat.mul_pos (codeSize_pos c) (Nat.succ_pos x)
      omega
    · intro hcon
      have hclock : prodClock (c, x) = 4 := congrArg Prod.fst hcon
      have hq4 : q = 4 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 4 c x = (4, 4) := by
        have htmp := hq
        rw [hclock, hq4] at htmp
        exact htmp
      exact prodK4_empty_ne hclock hcost
  hf_notQ := by simp [prodQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.rfind' (.pair .query .query), 0), (.zero, 0), by decide⟩
  cost_nonconstant := by
    refine ⟨(.zero, 1), (.query, 1), ?_⟩
    have h1 : prodClock (OCode.zero, 1) = 2 := rfl
    have h2 : prodClock (OCode.query, 1) = 2 := rfl
    show tmCost (fun _ => false) (prodClock (OCode.zero, 1)) OCode.zero 1
      ≠ tmCost (fun _ => false) (prodClock (OCode.query, 1)) OCode.query 1
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostProd (fun a => if O a then (1 : Int) else 0) p = _
    exact algCostProd_bool O p
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, (.rfind' (.pair .query .query), 0), ?_⟩
    show prodQb (tmCost (fun n => Nat.testBit 1 n)
      (prodClock (.rfind' (.pair .query .query), 0))
      (.rfind' (.pair .query .query)) 0) = false
    have h1 : prodClock (.rfind' (.pair .query .query), 0) = 4 := rfl
    rw [h1, prodK4_oracle]
    simp [prodQb]
  breakAlg := by
    refine ⟨AtStar, (.rfind' (.pair .query .query), 0), ?_, ?_⟩
    · intro a ha
      by_cases h : a = (OCode.query, 0)
      · subst h
        simp [AtStar] at ha
      · simp [AtStar, h]
    · show prodQb (algCostProd AtStar (.rfind' (.pair .query .query), 0)) = false
      rw [algCostProd_atStar]
      simp [prodQb]
  boundedViolators := by
    refine ⟨9, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (4, 4)
      · subst h4; simp [bits, actions] at hc
      · exact prodQb_true_of_ne h1 h4

/-! ## 41. Squared-clock candidates (TM-BETA)

`candidateSq1Beta` and `candidateSq0Beta` below are the two
squared-clock candidates as `TMBetaBarrierSlot` instances
(section 36), replayed from `lean/SquaredCandidateShadow.lean`,
reusing section 36 machinery already in this file (`codeSize` /
`codeSize_pos`, `AEvalnQ` with `AEvalnQ_bool_embed`, section 35
`tmCost_mem`); statements and proofs unchanged apart from the
de-duplication of the shadow's local `codeSizeSq` copy onto
section 36 `codeSize`.

* `candidateSq1Beta`: `beta p = (codeSize p.1 + p.2 + 1) ^ 2`,
  `Qb := qBSq1` with false-set `{(0, 1), (9, 2)}`, `f := (0, 1)`,
  bounded violators at `N = 12`, `breakAlg` witnessed by `AtSq`.
  The gap point `(9, 2)` is empty-unattainable at the squared
  clock by kernel case analysis over the representations
  `s + x + 1 = 3` (`sq1_gap_empty_ne`), and oracle-attained by
  the `rfind' .query` run under the delta-at-0 oracle
  (`sq1_oracle_witness`).
* `candidateSq0Beta`: `beta p = (codeSize p.1 + p.2) ^ 2`,
  `Qb := qBSq0` with false-set `{(0, 1), (4, 2)}`, `f := (0, 1)`,
  bounded violators at `N = 7`, `breakAlg` witnessed by `AtSq`.
  The gap point `(4, 2)` is empty-unattainable over
  `s + x = 2` (`sq0_gap_empty_ne`), oracle-attained by the same
  witness code (`sq0_oracle_witness`).

Labelled FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-sq1* premise
`kappa = (s + x + 1) ^ 2`, resp. EXT-G + P-sq0* premise
`kappa = (s + x) ^ 2`) only, per the shadow header following
the labelling_03 convention for the `candidateN2Beta`
precedent; the RUN 1607-original label remains
UNDECIDABLE-FROM-TEXT, unchanged. No compiled evaluation is
used: the shadow proofs are kernel case analyses (the gap
points were chosen kernel-clean, avoiding any compiled table);
no filler claim beyond that labelling, no claim about P vs NP,
and no circuit lower bound. -/

def betaSq1 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2 + 1) ^ 2

def betaSq0 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2) ^ 2

def oracleCostSq (beta : OCode × Nat → Nat) (O : (OCode × Nat) → Bool)
    (p : OCode × Nat) : Cost :=
  tmCost (fun n => O (OCode.query, n)) (beta p) p.1 p.2

def algCostSq (beta : OCode × Nat → Nat) (At : (OCode × Nat) → Int)
    (p : OCode × Nat) : Cost :=
  match AEvalnQ (fun n => At (OCode.query, n)) (beta p) p.1 p.2 with
  | some (_y, q) => (beta p, q)
  | none => (beta p, 0)

theorem algCostSq_bool (beta : OCode × Nat → Nat)
    (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostSq beta (fun a => if O a then (1 : Int) else 0) p
      = oracleCostSq beta O p := by
  unfold algCostSq oracleCostSq tmCost
  rw [AEvalnQ_bool_embed]

/-- Algebraic pattern for breakAlg: 2 at the first query point. -/
def AtSq : (OCode × Nat) → Int :=
  fun a => if a = (OCode.query, 0) then 2 else 0

theorem AtSq_ne_one (a : OCode × Nat) (h : AtSq a = 0 ∨ AtSq a = 1) :
    AtSq a = 0 := by
  by_cases hq : a = (OCode.query, 0)
  · subst hq
    simp [AtSq] at h
  · simp [AtSq, hq]

theorem betaSq1_ge : ∀ p, 4 ≤ betaSq1 p := by
  intro p
  have h1 : 2 ≤ codeSize p.1 + p.2 + 1 := by
    have := codeSize_pos p.1
    omega
  calc (4 : Nat) = 2 ^ 2 := by norm_num
    _ ≤ betaSq1 p := by
      unfold betaSq1
      exact Nat.pow_le_pow_left h1 2

theorem betaSq0_ge : ∀ p, 1 ≤ betaSq0 p := by
  intro p
  unfold betaSq0
  have h1 : 1 ≤ codeSize p.1 + p.2 := by
    have := codeSize_pos p.1
    omega
  calc (1 : Nat) = 1 ^ 2 := by norm_num
    _ ≤ (codeSize p.1 + p.2) ^ 2 := Nat.pow_le_pow_left h1 2

theorem sq1_of_beta_eq_nine {c : OCode} {x : Nat}
    (h : betaSq1 (c, x) = 9) : codeSize c + x + 1 = 3 := by
  have h2 : (codeSize c + x + 1) ^ 2 = 3 ^ 2 := h
  have hle : codeSize c + x + 1 ≤ 3 := by
    by_contra hcon
    have h4 : 4 ≤ codeSize c + x + 1 := by omega
    have hsq : 4 * 4 ≤ (codeSize c + x + 1) * (codeSize c + x + 1) :=
      Nat.mul_le_mul h4 h4
    rw [pow_two] at h2
    omega
  have hge : 3 ≤ codeSize c + x + 1 := by
    by_contra hcon
    have h2' : codeSize c + x + 1 ≤ 2 := by omega
    have hsq : (codeSize c + x + 1) * (codeSize c + x + 1) ≤ 2 * 2 :=
      Nat.mul_le_mul h2' h2'
    rw [pow_two] at h2
    omega
  omega

theorem sq0_of_beta_eq_four {c : OCode} {x : Nat}
    (h : betaSq0 (c, x) = 4) : codeSize c + x = 2 := by
  have h2 : (codeSize c + x) ^ 2 = 2 ^ 2 := h
  have hle : codeSize c + x ≤ 2 := by
    by_contra hcon
    have h3 : 3 ≤ codeSize c + x := by omega
    have hsq : 3 * 3 ≤ (codeSize c + x) * (codeSize c + x) :=
      Nat.mul_le_mul h3 h3
    rw [pow_two] at h2
    omega
  have hge : 2 ≤ codeSize c + x := by
    by_contra hcon
    have h1 : codeSize c + x ≤ 1 := by omega
    have hsq : (codeSize c + x) * (codeSize c + x) ≤ 1 * 1 :=
      Nat.mul_le_mul h1 h1
    rw [pow_two] at h2
    omega
  omega

/-- Empty gap at sq1 clock value 9: no code of size s with
s+x+1=3 attains 2 empty queries at fuel 9 (finite cases:
size 1 at x=1 has at most 1 query; size 2 at x=0 is
rfind' of a leaf, at most 1 empty query before stopping or
exhausting). -/
theorem sq1_gap_empty_ne {c : OCode} {x : Nat} (h : betaSq1 (c, x) = 9) :
    tmCost (fun _ => false) 9 c x ≠ (9, 2) := by
  have hsx := sq1_of_beta_eq_nine h
  have hspos := codeSize_pos c
  cases c with
  | zero =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | succ =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | left =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.1 = 0 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
    simp [tmCost, OEvalnQ, hv]
  | right =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.2 = 1 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
      rfl
    simp [tmCost, OEvalnQ, hv]
  | query =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | pair cf cg =>
    simp [codeSize] at hsx
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    omega
  | comp cf cg =>
    simp [codeSize] at hsx
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    omega
  | prec cf cg =>
    simp [codeSize] at hsx
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    omega
  | rfind' cf =>
    have hcf : codeSize cf = 1 := by
      have hpos := codeSize_pos cf
      simp [codeSize] at hsx
      omega
    have hx : x = 0 := by
      simp [codeSize] at hsx
      omega
    subst hx
    cases cf with
    | zero =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | succ =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      have hp1 : Nat.pair 0 1 = 1 := by decide
      have hp2 : Nat.pair 0 2 = 4 := by decide
      have hp3 : Nat.pair 0 3 = 9 := by decide
      have hv1 : (1 : Nat).unpair = (0, 1) := by
        conv_lhs => rw [show (1 : Nat) = Nat.pair 0 1 from by decide]
        rw [Nat.unpair_pair]
      have hv4 : (4 : Nat).unpair = (0, 2) := by
        conv_lhs => rw [show (4 : Nat) = Nat.pair 0 2 from by decide]
        rw [Nat.unpair_pair]
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1, hp2, hp3, hv1, hv4]
    | left =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | right =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | query =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | pair cf cg =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | comp cf cg =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | prec cf cg =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | rfind' cf =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      omega

theorem sq0_gap_empty_ne {c : OCode} {x : Nat} (h : betaSq0 (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 2) := by
  have hsx := sq0_of_beta_eq_four h
  have hspos := codeSize_pos c
  cases c with
  | zero =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | succ =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | left =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.1 = 0 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
    simp [tmCost, OEvalnQ, hv]
  | right =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    have hv : (1 : Nat).unpair.2 = 1 := by
      rw [show (1 : Nat) = Nat.pair 0 1 from by decide, Nat.unpair_pair]
      rfl
    simp [tmCost, OEvalnQ, hv]
  | query =>
    have hx : x = 1 := by simp [codeSize] at hsx; omega
    subst hx
    simp [tmCost, OEvalnQ]
  | pair cf cg =>
    simp [codeSize] at hsx
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    omega
  | comp cf cg =>
    simp [codeSize] at hsx
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    omega
  | prec cf cg =>
    simp [codeSize] at hsx
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    omega
  | rfind' cf =>
    have hcf : codeSize cf = 1 := by
      have hpos := codeSize_pos cf
      simp [codeSize] at hsx
      omega
    have hx : x = 0 := by
      simp [codeSize] at hsx
      omega
    subst hx
    cases cf with
    | zero =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | succ =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      have hp1 : Nat.pair 0 1 = 1 := by decide
      have hp2 : Nat.pair 0 2 = 4 := by decide
      have hp3 : Nat.pair 0 3 = 9 := by decide
      have hv1 : (1 : Nat).unpair = (0, 1) := by
        conv_lhs => rw [show (1 : Nat) = Nat.pair 0 1 from by decide]
        rw [Nat.unpair_pair]
      have hv4 : (4 : Nat).unpair = (0, 2) := by
        conv_lhs => rw [show (4 : Nat) = Nat.pair 0 2 from by decide]
        rw [Nat.unpair_pair]
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1, hp2, hp3, hv1, hv4]
    | left =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | right =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | query =>
      have hp0 : Nat.pair 0 0 = 0 := by decide
      simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0]
    | pair cf cg =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | comp cf cg =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | prec cf cg =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | rfind' cf =>
      simp [codeSize] at hcf
      have h1 := codeSize_pos cf
      omega

theorem sq1_oracle_witness :
    tmCost (fun n => decide (n = 0)) 9 (.rfind' .query) 0 = (9, 2) := by
  have hp0 : Nat.pair 0 0 = 0 := by decide
  have hp1 : Nat.pair 0 1 = 1 := by decide
  simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1]

theorem sq0_oracle_witness :
    tmCost (fun n => decide (n = 0)) 4 (.rfind' .query) 0 = (4, 2) := by
  have hp0 : Nat.pair 0 0 = 0 := by decide
  have hp1 : Nat.pair 0 1 = 1 := by decide
  simp [tmCost, OEvalnQ, Nat.unpair_pair, hp0, hp1]

theorem AEvalnQ_atSq_witness_sq1 :
    AEvalnQ (fun n => AtSq (OCode.query, n)) 9 (.rfind' .query) 0
      = some (1, 2) := by
  simp [AEvalnQ, AtSq, Nat.unpair_pair]
  decide

theorem AEvalnQ_atSq_witness_sq0 :
    AEvalnQ (fun n => AtSq (OCode.query, n)) 4 (.rfind' .query) 0
      = some (1, 2) := by
  simp [AEvalnQ, AtSq, Nat.unpair_pair]
  decide

def qBSq1 : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (9, 2) then false else true

def qBSq0 : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 2) then false else true

theorem qBSq1_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h9 : c ≠ (9, 2)) :
    qBSq1 c = true := by
  simp [qBSq1, h1, h9]

theorem qBSq0_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 2)) :
    qBSq0 c = true := by
  simp [qBSq0, h1, h4]

/-- Squared candidate at clockSq1 (EXT-G + P-sq1* labelling):
beta = (size+input+1)^2, false-set {(0,1),(9,2)}, N=12. -/
def candidateSq1Beta : TMBetaBarrierSlot where
  beta := betaSq1
  oracleCost := oracleCostSq betaSq1
  algCost := algCostSq betaSq1
  Qb := qBSq1
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (betaSq1 p) p.1 p.2
    show qBSq1 (tmCost (fun _ => false) (betaSq1 p) p.1 p.2) = true
    rw [hq]
    apply qBSq1_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp at h1
      have := betaSq1_ge p
      omega
    · intro hcon
      have hbeta : betaSq1 p = 9 := congrArg Prod.fst hcon
      have hq2 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 9 p.1 p.2 = (9, 2) := by
        have htmp := hq
        rw [hbeta, hq2] at htmp
        exact htmp
      exact sq1_gap_empty_ne hbeta hcost
  hf_notQ := by simp [qBSq1]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.rfind' .query, 0), (.zero, 1), by simp⟩
  cost_nonconstant := by
    refine ⟨(.zero, 0), (.query, 0), ?_⟩
    have h1 : betaSq1 (OCode.zero, 0) = 4 := rfl
    have h2 : betaSq1 (OCode.query, 0) = 4 := rfl
    show tmCost (fun _ => false) (betaSq1 (OCode.zero, 0)) OCode.zero 0
      ≠ tmCost (fun _ => false) (betaSq1 (OCode.query, 0)) OCode.query 0
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    exact algCostSq_bool betaSq1 O p
  breakRel := by
    refine ⟨fun a => decide (a.2 = 0), (.rfind' .query, 0), ?_⟩
    show qBSq1 (tmCost (fun n => decide (n = 0)) (betaSq1 (.rfind' .query, 0))
      (.rfind' .query) 0) = false
    have h1 : betaSq1 (.rfind' .query, 0) = 9 := rfl
    rw [h1, sq1_oracle_witness]
    simp [qBSq1]
  breakAlg := by
    refine ⟨AtSq, (.rfind' .query, 0), AtSq_ne_one, ?_⟩
    show qBSq1 (algCostSq betaSq1 AtSq (.rfind' .query, 0)) = false
    have h1 : betaSq1 (.rfind' .query, 0) = 9 := rfl
    have h2 : algCostSq betaSq1 AtSq (.rfind' .query, 0) = (9, 2) := by
      unfold algCostSq
      rw [h1, AEvalnQ_atSq_witness_sq1]
    rw [h2]
    simp [qBSq1]
  boundedViolators := by
    refine ⟨12, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1
      simp [bits, actions] at hc
    · by_cases h9 : c = (9, 2)
      · subst h9
        simp [bits, actions] at hc
      · exact qBSq1_true_of_ne h1 h9

/-- Squared candidate at clockSq0 (EXT-G + P-sq0* labelling):
beta = (size+input)^2, false-set {(0,1),(4,2)}, N=7. -/
def candidateSq0Beta : TMBetaBarrierSlot where
  beta := betaSq0
  oracleCost := oracleCostSq betaSq0
  algCost := algCostSq betaSq0
  Qb := qBSq0
  f := (0, 1)
  tm_consistent_beta := fun _ _ => rfl
  universalProofTM := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (betaSq0 p) p.1 p.2
    show qBSq0 (tmCost (fun _ => false) (betaSq0 p) p.1 p.2) = true
    rw [hq]
    apply qBSq0_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp at h1
      have := betaSq0_ge p
      omega
    · intro hcon
      have hbeta : betaSq0 p = 4 := congrArg Prod.fst hcon
      have hq2 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 4 p.1 p.2 = (4, 2) := by
        have htmp := hq
        rw [hbeta, hq2] at htmp
        exact htmp
      exact sq0_gap_empty_ne hbeta hcost
  hf_notQ := by simp [qBSq0]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.rfind' .query, 0), (.zero, 1), by simp⟩
  cost_nonconstant := by
    refine ⟨(.zero, 0), (.query, 0), ?_⟩
    have h1 : betaSq0 (OCode.zero, 0) = 1 := rfl
    have h2 : betaSq0 (OCode.query, 0) = 1 := rfl
    show tmCost (fun _ => false) (betaSq0 (OCode.zero, 0)) OCode.zero 0
      ≠ tmCost (fun _ => false) (betaSq0 (OCode.query, 0)) OCode.query 0
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    exact algCostSq_bool betaSq0 O p
  breakRel := by
    refine ⟨fun a => decide (a.2 = 0), (.rfind' .query, 0), ?_⟩
    show qBSq0 (tmCost (fun n => decide (n = 0)) (betaSq0 (.rfind' .query, 0))
      (.rfind' .query) 0) = false
    have h1 : betaSq0 (.rfind' .query, 0) = 4 := rfl
    rw [h1, sq0_oracle_witness]
    simp [qBSq0]
  breakAlg := by
    refine ⟨AtSq, (.rfind' .query, 0), AtSq_ne_one, ?_⟩
    show qBSq0 (algCostSq betaSq0 AtSq (.rfind' .query, 0)) = false
    have h1 : betaSq0 (.rfind' .query, 0) = 4 := rfl
    have h2 : algCostSq betaSq0 AtSq (.rfind' .query, 0) = (4, 2) := by
      unfold algCostSq
      rw [h1, AEvalnQ_atSq_witness_sq0]
    rw [h2]
    simp [qBSq0]
  boundedViolators := by
    refine ⟨7, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1
      simp [bits, actions] at hc
    · by_cases h4 : c = (4, 2)
      · subst h4
        simp [bits, actions] at hc
      · exact qBSq0_true_of_ne h1 h4

/-! ## 42. Bridge circuit candidate (concrete consumed beta)

`bridgeCandidate` below is the concrete circuit candidate as a
`CircBetaBarrierSlot` instance, replayed from
`lean/BridgeCandidateShadow.lean` (loop bridgecandidate_01):
the circuit datatype `Circ` with lazy-`iteC` evaluator `evalC`
and algebraic evaluator `evalAC` (Int oracle answers read as
true iff nonzero, agreeing with `evalC` under Bool embedding,
`evalAC_bool_embed`), the frozen-empty consumed circuit beta
`betaCons p = stepsOf emptyO p.2 p.1`, concrete cost
`oracleCostC O p = (betaCons p, queriesOf O p.2 p.1)` (the
P-concrete* clause, replacing `tm_consistent_beta` exactly as
section 38 `ConsumedBetaSlot` replaces that clause for the
consumed OCode clock), `Qb := circQb` with false-set
`{(0, 1), (3, 6)}`, `f := (0, 1)`, bounded violators at
`N = 10`, `breakRel`/`breakAlg` at the gap point `(3, 6)`
witnessed by `branchCirc` (empty cost `(3, 1)`, always-true
oracle cost `(3, 6)`, algebraic `AtStarC` cost `(3, 6)`).

The gap point `(3, 6)` is empty-unattainable at this beta:
`(0, 1)` since `betaCons p >= 1` (`steps_pos`), and `(3, 6)`
since empty queries never exceed steps (`queries_le_steps`),
so at frozen beta 3 empty queries are at most 3. Statements
and proofs are unchanged from the shadow; collision inventory
against sections 36-41 machinery was empty (no `Circ`, `evalC`,
`evalAC`, `betaCons`, etc. in this file), so no `CircB*`
prefixing was needed. Provenance caveat carried from the
shadow header: the evaluator is replayed from
`BridgeSpectraShadow`'s stand-in (via BridgeCandidateShadow);
if `BridgeInstShadow` lands with a different evaluator (e.g.
eager IF), the `(3, 6)` witness must be rechecked.

Labelled FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-concrete*
premise: `cost(p, O) = (steps_empty(p), queries_O(p))`) only,
per the shadow header; no RUN 1607 filler label is claimed, no
claim about P vs NP, and no circuit lower bound. Sections
35/39 emptiness statements are about the simultaneous
single-fuel TM forms and are untouched. -/

inductive Circ where
  | constF : Circ
  | constT : Circ
  | input (i : Nat) : Circ
  | oracleLeaf (k : Nat) : Circ
  | notC (c : Circ) : Circ
  | andC (a b : Circ) : Circ
  | orC (a b : Circ) : Circ
  | oracleOf (c : Circ) : Circ
  | iteC (cond a b : Circ) : Circ
deriving DecidableEq, Repr

/-- Structural evaluator: returns (value, queries, steps). The
`iteC` gate is lazy (only the taken branch is evaluated). -/
def evalC (O a : Nat -> Bool) : Circ -> Bool × Nat × Nat
  | .constF => (false, 0, 1)
  | .constT => (true, 0, 1)
  | .input i => (a i, 0, 1)
  | .oracleLeaf k => (O k, 1, 1)
  | .notC c =>
    let r := evalC O a c
    (!r.1, r.2.1, r.2.2 + 1)
  | .andC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 && r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .orC x y =>
    let r1 := evalC O a x
    let r2 := evalC O a y
    (r1.1 || r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .oracleOf c =>
    let r := evalC O a c
    (O (if r.1 then 1 else 0), r.2.1 + 1, r.2.2 + 1)
  | .iteC cond x y =>
    let r := evalC O a cond
    let r2 := if r.1 then evalC O a x else evalC O a y
    (r2.1, r.2.1 + r2.2.1, r.2.2 + r2.2.2 + 1)

def queriesOf (O a : Nat -> Bool) (c : Circ) : Nat := (evalC O a c).2.1

def stepsOf (O a : Nat -> Bool) (c : Circ) : Nat := (evalC O a c).2.2

/-- Queries never exceed evaluated steps (replayed statement;
proof fixed vs the spectra file, see header). -/
theorem queries_le_steps (O a : Nat -> Bool) :
    ∀ c : Circ, queriesOf O a c ≤ stepsOf O a c := by
  intro c
  induction c with
  | constF => simp [queriesOf, stepsOf, evalC]
  | constT => simp [queriesOf, stepsOf, evalC]
  | input i => simp [queriesOf, stepsOf, evalC]
  | oracleLeaf k => simp [queriesOf, stepsOf, evalC]
  | notC c ih =>
    simp only [queriesOf, stepsOf, evalC] at ih ⊢
    omega
  | andC x y ihx ihy =>
    simp only [queriesOf, stepsOf, evalC] at ihx ihy ⊢
    omega
  | orC x y ihx ihy =>
    simp only [queriesOf, stepsOf, evalC] at ihx ihy ⊢
    omega
  | oracleOf c ih =>
    simp only [queriesOf, stepsOf, evalC] at ih ⊢
    omega
  | iteC cond x y ihc ihx ihy =>
    simp only [queriesOf, stepsOf, evalC] at ihc ihx ihy ⊢
    split <;> omega

/-- Every run takes at least one step (proof fixed likewise). -/
theorem steps_pos (O a : Nat -> Bool) :
    ∀ c : Circ, 1 ≤ stepsOf O a c := by
  intro c
  induction c with
  | constF => simp [stepsOf, evalC]
  | constT => simp [stepsOf, evalC]
  | input i => simp [stepsOf, evalC]
  | oracleLeaf k => simp [stepsOf, evalC]
  | notC c ih => simp only [stepsOf, evalC] at ih ⊢; omega
  | andC x y ihx ihy => simp only [stepsOf, evalC] at ihx ihy ⊢; omega
  | orC x y ihx ihy => simp only [stepsOf, evalC] at ihx ihy ⊢; omega
  | oracleOf c ih => simp only [stepsOf, evalC] at ih ⊢; omega
  | iteC cond x y ihc ihx ihy =>
    simp only [stepsOf, evalC] at ihc ihx ihy ⊢
    split <;> omega

/-! ## Algebraic circuit evaluator (evalB2A-style, replayed shape) -/

/-- Algebraic evaluator: oracle answers are Ints, read as true iff
nonzero. Bool embedding (values 0/1) therefore agrees with `evalC`
on values, queries, and steps. -/
def evalAC (At : Nat -> Int) (b : Nat -> Bool) : Circ -> Bool × Nat × Nat
  | .constF => (false, 0, 1)
  | .constT => (true, 0, 1)
  | .input i => (b i, 0, 1)
  | .oracleLeaf k => (At k ≠ 0, 1, 1)
  | .notC c =>
    let r := evalAC At b c
    (!r.1, r.2.1, r.2.2 + 1)
  | .andC x y =>
    let r1 := evalAC At b x
    let r2 := evalAC At b y
    (r1.1 && r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .orC x y =>
    let r1 := evalAC At b x
    let r2 := evalAC At b y
    (r1.1 || r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2 + 1)
  | .oracleOf c =>
    let r := evalAC At b c
    (At (if r.1 then 1 else 0) ≠ 0, r.2.1 + 1, r.2.2 + 1)
  | .iteC cond x y =>
    let r := evalAC At b cond
    let r2 := if r.1 then evalAC At b x else evalAC At b y
    (r2.1, r.2.1 + r2.2.1, r.2.2 + r2.2.2 + 1)

theorem evalAC_bool_embed (O : Nat -> Bool) (b : Nat -> Bool) :
    ∀ c : Circ,
      evalAC (fun n => if O n then (1 : Int) else 0) b c = evalC O b c := by
  intro c
  induction c with
  | constF => simp [evalAC, evalC]
  | constT => simp [evalAC, evalC]
  | input i => simp [evalAC, evalC]
  | oracleLeaf k => cases O k <;> simp [evalAC, evalC]
  | notC c ih => simp [evalAC, evalC, ih]
  | andC x y ihx ihy => simp [evalAC, evalC, ihx, ihy]
  | orC x y ihx ihy => simp [evalAC, evalC, ihx, ihy]
  | oracleOf c ih =>
    simp only [evalAC, evalC, ih]
    cases O (if (evalC O b c).1 then 1 else 0) <;> simp
  | iteC cond x y ihc ihx ihy =>
    simp only [evalAC, evalC, ihc, ihx, ihy]

def emptyO : Nat -> Bool := fun _ => false

def falseA : Nat -> Bool := fun _ => false

def oracleChain : Nat -> Circ
  | 0 => .oracleLeaf 0
  | n + 1 => .oracleOf (oracleChain n)

/-- Branching witness (replayed): lazy IF on oracle leaf 0; empty
run takes the else branch (beta 3, 1 query), always-true oracle
takes the then branch (oracleChain 4, 6 queries total). -/
def branchCirc : Circ := .iteC (.oracleLeaf 0) (oracleChain 4) .constF

/-! ## Concrete consumed beta and costs (P-concrete* clause) -/

abbrev ObjC := Circ × (Nat -> Bool)

/-- Frozen-empty consumed circuit beta (spectra `kappaCons`). -/
def betaCons (p : ObjC) : Nat := stepsOf emptyO p.2 p.1

/-- Concrete Boolean cost: frozen empty steps, queries under `O`. -/
def oracleCostC (O : Nat -> Bool) (p : ObjC) : Cost :=
  (betaCons p, queriesOf O p.2 p.1)

/-- Algebraic cost: same frozen beta, queries under `evalAC`. -/
def algCostC (At : Nat -> Int) (p : ObjC) : Cost :=
  (betaCons p, (evalAC At p.2 p.1).2.1)

theorem algCostC_bool (O : Nat -> Bool) (p : ObjC) :
    algCostC (fun n => if O n then (1 : Int) else 0) p = oracleCostC O p := by
  simp [algCostC, oracleCostC, queriesOf, evalAC_bool_embed]

/-- Finite false-set predicate: false exactly at `(0, 1)` and `(3, 6)`. -/
def circQb : Cost -> Bool :=
  fun c => !(c = (0, 1) || c = (3, 6))

theorem circQb_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h3 : c ≠ (3, 6)) :
    circQb c = true := by
  simp [circQb, h1, h3]

/-! ## Slot structures (section 36 form, circuit mirror) -/

structure CircBetaSlot where
  beta : ObjC -> Nat
  oracleCost : (Nat -> Bool) -> ObjC -> Cost
  algCost : (Nat -> Int) -> ObjC -> Cost
  Qb : Cost -> Bool
  f : Cost
  cost_consistent : ∀ (O : Nat -> Bool) (p : ObjC),
    oracleCost O p = (beta p, queriesOf O p.2 p.1)
  universalProofTM : ∀ p, Qb (oracleCost emptyO p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : ObjC, p ≠ q
  cost_nonconstant : ∃ p q : ObjC,
    oracleCost emptyO p ≠ oracleCost emptyO q
  costA_bool : ∀ (O : Nat -> Bool) p,
    algCost (fun n => if O n then (1 : Int) else 0) p = oracleCost O p

structure CircBetaBarrierSlot extends CircBetaSlot where
  breakRel : ∃ (O : Nat -> Bool) (p : ObjC),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : Nat -> Int) (p : ObjC),
    (∀ k, Atild k = 0 ∨ Atild k = 1 -> Atild k = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c -> Qb c = true

/-! ## Breaking witnesses at `(3, 6)` -/

theorem branchCirc_empty_cost :
    oracleCostC emptyO (branchCirc, falseA) = (3, 1) := by
  decide

theorem branchCirc_oracle_cost :
    oracleCostC (fun _ => true) (branchCirc, falseA) = (3, 6) := by
  decide

/-- Algebraic breakAlg pattern: value 2 exactly at oracle gate 0,
else 0. It flips the lazy branch of `branchCirc` (cond reads
nonzero as true), so the algebraic run takes the then branch. -/
def AtStarC : Nat -> Int := fun k => if k = 0 then 2 else 0

theorem algCostC_atStarC :
    algCostC AtStarC (branchCirc, falseA) = (3, 6) := by
  decide

/-! ## The candidate instance -/

/-- CANDIDATE-COMPLETE (circuit consumed-beta variant): every
`CircBetaBarrierSlot` field kernel-green in one instance at
`beta p = steps of the empty run`. Labelled
FILLER-UNDER-EXTENDED-SPEC (EXT-G + P-concrete*) only; no RUN 1607
label claimed, no P=NP / P!=NP claim, no circuit lower bound. -/
def bridgeCandidate : CircBetaBarrierSlot where
  beta := betaCons
  oracleCost := oracleCostC
  algCost := algCostC
  Qb := circQb
  f := (0, 1)
  cost_consistent := fun _ _ => rfl
  universalProofTM := by
    intro p
    show circQb (oracleCostC emptyO p) = true
    apply circQb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      have hpos : 1 ≤ betaCons p := steps_pos emptyO p.2 p.1
      simp [oracleCostC] at h1
      omega
    · intro hcon
      have hbeta : betaCons p = 3 := congrArg Prod.fst hcon
      have hq : queriesOf emptyO p.2 p.1 = 6 := congrArg Prod.snd hcon
      have hle := queries_le_steps emptyO p.2 p.1
      simp [betaCons] at hbeta hq
      omega
  hf_notQ := by simp [circQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(branchCirc, falseA), (.constF, falseA), by
    intro h
    have hf := congrArg Prod.fst h
    simp [branchCirc] at hf⟩
  cost_nonconstant := by
    refine ⟨(branchCirc, falseA), (.constF, falseA), ?_⟩
    have h1 : oracleCostC emptyO (branchCirc, falseA) = (3, 1) :=
      branchCirc_empty_cost
    have h2 : oracleCostC emptyO (Circ.constF, falseA) = (1, 0) := by
      decide
    rw [h1, h2]
    simp
  costA_bool := by
    intro O p
    show algCostC (fun n => if O n then (1 : Int) else 0) p = _
    exact algCostC_bool O p
  breakRel := by
    refine ⟨fun _ => true, (branchCirc, falseA), ?_⟩
    show circQb (oracleCostC (fun _ => true) (branchCirc, falseA)) = false
    rw [branchCirc_oracle_cost]
    simp [circQb]
  breakAlg := by
    refine ⟨AtStarC, (branchCirc, falseA), ?_, ?_⟩
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        simp [AtStarC] at hk
      · simp [AtStarC, hk0]
    · show circQb (algCostC AtStarC (branchCirc, falseA)) = false
      rw [algCostC_atStarC]
      simp [circQb]
  boundedViolators := by
    refine ⟨10, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h3 : c = (3, 6)
      · subst h3; simp [bits, actions] at hc
      · exact circQb_true_of_ne h1 h3

/-! ## Axiom audit (0 sorryAx everywhere; core none/propext, §§11-42 standard trio - see header) -/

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

#print axioms OCode.erase_embed
#print axioms TMConstructivePoly.of_code_poly
#print axioms TMConstructivePoly.of_erase_code
#print axioms TMConstructivePoly.of_embed_code_via_erase
#print axioms pair_pair_add_lt_quartic
#print axioms tmConstructivePoly_zeroPair_via_bridge
#print axioms evaln_some_mono
#print axioms evaln_input_le_of_succ
#print axioms evaln_prec_succ_of
#print axioms evaln_prec_zero_of
#print axioms evaln_rfind'_succ_of
#print axioms evaln_rfind'_zero_of
#print axioms evaln_prec_iterate
#print axioms evaln_rfind'_iterate_aux
#print axioms evaln_rfind'_iterate
#print axioms evaln_prec_poly
#print axioms unaryEnc_length
#print axioms tm2ConstructivePoly_zeroPair
#print axioms tm2ConstructivePoly_eq
#print axioms tm2ConstructivePoly_le
#print axioms TMConstructivePoly.of_tm2_of_sim
#print axioms checkerTM2_step_none_of_halted
#print axioms tm2Run_none_of_halted
#print axioms tm2Run_add_of_eq
#print axioms tm2Run_halt_unique
#print axioms tm2SimByOCode_checkerTM2
#print axioms evaln_succCode
#print axioms evaln_predPairCode
#print axioms evaln_idCode
#print axioms evaln_predCode
#print axioms evaln_subCode
#print axioms evaln_swapCode
#print axioms evaln_eqCode
#print axioms pair_nested_le
#print axioms tmConstructivePoly_eqProp
#print axioms tmConstructivePoly_leProp
#print axioms evaln_eqCode_poly
#print axioms evaln_subCode_poly
#print axioms tm2SimByOCode_eqChkTM2
#print axioms tm2SimByOCode_leChkTM2
#print axioms TMConstructivePoly.of_tm2_of_sim'
#print axioms tmConstructivePoly_zeroPair_of_tm2
#print axioms tmConstructivePoly_eqProp_of_tm2
#print axioms tmConstructivePoly_leProp_of_tm2
#print axioms pump_eval
#print axioms pump_tmCost
#print axioms tmCost_zero
#print axioms tmCost_mem
#print axioms no_tmBarrierSlot
#print axioms mem_codesUpTo_self
#print axioms clock3_complete
#print axioms clock3_gap
#print axioms clock3_witness_oracle
#print axioms AEvalnQ_bool_embed
#print axioms algCostNat_bool
#print axioms AEvalnQ_atStar_witness
#print axioms algCostNat_atStar_witness
#print axioms candidateN2Beta
#print axioms size4_all_ok
#print axioms size4_empty_ne
#print axioms witness_oracle_cost
#print axioms AEvalnQ_atStar_size4
#print axioms algCostSizeEv_atStar
#print axioms candidateN3Beta
#print axioms evalB2_queries_le_consumed
#print axioms costFun_empty_queries_le_clock
#print axioms clockFun_pos
#print axioms loopClock
#print axioms loop_oracle_cost
#print axioms costFun_empty_ne
#print axioms evalB2A_bool_embed
#print axioms algCostCons_bool
#print axioms evalB2A_atLoop
#print axioms algCostCons_atLoop
#print axioms candidateN4Consumed
#print axioms tm2_attainable_pos
#print axioms runQ_halt_stable
#print axioms tm2Cost_of_halting
#print axioms tm2CostH_of_halting
#print axioms loopTM_not_halting
#print axioms tm2BarrierSlot2_all
#print axioms no_tm2BarrierSlot2
#print axioms no_tm2BarrierSlot2H
#print axioms prodK4_empty_ne
#print axioms prodK4_oracle
#print axioms algCostProd_bool
#print axioms algCostProd_atStar
#print axioms productCandidate
#print axioms sq1_gap_empty_ne
#print axioms sq0_gap_empty_ne
#print axioms sq1_oracle_witness
#print axioms sq0_oracle_witness
#print axioms AEvalnQ_atSq_witness_sq1
#print axioms AEvalnQ_atSq_witness_sq0
#print axioms candidateSq1Beta
#print axioms candidateSq0Beta
#print axioms queries_le_steps
#print axioms steps_pos
#print axioms evalAC_bool_embed
#print axioms algCostC_bool
#print axioms branchCirc_empty_cost
#print axioms branchCirc_oracle_cost
#print axioms algCostC_atStarC
#print axioms bridgeCandidate
end SlotIIAtom
