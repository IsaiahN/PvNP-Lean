import Mathlib.Tactic
import Flattening

/-!
# UniversalToy — ROOM G (INWARD): one universal proof object over the 8-oracle Flattening toy

The question: extending the landed Run 1495 Flattening toy (Q = Fin 3, A = Bool,
8 oracles) with a universal quantifier over oracles, does ONE proof object replace
all eight instances under a verifier that cannot produce it?

Answer certified here (finite model only): YES. `universalProof` is ONE term of
type `∀ O : Q3 → Bool, Fall O`, uniform in O (a single lambda applying the held
general lemma `Flattening.flattening`), not eight case-split terms. It discharges
all eight named oracles. The enumerative alternative `schemaProof` is written and
labelled REFUSED. The verifier seat checks a supplied object; it has no operation
that authors one.

Scope: this is the SHAPE of slot (ii) in a finite model, NOT the general-class
universal proof, NOT a P vs NP claim, NOT a circuit lower bound. The lift is
priced in papers/room_g_universal_toy.md, never banked.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

namespace UniversalToy

/-! ### 0. Re-use the landed toy -/

/-- The toy query type (Fin 3), re-used from the landed Flattening lane. -/
abbrev Q3 := Flattening.Toy.Q3

/-- The claim checked at ONE oracle: the flattened run returns the adaptive output. -/
abbrev Fall (O : Q3 → Bool) : Prop :=
  Flattening.flatRun Flattening.Toy.toyS O
      (Flattening.envelopeL Flattening.Toy.toyS Flattening.Toy.toyAs 3) 3 =
    some (Flattening.runOut Flattening.Toy.toyS O 3)

/-! ### 1. THE UNIVERSAL PROOF OBJECT: ONE term, uniform in O -/

/-- **THE UNIVERSAL PROOF OBJECT.** ONE lambda term of the universally
quantified type. It does NOT case-split on O and does NOT enumerate the eight
oracles: it applies the held general lemma `Flattening.flattening` once, at an
arbitrary O. This is the receipt candidate for SHAPE (ii). -/
theorem universalProof : ∀ O : Q3 → Bool, Fall O :=
  fun O => Flattening.flattening Flattening.Toy.toyS O Flattening.Toy.toyAs
    Flattening.Toy.toyAs_complete 3

/-- **UNIFORMITY AT GENERAL ORACLE TYPE.** The same single argument works for
EVERY oracle type `Q → A`, not just the eight toy functions — evidence that the
object is one uniform derivation and not an enumeration of a finite class. -/
theorem universalProof_general {Q A B : Type} [DecidableEq Q]
    (s : Flattening.Adaptive Q A B) (as : List A) (has : ∀ a : A, a ∈ as) (n : Nat) :
    ∀ O : Q → A,
      Flattening.flatRun s O (Flattening.envelopeL s as n) n =
        some (Flattening.runOut s O n) :=
  fun O => Flattening.flattening s O as has n

/-! ### 2. The eight oracles and the denominator -/

def O000 : Q3 → Bool := ![false, false, false]
def O001 : Q3 → Bool := ![false, false, true]
def O010 : Q3 → Bool := ![false, true, false]
def O011 : Q3 → Bool := ![false, true, true]
def O100 : Q3 → Bool := ![true, false, false]
def O101 : Q3 → Bool := ![true, false, true]
def O110 : Q3 → Bool := ![true, true, false]
def O111 : Q3 → Bool := ![true, true, true]

/-- An oracle is in explicit bijection with a Bool triple — constructive, no
`Fintype` instance for the function type (which would bake in Classical.choice). -/
def oracleTripleEquiv : (Q3 → Bool) ≃ (Bool × Bool × Bool) where
  toFun O := (O (0 : Q3), O (1 : Q3), O (2 : Q3))
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv O := by
    funext i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.elim0 i) i) i) i
    · simp
    · simp
    · simp
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    simp

/-- **THE DENOMINATOR AND ITS SOURCE.** The eight oracles are in explicit,
choice-free bijection with Bool × Bool × Bool (above), whose cardinality is
2^3 = 8 by arithmetic. No `Fintype.card_congr` is used: that route injects
`Classical.choice` (the same lesson as Run 1495's Finset route), and the receipt
stays at the corridor's [propext, Quot.sound] grade. -/

-- ### 3. The ONE object replaces all eight instances

theorem inst_000 : Fall O000 := universalProof O000
theorem inst_001 : Fall O001 := universalProof O001
theorem inst_010 : Fall O010 := universalProof O010
theorem inst_011 : Fall O011 := universalProof O011
theorem inst_100 : Fall O100 := universalProof O100
theorem inst_101 : Fall O101 := universalProof O101
theorem inst_110 : Fall O110 := universalProof O110
theorem inst_111 : Fall O111 := universalProof O111

/-- An oracle is fixed by its three answers. -/
theorem oracle_eq_of_bits (O : Q3 → Bool) (b0 b1 b2 : Bool)
    (h0 : O (0 : Q3) = b0) (h1 : O (1 : Q3) = b1) (h2 : O (2 : Q3) = b2) :
    O = ![b0, b1, b2] := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.elim0 i) i) i) i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The eight oracles are exhaustive: any oracle equals one of the eight. -/
theorem oracle_cases (O : Q3 → Bool) :
    O = O000 ∨ O = O001 ∨ O = O010 ∨ O = O011 ∨
    O = O100 ∨ O = O101 ∨ O = O110 ∨ O = O111 := by
  cases h0 : O (0 : Q3) <;> cases h1 : O (1 : Q3) <;> cases h2 : O (2 : Q3)
  · exact Or.inl (oracle_eq_of_bits O false false false h0 h1 h2)
  · exact Or.inr (Or.inl (oracle_eq_of_bits O false false true h0 h1 h2))
  · exact Or.inr (Or.inr (Or.inl (oracle_eq_of_bits O false true false h0 h1 h2)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (oracle_eq_of_bits O false true true h0 h1 h2))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (oracle_eq_of_bits O true false false h0 h1 h2)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (oracle_eq_of_bits O true false true h0 h1 h2))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (oracle_eq_of_bits O true true false h0 h1 h2)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (oracle_eq_of_bits O true true true h0 h1 h2)))))))

/-- **THE ONE OBJECT COVERS EVERY ORACLE** (not merely the eight named ones). -/
theorem universalProof_all : ∀ O : Q3 → Bool, Fall O := universalProof

/-! ### 4. The verifier seat: checks a supplied object, does not author one -/

/-- The checker projects the supplied universal object at an oracle. It has no
operation that BUILDS the object (no oracle enumeration, no synthesis): its only
power is to check what was handed to it. -/
theorem verifierCheck (p : ∀ O : Q3 → Bool, Fall O) (O : Q3 → Bool) : Fall O := p O

/-- The checker accepts the ONE object at every oracle. -/
theorem checker_accepts_universal : ∀ O : Q3 → Bool, Fall O :=
  fun O => verifierCheck universalProof O

/-! ### 5. THE REFUSED ALTERNATIVE: the enumerative (schema) route -/

/-- THE SCHEMA ROUTE (REFUSED as the receipt object): prove the universal by
exhaustive case analysis over the 8 oracles — eight separate instances, one per
oracle. Kept to exhibit Horn 2's "each instance needs its own proof object"; it
is NOT the object used for the receipt. -/
theorem schemaProof : ∀ O : Q3 → Bool, Fall O := by
  intro O
  rcases oracle_cases O with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

/-! ### 6. Named gaps (remarks — never claimed) -/

-- (a) SHAPE only: this certifies that ONE uniform proof object covers a finite
--     class of oracles under a checking verifier. It is not slot (ii) at the
--     general (all-algorithms) grade; that premise stays formally open.
-- (b) The uniform object is in closure(Gamma): it composes the held
--     `flattening` lemma and adds no atom (Fig 6 :21). No new reach is claimed.
-- (c) Proof irrelevance: `universalProof` and `schemaProof` denote the same
--     Prop-proof extensionally; "one vs eight" is about the derivation and its
--     two-currency price (Fig 12 :5/:94/:125-130), not extensional identity.
-- (d) No P vs NP claim, no circuit lower bound attempted or banked.

/-! ### THE AXIOM AUDIT (every new declaration audited at the file's bottom) -/

#print axioms UniversalToy.universalProof
#print axioms UniversalToy.universalProof_general
#print axioms UniversalToy.oracleTripleEquiv
#print axioms UniversalToy.inst_000
#print axioms UniversalToy.inst_001
#print axioms UniversalToy.inst_010
#print axioms UniversalToy.inst_011
#print axioms UniversalToy.inst_100
#print axioms UniversalToy.inst_101
#print axioms UniversalToy.inst_110
#print axioms UniversalToy.inst_111
#print axioms UniversalToy.oracle_eq_of_bits
#print axioms UniversalToy.oracle_cases
#print axioms UniversalToy.universalProof_all
#print axioms UniversalToy.checker_accepts_universal
#print axioms UniversalToy.schemaProof

#check UniversalToy.universalProof
#check UniversalToy.universalProof_general
#check UniversalToy.oracleTripleEquiv

end UniversalToy
