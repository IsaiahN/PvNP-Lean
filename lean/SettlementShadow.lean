import SlotIIAtom

/-!
# Settlement shadow (loop_settlement_census_01): literal P vs NP shapes

CONDITIONAL-ONLY skeleton. This file binds, as ordinary terms, the
two shapes that WOULD settle literal P = NP or literal P != NP in
the repo cost model, and proves only the conditional implications
between the named shape fields. It constructs no algorithm, proves
no circuit lower bound, formalizes no external theorem (Cook-Levin,
Karp-Lipton, Williams, the barrier theorems are external quotes in
papers/loop_settlement_census_01.md), and claims nothing about
whether P = NP or P != NP.

Cost model (repo grade, SlotIIAtom sections 11 and 13-14):
`OCode` with fuel-bounded `OEvalnQ`; `tmCost O k c x = (k, queries)`
on success and `(k, 0)` on failure, so the bits coordinate is the
fuel parameter itself (tmCost_fst_eq_fuel below). A runtime bound in
this model is therefore a pair: `Clocked` (evaluation succeeds
within the fuel) together with a polynomial bound on the fuel in
the input length. The TM2 grade (`Turing.BoolOracleFinTM2`,
`TM2ClockedIn`) is a different machine model; the polytime
translation between TM2 time and OCode fuel is carried below as the
named field TM2TranslationHyp, not proved here (the repo's
TM2-to-OCode bridge is conditional, SlotIIAtom section 32 form).
-/

namespace SettlementShadow

open SlotIIAtom

/-- Polynomial bound shape: some exponent k bounds f n by (n+2)^k. -/
def HasPolyBound (f : Nat -> Nat) : Prop :=
  ∃ k : Nat, ∀ n : Nat, f n ≤ (n + 2) ^ k

/-- In the repo cost model, tmCost's bits coordinate is identically
the fuel parameter, success or failure. Hence a tmCost runtime
bound must conjoin Clocked with a bound on the fuel; tmCost alone
carries no halting information. -/
theorem tmCost_fst_eq_fuel (O : Nat -> Bool) (k : Nat) (c : OCode) (x : Nat) :
    (tmCost O k c x).1 = k := by
  unfold tmCost
  cases OEvalnQ O k c x <;> simp

/-- ROUTE A OBJECT (shape only, no instance claimed): an OCode
algorithm on encodings of Bool lists, clocked within a fuel bound
polynomial in the input length, whose output is 1 exactly on the
sat predicate. The encode map is a parameter: which encoding of
SAT instances is part of the literal settlement statement. -/
structure RouteAObject (encode : List Bool -> Nat) (sat : List Bool -> Prop) where
  code : OCode
  fuel : List Bool -> Nat
  polyFuel : ∃ k : Nat, ∀ x : List Bool, fuel x ≤ (x.length + 2) ^ k
  clocked : ∀ x : List Bool,
    Clocked (fun _ => false) code (encode x) (fuel x)
  correct : ∀ x : List Bool, sat x ↔
    ∃ q : Nat, OEvalnQ (fun _ => false) (fuel x) code (encode x) = some (1, q)

/-- ROUTE A membership shape: P contains the predicate, at the
repo cost grade (clocked fuel polynomial in input length). -/
def InP (encode : List Bool -> Nat) (P : List Bool -> Prop) : Prop :=
  Nonempty (RouteAObject encode P)

/-- ROUTE B membership shape: P/poly contains the predicate.
The circuit family evaluator is abstract here (a length-indexed
Bool function); the poly size bound is carried explicitly. No
circuit datatype is modelled in this skeleton. -/
def InPPoly (P : List Bool -> Prop) : Prop :=
  ∃ (size : Nat -> Nat) (circ : Nat -> List Bool -> Bool),
    HasPolyBound size ∧ ∀ x : List Bool, circ x.length x = true ↔ P x

/-- NAMED conversion field for Route B: a polytime-clocked OCode
algorithm yields a polynomial-size circuit family. This is the
external P subseteq P/poly theorem carried as a named hypothesis;
its proof (uniform algorithm to circuit family, with the model
translation) is not in this file and is not claimed. -/
structure UniformToCircuitHyp (encode : List Bool -> Nat) (P : List Bool -> Prop) where
  convert : InP encode P -> InPPoly P

/-- Conditional skeleton: P subseteq P/poly, modulo the named
conversion field only. -/
theorem p_subset_ppoly_conditional {encode : List Bool -> Nat} {P : List Bool -> Prop}
    (h : UniformToCircuitHyp encode P) (hP : InP encode P) : InPPoly P :=
  h.convert hP

/-- Conditional skeleton, Route B middle step: if the SAT predicate
has no polynomial-size circuit family (the literal P/poly lower
bound shape), then SAT has no polytime-clocked OCode algorithm,
modulo the named conversion field. -/
theorem sat_notinP_of_notinPPoly_conditional {encode : List Bool -> Nat}
    {sat : List Bool -> Prop} (h : UniformToCircuitHyp encode sat)
    (hLB : ¬ InPPoly sat) : ¬ InP encode sat :=
  fun hP => hLB (h.convert hP)

/-- Conditional skeleton, Route B settlement shape: a SAT-in-NP
field plus the P/poly lower bound shape (modulo conversion) rules
out the shape "every NP predicate is in P". The NP predicate is an
abstract parameter; SAT-in-NP membership for the concrete SAT
predicate is an external field, not proved here. -/
theorem pneq_shape_conditional {encode : List Bool -> Nat} {sat : List Bool -> Prop}
    {InNP : (List Bool -> Prop) -> Prop}
    (h : UniformToCircuitHyp encode sat) (hLB : ¬ InPPoly sat)
    (hsatNP : InNP sat) :
    ¬ (∀ P : List Bool -> Prop, InNP P -> InP encode P) :=
  fun hall => sat_notinP_of_notinPPoly_conditional h hLB (hall sat hsatNP)

/-- NAMED transfer field for Route A: a verified polytime SAT
object yields polytime objects for every NP predicate. This packs
the external Cook-Levin reduction and polytime composition of
reduction with SAT algorithm into one named field; neither part is
proved here. -/
structure CookLevinTransferHyp (encode : List Bool -> Nat) (sat : List Bool -> Prop)
    (InNP : (List Bool -> Prop) -> Prop) where
  transfer : RouteAObject encode sat -> ∀ P : List Bool -> Prop, InNP P -> InP encode P

/-- Conditional skeleton, Route A settlement shape: given the
named Cook-Levin transfer field, a verified polytime SAT object
gives the shape "every NP predicate is in P". -/
theorem peq_shape_conditional {encode : List Bool -> Nat} {sat : List Bool -> Prop}
    {InNP : (List Bool -> Prop) -> Prop}
    (hCL : CookLevinTransferHyp encode sat InNP) (hA : RouteAObject encode sat) :
    ∀ P : List Bool -> Prop, InNP P -> InP encode P :=
  hCL.transfer hA

/-- NAMED model-translation field: a repo-grade (OCode/clocked
fuel) polytime object translates to a TM2-grade object with
polytime bound. Carried as a field only; the TM2-to-OCode bridge
in the repo is conditional (SlotIIAtom section 32 form) and the
general polytime simulation overhead is external. No instance
claimed. -/
structure TM2TranslationHyp (encode : List Bool -> Nat) (sat : List Bool -> Prop) where
  translate : ∀ A : RouteAObject encode sat,
    ∃ fuel2 : List Bool -> Nat, HasPolyBound (fun n => fuel2 (List.replicate n false)) ∧
      ∀ x : List Bool, Clocked (fun _ => false) A.code (encode x) (fuel2 x)

#print axioms tmCost_fst_eq_fuel
#print axioms p_subset_ppoly_conditional
#print axioms sat_notinP_of_notinPPoly_conditional
#print axioms pneq_shape_conditional
#print axioms peq_shape_conditional

end SettlementShadow
