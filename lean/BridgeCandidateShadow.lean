import SlotIIAtom

/-!
# Bridge candidate shadow: concrete circuit candidate at the
separated consumed beta (loop bridgecandidate_01, design/shadow only)

Branch taken: SEPARATED. The sister spectra room's verdict
(`lean/BridgeSpectraShadow.lean`, read this loop): B-size and
B-steps are breaking-attainable (not separated); B-consumed is
SEPARATED at the kernel gap point `(3, 6)` - the always-true oracle
attains 6 queries at the frozen empty-run beta 3 of `branchCirc`,
while every circuit in the beta-3 fiber has empty queries at most
3 (`queries_le_steps`). This file invents the concrete candidate at
that beta by the finite false-set recipe, in the TMBetaBarrierSlot
form (SlotIIAtom section 36) mirrored to circuits.

Attribution and replay notes:
- At check time the sister bridge-instantiation file
  `lean/BridgeInstShadow.lean` had NOT landed in tree (checked by
  listing `lean/`). The concrete circuit datatype, evaluator
  `evalC`, query/step accounting, and consumed beta `kappaCons`
  below are therefore replayed semantically verbatim from
  `BridgeSpectraShadow` (its local stand-in, kept compatible with
  the expected bridge shape; if BridgeInst lands with a different
  evaluator, e.g. eager IF, the `(3, 6)` witness must be rechecked,
  exactly as the spectra header warns).
- The spectra file as checked did not build EXIT=0 (its `iteC`
  induction steps and `notChain` lemmas fail; `queries_le_steps`
  there carries sorryAx). The two bounds replayed here
  (`queries_le_steps`, `steps_pos`) have their proofs fixed: unfold
  in the induction hypotheses as well as the goal (`simp only ...
  at ih ⊢`) and close the lazy branch with `split`. Statements and
  evaluator semantics are unchanged. The concrete witness facts
  were already axiom-free `decide` in the spectra file.
- Structure form: SlotIIAtom section 36 (`TMBetaSlot` /
  `TMBetaBarrierSlot`), mirrored to objects `Circ × (Nat -> Bool)`
  with the concrete cost clause in place of `tm_consistent_beta`,
  exactly as section 38 (`ConsumedBetaSlot`, P-N4*) replaces that
  clause for the consumed OCode clock. The clause here is named
  P-concrete*: `cost(p, O) = (steps_empty(p), queries_O(p))`, the
  frozen-empty consumed circuit beta, with actions from the same
  run under `O`. `algCost` uses the algebraic circuit evaluator
  `evalAC` (evalB2A-style: Int oracle answers read as true iff
  nonzero), agreeing with `evalC` under Bool embedding
  (`evalAC_bool_embed`).

Label: CANDIDATE-COMPLETE under FILLER-UNDER-EXTENDED-SPEC
(EXT-G + P-concrete*) only. No RUN 1607 filler label is claimed, no
claim about P vs NP, and no circuit lower bound.

False-set: `{(0, 1), (3, 6)}`. `(0, 1)` is empty-unattainable at
this beta since `betaCons p = steps_empty p >= 1` (`steps_pos`);
`(3, 6)` is empty-unattainable since empty queries at beta 3 are
at most 3 (`queries_le_steps`). `f := (0, 1)`, `N = 10`.
-/

namespace BridgeCandidateShadow

open SlotIIAtom

/-! ## Circuit datatype and evaluator (replayed from BridgeSpectraShadow) -/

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

#print axioms queries_le_steps
#print axioms steps_pos
#print axioms evalAC_bool_embed
#print axioms algCostC_bool
#print axioms branchCirc_oracle_cost
#print axioms algCostC_atStarC
#print axioms bridgeCandidate

end BridgeCandidateShadow
