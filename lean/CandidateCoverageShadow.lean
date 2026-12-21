import SlotIIAtom

/-!
# Item 1 coverage schema (root attempt, conditional/design only)

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. This file defines ONE abstract cost-model schema capturing
every clock regime at once (per-code clocks, staged fuels via two
clock fields, subclass restriction via two predicates), proves a
conditional pump theorem under a named attainability axiom, and
proves attainability in two derivable regimes. Loop item1_07 adds
the evasion instance showing attainability is an EXTRA axiom, not
derivable from machine-grounding alone.

Axiom labelling (see loop records item1_06/07):
- A1 machine-grounding (`tmU`/`tmB`): MODELLING choice for TM grade.
- A2 ONE Qb: SPEC-derived (RUN 1607/1610).
- A3 simultaneity clocks/preds equal: SPEC-derived constraint
  (RUN 1607 conjunction, RUN 1617), dropped = phase forms.
- A4 attainability: EXTRA modelling assumption (evasion in 07).
- A5 cheap f, bounded violators, nonconstancy: SPEC parts.
-/

namespace CandidateCoverageShadow

open SlotIIAtom

/-- Unconditional query pump: `q` executed queries at any input
`x <= k`, any fuel `k + 1`, any oracle. -/
def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval_any_input (O : Nat → Bool) :
    ∀ (k q x : Nat), x ≤ k →
      ∃ y, OEvalnQ O (k + 1) (pumpCode q) x = some (y, q) := by
  intro k q
  induction q with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ, hx]
  | succ q ih =>
    intro x hx
    obtain ⟨y, hy⟩ := ih x hx
    refine ⟨Nat.pair (if O x then 1 else 0) y, ?_⟩
    simp [pumpCode, OEvalnQ, hy, hx]
    omega

theorem pump_tmCost_any_input (O : Nat → Bool) (k q x : Nat) (hx : x ≤ k) :
    tmCost O (k + 1) (pumpCode q) x = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any_input O k q x hx
  simp [tmCost, hy]

theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

theorem tmCost_zero (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O 0 c x = (0, 0) := by
  simp [tmCost, OEvalnQ]

/-! ## The general schema -/

structure SchemaSlot where
  clockU : (OCode × Nat) → Nat
  clockB : (OCode × Nat) → Nat
  predU : (OCode × Nat) → Prop
  predB : (OCode × Nat) → Prop
  oracleCostU : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  oracleCostB : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tmU : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCostU O p = tmCost (fun n => O (OCode.query, n)) (clockU p) p.1 p.2
  tmB : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCostB O p = tmCost (fun n => O (OCode.query, n)) (clockB p) p.1 p.2
  universal : ∀ p, predU p → Qb (oracleCostU (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_subU : ∃ p q, predU p ∧ predU q ∧ p ≠ q
  cost_nonconstant_subU : ∃ p q, predU p ∧ predU q
    ∧ oracleCostU (fun _ => false) p ≠ oracleCostU (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCostB O p

structure SchemaBarrier extends SchemaSlot where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    predB p ∧ Qb (oracleCostB O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    predB p
      ∧ (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- A4, the weakest-form attainability axiom: for every breaking
candidate `p` (in the B class) and every query count `q'`, some
code in the U class attains cost `(clockB p, q')` at the empty
oracle under the U evaluator. EXTRA assumption, not smuggled:
loop item1_07 exhibits a machine-grounded instance violating it. -/
def Attainable (S : SchemaSlot) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), S.predB p →
    ∃ p', S.predU p'
      ∧ S.oracleCostU (fun _ => false) p' = (S.clockB p, q')

/-- A3, simultaneity: U and B clocks/preds agree (spec constraint;
dropping it gives the phase forms V1/V2/V3). -/
def Simultaneous (S : SchemaSlot) : Prop :=
  (∀ p, S.clockU p = S.clockB p) ∧ (∀ p, S.predU p ↔ S.predB p)

/-- Conditional generalized pump: A1 + A2 + A4 + breakRel data are
jointly inconsistent, for EVERY schema instance. -/
theorem schema_pump_imp (S : SchemaBarrier)
    (hA : Attainable S.toSchemaSlot) : False := by
  obtain ⟨O, p, hpred, hbreak⟩ := S.breakRel
  obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) (S.clockB p) p.1 p.2
  have hcostB : S.oracleCostB O p = (S.clockB p, q') := by
    rw [S.tmB]; exact hq'
  obtain ⟨p', hpredU, hcostU⟩ := hA p q' hpred
  have huniv := S.universal p' hpredU
  rw [hcostU] at huniv
  rw [hcostB, huniv] at hbreak
  exact Bool.noConfusion hbreak

/-- Endpoint form: no attainable schema barrier exists. A3 is not
needed for the contradiction (attainability already smuggles the
cross-clock spectrum richness); see loop record. -/
theorem schema_no_attainable :
    ¬ ∃ S : SchemaBarrier, Attainable S.toSchemaSlot :=
  fun ⟨S, hA⟩ => schema_pump_imp S hA

/-- Simultaneous corollary: spec simultaneity A3 plus A4 is
inconsistent with breakRel data (same proof, A3 unused). -/
theorem schema_simultaneous_imp (S : SchemaBarrier)
    (_hSim : Simultaneous S.toSchemaSlot)
    (hA : Attainable S.toSchemaSlot) : False :=
  schema_pump_imp S hA

/-! ## Derivable attainability regimes -/

/-- Regime 1: one input-only clock (U=B clock depends only on the
input component), pump codes inside the U class at the same input,
clock exceeding the input. Then attainability DERIVES from
machine-grounding plus pump richness. -/
theorem attainable_of_input_clock (S : SchemaSlot)
    (hclockEq : ∀ p, S.clockU p = S.clockB p)
    (hinput : ∀ p p', p.2 = p'.2 → S.clockU p = S.clockU p')
    (hpump : ∀ (p : OCode × Nat) (q : Nat), S.predB p →
      S.predU (pumpCode q, p.2))
    (hguard : ∀ p, S.predB p → p.2 < S.clockB p) :
    Attainable S := by
  intro p q' hpred
  refine ⟨(pumpCode q', p.2), hpump p q' hpred, ?_⟩
  rw [S.tmU]
  have hclk : S.clockU (pumpCode q', p.2) = S.clockB p := by
    rw [hinput (pumpCode q', p.2) p rfl, hclockEq p]
  rw [hclk]
  obtain ⟨k, hk⟩ : ∃ k, S.clockB p = k + 1 :=
    ⟨S.clockB p - 1, by have := hguard p hpred; omega⟩
  rw [hk]
  exact pump_tmCost_any_input (fun _ => false) k q' p.2 (by
    have := hguard p hpred; omega)

/-- Regime 2: one constant clock >= 1 on both sides, pump codes at
input 0 inside the U class. Then attainability DERIVES. This is
the original simultaneous single-fuel regime. -/
theorem attainable_of_const_clock (S : SchemaSlot) (c : Nat) (hc : 1 ≤ c)
    (hU : ∀ p, S.clockU p = c) (hB : ∀ p, S.clockB p = c)
    (hpump0 : ∀ q, S.predU (pumpCode q, 0)) :
    Attainable S := by
  intro p q' _
  refine ⟨(pumpCode q', 0), hpump0 q', ?_⟩
  rw [S.tmU, hU, hB p]
  obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [hk]
  exact pump_tmCost_any_input (fun _ => false) k q' 0 (Nat.zero_le k)

/-! ## Evasion attack (loop item1_07)

Replica evaluator copied from the phase shadow so branch costs are
kernel-decidable (`OEvalnQ` itself is well-founded recursion). -/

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
  | pair cf cg ihf ihg =>
    cases b <;> simp_all [codeEqB]
  | comp cf cg ihf ihg =>
    cases b <;> simp_all [codeEqB]
  | prec cf cg ihf ihg =>
    cases b <;> simp_all [codeEqB]
  | rfind' cf ihf =>
    cases b <;> simp_all [codeEqB]

def pairEqB (p q : OCode × Nat) : Bool :=
  codeEqB p.1 q.1 && p.2 == q.2

theorem pairEqB_eq_true {p q : OCode × Nat} :
    pairEqB p q = true ↔ p = q := by
  simp [pairEqB, codeEqB_eq_true, Prod.ext_iff]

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

/-- The branching code: queries `m` at each `rfind'` step. -/
def branchCode : OCode := .rfind' (.comp .query .right)

def branchPair : OCode × Nat := (branchCode, 0)

theorem branch_empty_cost :
    tmCost (fun _ => false) 7 branchCode 0 = (7, 1) := by
  rw [← costB_eq_tmCost]
  decide

theorem branch_oracle_cost :
    tmCost (fun n => n == 0 || n == 1) 7 branchCode 0 = (7, 3) := by
  rw [← costB_eq_tmCost]
  simp [costB, evalB, branchCode, codeSize]
  decide

theorem pairEqB_branchPair : pairEqB branchPair branchPair = true := by
  simp [pairEqB, branchPair, branchCode, codeEqB]

/-- TOY singling clock: 7 at the branching pair, 8 elsewhere. -/
def clockSing (p : OCode × Nat) : Nat :=
  if pairEqB p branchPair then 7 else 8

theorem clockSing_branchPair : clockSing branchPair = 7 := by
  simp [clockSing, pairEqB_branchPair]

theorem clockSing_of_ne {p : OCode × Nat} (hp : p ≠ branchPair) :
    clockSing p = 8 := by
  have hb : pairEqB p branchPair = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hp (pairEqB_eq_true.mp h)
  simp [clockSing, hb]

def engQb73 : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (7, 3) then false else true

theorem engQb73_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h7 : c ≠ (7, 3)) :
    engQb73 c = true := by
  simp [engQb73, h1, h7]

def algCostEv : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At (OCode.query, 0) == 2 && pairEqB p branchPair then (7, 3)
    else tmCost (fun n => At (OCode.query, n) = 1) (clockSing p) p.1 p.2

/-- TOY evasion base schema slot: simultaneous clocks/preds, ONE
Qb, machine-computed costs, stipulated singling clock. -/
def evasionBase : SchemaSlot where
  clockU := clockSing
  clockB := clockSing
  predU := fun _ => True
  predB := fun _ => True
  oracleCostU := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockSing p) p.1 p.2
  oracleCostB := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockSing p) p.1 p.2
  algCost := algCostEv
  Qb := engQb73
  f := (1, 0)
  tmU := fun _ _ => rfl
  tmB := fun _ _ => rfl
  universal := by
    intro p _
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockSing p) p.1 p.2
    show engQb73 (tmCost (fun _ => false) (clockSing p) p.1 p.2) = true
    rw [hq]
    by_cases hb : pairEqB p branchPair = true
    · have hp : p = branchPair := pairEqB_eq_true.mp hb
      subst hp
      rw [clockSing_branchPair] at hq
      have hq1 : q = 1 := by
        have h := hq.symm.trans branch_empty_cost
        simp at h
        exact h
      simp [engQb73, hq1]
    · have hb' : pairEqB p branchPair = false := by
        rw [Bool.eq_false_iff]; exact hb
      have h8 : clockSing p = 8 := by simp [clockSing, hb']
      apply engQb73_true_of_ne
      · intro hcon
        have h1 := congrArg Prod.fst hcon
        simp [h8] at h1
      · intro hcon
        have h1 := congrArg Prod.fst hcon
        simp [h8] at h1
  hf_notQ := by simp [engQb73]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨branchPair, (.zero, 0), trivial, trivial,
    by simp [branchPair, branchCode]⟩
  cost_nonconstant_subU := by
    refine ⟨branchPair, (.zero, 0), trivial, trivial, ?_⟩
    have h2 : clockSing (OCode.zero, 0) = 8 := by
      apply clockSing_of_ne
      simp [branchPair, branchCode]
    show tmCost (fun _ => false) (clockSing branchPair) branchCode 0
      ≠ tmCost (fun _ => false) (clockSing (OCode.zero, 0)) OCode.zero 0
    rw [clockSing_branchPair, h2, branch_empty_cost]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostEv (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostEv
    have hcond : ((fun a => if O a then (1 : Int) else 0) (OCode.query, 0) == 2
        && pairEqB p branchPair) = false := by
      cases hO : O (OCode.query, 0) <;> simp [hO]
    rw [if_neg (by simp [hcond] : ¬ ((fun a => if O a then (1 : Int) else 0)
      (OCode.query, 0) == 2 && pairEqB p branchPair) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]

/-- TOY evasion barrier: a SchemaBarrier instance. Simultaneous
(A3 holds), machine-grounded (A1), ONE Qb (A2), cheap f, bounded;
costs machine-computed. It evades A4 only. -/
def evasionBarrier : SchemaBarrier where
  toSchemaSlot := evasionBase
  breakRel := by
    refine ⟨fun a => a.2 == 0 || a.2 == 1, branchPair, trivial, ?_⟩
    show engQb73 (tmCost (fun n => n == 0 || n == 1) (clockSing branchPair)
      branchCode 0) = false
    rw [clockSing_branchPair, branch_oracle_cost]
    simp [engQb73]
  breakAlg := by
    refine ⟨fun a => if pairEqB a (OCode.query, 0) then 2 else 0,
      branchPair, trivial, ?_, ?_⟩
    · intro a ha
      by_cases h : pairEqB a (OCode.query, 0) = true
      · have h2 : (if pairEqB a (OCode.query, 0) then (2 : Int) else 0) = 2 := by
          simp [h]
        have ha' : (if pairEqB a (OCode.query, 0) then (2 : Int) else 0) = 0
            ∨ (if pairEqB a (OCode.query, 0) then (2 : Int) else 0) = 1 := ha
        rw [h2] at ha'
        omega
      · have hb : pairEqB a (OCode.query, 0) = false := by
          rw [Bool.eq_false_iff]; exact h
        simp [hb]
    · show engQb73 (algCostEv
        (fun a => if pairEqB a (OCode.query, 0) then 2 else 0)
        branchPair) = false
      have hAt : (fun a => if pairEqB a (OCode.query, 0) then (2 : Int) else 0)
          (OCode.query, 0) = 2 := by
        simp [pairEqB, codeEqB]
      simp [algCostEv, hAt, pairEqB_branchPair, engQb73]
  boundedViolators := by
    refine ⟨11, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h7 : c = (7, 3)
      · subst h7; simp [bits, actions] at hc
      · exact engQb73_true_of_ne h1 h7

/-- The evasion instance is simultaneous (A3 holds). -/
theorem evasion_simultaneous : Simultaneous evasionBase :=
  ⟨fun _ => rfl, fun _ => Iff.rfl⟩

/-- A4 is independent: the evasion instance is NOT attainable.
At clock 7 the only U code is branchPair itself, whose empty
cost is (7,1), never (7,3). -/
theorem evasion_not_attainable : ¬ Attainable evasionBase := by
  intro hA
  obtain ⟨p', _hp', hcost⟩ := hA branchPair 3 trivial
  have hcost0 : evasionBase.oracleCostU (fun _ => false) p' = (7, 3) := hcost
  obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockSing p') p'.1 p'.2
  have hU : evasionBase.oracleCostU (fun _ => false) p' = (clockSing p', q) := hq
  rw [hU] at hcost0
  have h7 : clockSing p' = 7 := congrArg Prod.fst hcost0
  have hp'eq : p' = branchPair := by
    by_contra hne
    rw [clockSing_of_ne hne] at h7
    simp at h7
  subst hp'eq
  rw [clockSing_branchPair] at hcost0
  rw [clockSing_branchPair] at hq
  have hq1 : q = 1 := by
    have h := hq.symm.trans branch_empty_cost
    simp at h
    exact h
  rw [hq1] at hcost0
  simp at hcost0

#print axioms pump_tmCost_any_input
#print axioms schema_pump_imp
#print axioms schema_no_attainable
#print axioms attainable_of_input_clock
#print axioms attainable_of_const_clock
#print axioms evasionBarrier
#print axioms evasion_simultaneous
#print axioms evasion_not_attainable

end CandidateCoverageShadow
