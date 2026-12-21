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

#print axioms pump_tmCost_any_input
#print axioms schema_pump_imp
#print axioms schema_no_attainable
#print axioms attainable_of_input_clock
#print axioms attainable_of_const_clock

end CandidateCoverageShadow
