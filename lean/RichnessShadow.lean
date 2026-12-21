import SlotIIAtom

/-!
# Richness shadow: the generic padded-pump richness condition (item richness)

Question: what is the weakest clean condition R on a clock
`κ : OCode × Nat → Nat` such that attainability (A4) is DERIVABLE
for every κ satisfying R, with the pump-closure hypotheses of
`CandidateCoverageShadow.attainable_of_input_clock` /
`attainable_of_const_clock` eliminated or reduced to explicit
proved code-padding lemmas? No filler existence is claimed, no
P vs NP claim, no circuit lower bound.

Answer (this file): the padded-pump richness condition

  RichPad κ := ∀ p q', 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

at clock grade, and its schema analogue RichSchema (which adds
explicit `predU` membership of the padded pump codes, the honest
residue of pump closure). `padPair` is pair-with-zero padding,
proved cost-preserving in `CandidateAttainShadow` (item1_13) and
replayed here. SaturationShadow arrived at the unpadded form
(k = 0) independently (`attainableBreaking_of_pump_rich`); this
file weakens it to the padded family, proves the schema endpoint
(spec axioms + R implies the schema barrier is empty), checks
each named class against R, and proves sharpness: the
singling-clock evasion of `CandidateCoverageShadow` satisfies
A1+A2+A3+A5 (it is a SchemaBarrier and simultaneous) while
violating both RichPad (clock grade) and RichSchema, so R is not
implied by the spec axioms. Monotonicity and dependence form
alone are tested and refuted as sufficient (clockNat is
input-monotone and size-monotone but fails RichPad; the size
clock is size-only and fails RichPad).

Machinery replayed with attribution: codeSize, codeEqB, pumpCode,
evalB/costB replica and branch costs from CandidateCoverageShadow;
padPair lemmas and schema_pump_imp' from CandidateAttainShadow;
clock-grade vocabulary (EmptyAttainsAt, OracleAttainsAt,
AttainableBreakingClock) and the k = 0 pump theorems from
SaturationShadow. Sister files are read only; nothing here edits
SlotIIAtom, CandidateCoverageShadow, CandidateAttainShadow,
SaturationShadow, CandidateInventShadow or
ConsumedCandidateShadow. This file stands alone against
SlotIIAtom. No `native_decide` is used; every theorem is kernel
(standard trio where the OEvalnQ equation lemmas intrude).
-/

namespace RichnessShadow

open SlotIIAtom

/-! ## Replay block 1: codeSize, codeEqB, pairEqB
(CandidateCoverageShadow, attribution) -/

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

def pairEqB (p q : OCode × Nat) : Bool :=
  codeEqB p.1 q.1 && p.2 == q.2

theorem pairEqB_eq_true {p q : OCode × Nat} :
    pairEqB p q = true ↔ p = q := by
  simp [pairEqB, codeEqB_eq_true, Prod.ext_iff]

/-! ## Replay block 2: pump codes (CandidateCoverageShadow) -/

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

/-- Top-level fuel guard (CandidateAttainShadow, attribution). -/
theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

/-! ## Replay block 3: pair-with-zero padding
(CandidateAttainShadow item1_13, attribution; proved there,
replayed here so the padding lemmas are in this file). -/

theorem tmCost_pair_zero (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    tmCost O F (.pair c .zero) x = tmCost O F c x := by
  cases F with
  | zero => simp [tmCost, OEvalnQ]
  | succ k =>
    by_cases hx : x ≤ k
    · cases h : OEvalnQ O (k + 1) c x with
      | none => simp [tmCost, OEvalnQ, hx, h]
      | some r =>
        obtain ⟨y, q⟩ := r
        simp [tmCost, OEvalnQ, hx, h]
    · have hg := tmCost_guard (O := O) (k := k) (c := c) (x := x) (by omega)
      rw [hg]
      simp [tmCost, OEvalnQ, hx]

def padPair : OCode → Nat → OCode
  | c, 0 => c
  | c, k + 1 => .pair (padPair c k) .zero

theorem padPair_size (c : OCode) :
    ∀ k, codeSize (padPair c k) = codeSize c + 2 * k := by
  intro k
  induction k with
  | zero => simp [padPair]
  | succ k ih =>
    simp [padPair, codeSize, ih]
    omega

theorem padPair_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    ∀ k, tmCost O F (padPair c k) x = tmCost O F c x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show tmCost O F (.pair (padPair c k) .zero) x = _
    rw [tmCost_pair_zero, ih]

theorem codeSize_pumpCode : ∀ q', codeSize (pumpCode q') = 2 * q' + 1 := by
  intro q'
  induction q' with
  | zero => rfl
  | succ q' ih =>
    show codeSize (.pair .query (pumpCode q')) = _
    simp [codeSize, ih]
    omega

/-- Padded pumps still execute exactly `q'` queries at any input
below the fuel guard, at every fuel above the input. This is the
explicit code-padding lemma the richness condition rests on;
no pump-closure hypothesis remains at clock grade. -/
theorem padPump_tmCost (O : Nat → Bool) (K q' k x : Nat)
    (hK : 1 ≤ K) (hx : x < K) :
    tmCost O K (padPair (pumpCode q') k) x = (K, q') := by
  rw [padPair_tmCost]
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any_input O k0 q' x (by omega)

/-! ## Replay block 4: evalB/costB replica evaluator
(CandidateCoverageShadow, attribution; makes the branch costs
below kernel-decidable, since OEvalnQ is well-founded recursion). -/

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

/-! ## Schema copy (CandidateCoverageShadow, attribution) -/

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

def Attainable (S : SchemaSlot) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), S.predB p →
    ∃ p', S.predU p'
      ∧ S.oracleCostU (fun _ => false) p' = (S.clockB p, q')

/-- Breaking-grade attainability A4' (CandidateAttainShadow
class 2, attribution): only oracle-attained query counts at a
breaking candidate need an empty-oracle witness. The pump uses
only this form. -/
def AttainableBreaking (S : SchemaSlot) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), S.predB p →
    (∃ O, S.oracleCostB O p = (S.clockB p, q')) →
    ∃ p', S.predU p'
      ∧ S.oracleCostU (fun _ => false) p' = (S.clockB p, q')

theorem schema_pump_imp' (S : SchemaBarrier)
    (hA : AttainableBreaking S.toSchemaSlot) : False := by
  obtain ⟨O, p, hpred, hbreak⟩ := S.breakRel
  obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) (S.clockB p) p.1 p.2
  have hcostB : S.oracleCostB O p = (S.clockB p, q') := by
    rw [S.tmB]; exact hq'
  obtain ⟨p', hpredU, hcostU⟩ := hA p q' hpred ⟨O, hcostB⟩
  have huniv := S.universal p' hpredU
  rw [hcostU] at huniv
  rw [hcostB, huniv] at hbreak
  exact Bool.noConfusion hbreak

theorem attainable_to_breaking (S : SchemaSlot) (hA : Attainable S) :
    AttainableBreaking S :=
  fun p q' hp _ => hA p q' hp

def Simultaneous (S : SchemaSlot) : Prop :=
  (∀ p, S.clockU p = S.clockB p) ∧ (∀ p, S.predU p ↔ S.predB p)

/-! ## Clock-grade vocabulary (SaturationShadow, attribution) -/

def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

/-! ## The richness condition R

Candidates tested (record loop_richness_01):
- R1 unpadded pump (SaturationShadow k = 0 form): sufficient,
  but strictly stronger than needed.
- R2 padded pump (this file): weakest pump-form condition.
  The padding `k` ranges over the proved cost-preserving
  family padPair, so no other code family is assumed.
- R3 dependence form / monotonicity alone: REFUTED below
  (clockSizeId is size-only and fails R and attainability;
  clockNat is monotone in both arguments and fails R).
  Input-only dependence suffices only with the witness-input
  clause (the `attainable_of_input_clock_witness` hypothesis
  of CandidateAttainShadow class 2), which is exactly R
  restricted to input clocks (proved below).
- The absolute weakest condition implying attainability is
  attainability itself (full empty attainment at every clock
  in range); R is the weakest condition of PUMP FORM, i.e.,
  using only the proved padPair/pumpCode family. That is the
  sense of "weakest clean" claimed here, and no stronger
  claim is made. -/

/-- R1: unpadded pump richness (SaturationShadow form). -/
def RichPump (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ x, x < κ p ∧ κ (pumpCode q', x) = κ p

/-- R2: padded-pump richness. THE condition R of this room. -/
def RichPad (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

theorem richPump_implies_richPad {κ : OCode × Nat → Nat}
    (h : RichPump κ) : RichPad κ := by
  intro p q' hp
  obtain ⟨x, hx1, hx2⟩ := h p q' hp
  exact ⟨0, x, hx1, hx2⟩

/-- (i), full clock-grade attainability from R: every clock
value in range and every query count is empty-attained. -/
theorem fullAttains_of_richPad {κ : OCode × Nat → Nat} (hR : RichPad κ)
    (p : OCode × Nat) (q' : Nat) (hp : 1 ≤ κ p) :
    EmptyAttainsAt κ (κ p) q' := by
  obtain ⟨k, x, hx1, hx2⟩ := hR p q' hp
  exact ⟨padPair (pumpCode q') k, x, hx2,
    padPump_tmCost (fun _ => false) (κ p) q' k x hp hx1⟩

/-- (i), breaking-grade attainability from R, for every clock.
The clock-0 case is unconditional: at fuel 0 every tmCost is
(0,0), so the oracle-attained count is 0 and the same pair
attains it empty. No pump-closure hypothesis appears. -/
theorem attainableBreakingClock_of_richPad {κ : OCode × Nat → Nat}
    (hR : RichPad κ) : AttainableBreakingClock κ := by
  intro K q' hor
  obtain ⟨c, x, O, hκ, hcost⟩ := hor
  by_cases hK : K = 0
  · subst hK
    rw [tmCost_zero] at hcost
    have hq0 : q' = 0 := by
      have h := congrArg Prod.snd hcost
      simpa using h.symm
    exact ⟨c, x, hκ, by rw [tmCost_zero, hq0]⟩
  · have hK1 : 1 ≤ K := by omega
    have hp1 : 1 ≤ κ (c, x) := by rw [hκ]; exact hK1
    obtain ⟨k, x', hx1, hx2⟩ := hR (c, x) q' hp1
    have hx1' : x' < K := by rw [← hκ]; exact hx1
    have hx2' : κ (padPair (pumpCode q') k, x') = K := hx2.trans hκ
    exact ⟨padPair (pumpCode q') k, x', hx2',
      padPump_tmCost (fun _ => false) K q' k x' hK1 hx1'⟩

/-! ## Schema-grade richness and the endpoint -/

/-- R at schema grade. The `predU` clause is the honest residue
of pump closure: it is part of R, stated once here, instead of
being re-assumed per regime. For predU = True classes (every
named toy class) it is discharged (see the iff below). -/
def RichSchema (S : SchemaSlot) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), S.predB p →
    ∃ k x, x < S.clockB p ∧ S.clockU (padPair (pumpCode q') k, x) = S.clockB p
      ∧ S.predU (padPair (pumpCode q') k, x)

/-- (i), schema grade: R derives full attainability A4. -/
theorem attainable_of_richSchema (S : SchemaSlot) (hR : RichSchema S) :
    Attainable S := by
  intro p q' hpred
  obtain ⟨k, x, hxlt, hclk, hpredU⟩ := hR p q' hpred
  refine ⟨(padPair (pumpCode q') k, x), hpredU, ?_⟩
  rw [S.tmU, hclk]
  exact padPump_tmCost (fun _ => false) (S.clockB p) q' k x (by omega) hxlt

/-- Endpoint: spec axioms (any SchemaBarrier: A1 tmU/tmB fields,
A2 one Qb, A5 cheap/bounded/nonconstant fields, plus the three
barrier witness fields) together with R are inconsistent; the
schema barrier is empty under R. A3 is not needed here, as in
item1_06. -/
theorem schema_barrier_empty_of_rich :
    ¬ ∃ S : SchemaBarrier, RichSchema S.toSchemaSlot :=
  fun ⟨S, hR⟩ =>
    schema_pump_imp' S
      (attainable_to_breaking _ (attainable_of_richSchema _ hR))

/-- At predU/predB = True classes, schema-grade R is exactly
clock-grade R for the common clock (with clockU = clockB = κ). -/
theorem richSchema_iff_richPad (S : SchemaSlot) (κ : OCode × Nat → Nat)
    (hU : ∀ p, S.clockU p = κ p) (hB : ∀ p, S.clockB p = κ p)
    (hpU : ∀ p, S.predU p) (hpB : ∀ p, S.predB p)
    (hpos : ∀ p, 1 ≤ κ p) :
    RichSchema S ↔ RichPad κ := by
  constructor
  · intro hR p q' _
    obtain ⟨k, x, hx1, hx2, _⟩ := hR p q' (hpB p)
    refine ⟨k, x, ?_, ?_⟩
    · rw [hB p] at hx1; exact hx1
    · rw [← hU (padPair (pumpCode q') k, x), hx2, hB p]
  · intro hR p q' _
    obtain ⟨k, x, hx1, hx2⟩ := hR p q' (hpos p)
    exact ⟨k, x, by rw [hB p]; exact hx1, by rw [hU, hx2, hB p], hpU _⟩

/-! ## (ii), which named classes satisfy R (kernel) -/

def clockConst (c0 : Nat) : OCode × Nat → Nat := fun _ => c0

theorem richPad_const {c0 : Nat} (hc : 1 ≤ c0) : RichPad (clockConst c0) := by
  intro p q' _
  exact ⟨0, 0, by simp [clockConst]; omega, rfl⟩

def clockInputPlus2 : OCode × Nat → Nat := fun p => p.2 + 2

theorem richPad_inputPlus2 : RichPad clockInputPlus2 := by
  intro p q' _
  exact ⟨0, p.2, by simp [clockInputPlus2], rfl⟩

/-- Input-only clocks satisfy R iff the witness-input condition
holds (the clock half of
`CandidateAttainShadow.attainable_of_input_clock_witness`);
constant and x+2 above are the two standard witnesses. -/
theorem richPad_of_input_witness (B : Nat → Nat)
    (hw : ∀ p : OCode × Nat, ∃ x, x < B p.2 ∧ B x = B p.2) :
    RichPad (fun p => B p.2) := by
  intro p q' _
  obtain ⟨x, hx1, hx2⟩ := hw p
  exact ⟨0, x, hx1, hx2⟩

/-- Schema corollaries: the old per-regime pump-closure
hypotheses of CandidateCoverageShadow, restated as the single
R clause. Constant clock: closure only at input 0, only for
padded pumps. -/
theorem richSchema_of_const (S : SchemaSlot) (c : Nat) (hc : 1 ≤ c)
    (hU : ∀ p, S.clockU p = c) (hB : ∀ p, S.clockB p = c)
    (hpump0 : ∀ k q', S.predU (padPair (pumpCode q') k, 0)) :
    RichSchema S := by
  intro p q' _
  exact ⟨0, 0, by rw [hB p]; omega, by simp [hU, hB], hpump0 0 q'⟩

/-- Input clocks at schema grade, witness form (no same-input
restriction, as in CandidateAttainShadow class 2). -/
theorem richSchema_of_input_witness (S : SchemaSlot) (B : Nat → Nat)
    (hU : ∀ p, S.clockU p = B p.2) (hB : ∀ p, S.clockB p = B p.2)
    (hw : ∀ (p : OCode × Nat) (q' : Nat), ∃ k x,
      x < B p.2 ∧ B x = B p.2 ∧ S.predU (padPair (pumpCode q') k, x)) :
    RichSchema S := by
  intro p q' hpred
  obtain ⟨k, x, hx1, hx2, hx3⟩ := hw p q'
  exact ⟨k, x, by rw [hB p]; exact hx1, by rw [hU, hx2, hB p], hx3⟩

/-- R3 test 1: the size clock (dependence on code size only)
fails R. At p = (.zero, 0) the clock is 1, but every padded
pump for q' = 1 has size at least 3. Hence dependence form
alone (size-only) does not imply R, and by
`attainableBreakingClock_of_richPad` contrapositive direction
checked against SaturationShadow's gaps, size-only clocks are
not attainable in general (their size4 clockPow/clockSqSize
gaps are the concrete attainability failures). -/
def clockSizeId : OCode × Nat → Nat := fun p => codeSize p.1

theorem not_richPad_clockSizeId : ¬ RichPad clockSizeId := by
  intro hR
  obtain ⟨k, _x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockSizeId, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) = 1 := hκ
  rw [padPair_size, codeSize_pumpCode] at hκ1
  omega

/-- R3 test 2: the natural combined clock size+input+1 is
monotone in the input (and in code size), yet fails R: at
p = (.zero, 0) the clock is 2, but a padded pump for q' = 5
already has size 11. Monotonicity does not imply R.
SaturationShadow proved the stronger attainability failure
`clockNat_not_attainable` (gap (5,4)); that proof is cited,
not reproved here. -/
def clockNat : OCode × Nat → Nat := fun p => codeSize p.1 + p.2 + 1

theorem clockNat_input_mono {c : OCode} {x y : Nat} (h : x ≤ y) :
    clockNat (c, x) ≤ clockNat (c, y) := by
  simp only [clockNat]; omega

theorem not_richPad_clockNat : ¬ RichPad clockNat := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 5 (by simp [clockNat, codeSize])
  have hκ2 : codeSize (padPair (pumpCode 5) k) + x + 1 = 2 := hκ
  rw [padPair_size, codeSize_pumpCode] at hκ2
  omega

/-- R3 test 3: the exponential size clock 2^size (SaturationShadow
1b gap class) fails R at clock value 2, since padded pumps for
q' = 1 have size at least 3, hence clock at least 8. -/
def clockPow : OCode × Nat → Nat := fun p => 2 ^ codeSize p.1

theorem not_richPad_clockPow : ¬ RichPad clockPow := by
  intro hR
  obtain ⟨k, _x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockPow, codeSize])
  have hκ2 : 2 ^ codeSize (padPair (pumpCode 1) k) = 2 := hκ
  have hsize : codeSize (padPair (pumpCode 1) k) = 3 + 2 * k := by
    rw [padPair_size, codeSize_pumpCode]
  have h8 : (2 : Nat) ^ 3 ≤ 2 ^ codeSize (padPair (pumpCode 1) k) := by
    rw [hsize]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  norm_num at h8
  omega

/-! ## (iii), sharpness: the singling-clock evasion violates R

Replay of the CandidateCoverageShadow evasion instance
(branches decided via costB above), attribution. The clock
singles out branchPair at value 7 (8 elsewhere), separating
every padded pump code from the breaking clock value. -/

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

theorem evasion_simultaneous : Simultaneous evasionBase :=
  ⟨fun _ => rfl, fun _ => Iff.rfl⟩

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

/-- Every padded pump for q' = 3 is a pair-headed code, hence
never the rfind'-headed branch code. Padding cannot reach the
singled-out clock value. -/
theorem padPair_pump3_ne_branch (k : Nat) :
    padPair (pumpCode 3) k ≠ branchCode := by
  cases k with
  | zero => decide
  | succ k =>
    show padPair (pumpCode 3) (k + 1) ≠ branchCode
    simp only [padPair, branchCode]
    intro h
    simp at h

/-- Sharpness at clock grade: the singling clock violates R.
At branchPair (clock 7) and q' = 3, a padded pump at clock 7
would have to BE branchPair, but padded pumps are pair-headed. -/
theorem evasion_not_richPad : ¬ RichPad clockSing := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR branchPair 3 (by simp [clockSing_branchPair])
  rw [clockSing_branchPair] at hκ
  have hpair : (padPair (pumpCode 3) k, x) = branchPair := by
    by_contra hne
    rw [clockSing_of_ne hne] at hκ
    simp at hκ
  have hcode : padPair (pumpCode 3) k = branchCode :=
    congrArg Prod.fst hpair
  exact padPair_pump3_ne_branch k hcode

/-- Sharpness at schema grade: the evasion base violates
schema-grade R (else attainability would derive). -/
theorem evasion_not_richSchema : ¬ RichSchema evasionBase :=
  fun hR => evasion_not_attainable (attainable_of_richSchema _ hR)

/-- Endpoint package: R is independent of the spec axioms.
There is a SchemaBarrier (A1 machine-grounding fields, A2 one
Qb, A5 cheap/bounded/nonconstant fields, plus breakRel,
breakAlg, boundedViolators) that is simultaneous (A3) and
violates R and attainability; and no SchemaBarrier satisfies
R (`schema_barrier_empty_of_rich`). Hence spec axioms + R
implies the schema barrier empty, and R is not derivable from
the spec axioms alone. Per-class status of R: DERIVED for
constant clocks and witness input clocks (kernel corollaries
above, predU=True cases via the iff); EXTRA (simply false) for
the singling clock, size clock, natural clock and exponential
size clock above, and for the combined clocks of
SaturationShadow (cited there, not reproved). -/
theorem rich_independent_of_spec :
    ∃ S : SchemaBarrier, Simultaneous S.toSchemaSlot
      ∧ ¬ RichSchema S.toSchemaSlot ∧ ¬ Attainable S.toSchemaSlot :=
  ⟨evasionBarrier, evasion_simultaneous, evasion_not_richSchema,
    evasion_not_attainable⟩

#print axioms padPump_tmCost
#print axioms richPump_implies_richPad
#print axioms fullAttains_of_richPad
#print axioms attainableBreakingClock_of_richPad
#print axioms attainable_of_richSchema
#print axioms schema_barrier_empty_of_rich
#print axioms richSchema_iff_richPad
#print axioms richPad_const
#print axioms richPad_inputPlus2
#print axioms richPad_of_input_witness
#print axioms not_richPad_clockSizeId
#print axioms not_richPad_clockNat
#print axioms not_richPad_clockPow
#print axioms evasionBarrier
#print axioms evasion_not_attainable
#print axioms evasion_not_richPad
#print axioms evasion_not_richSchema
#print axioms rich_independent_of_spec

end RichnessShadow
