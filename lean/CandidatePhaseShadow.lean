import SlotIIAtom

/-!
# Item 1 phase-shift shadow (SPEC-CHANGE forms, design/shadow only)

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. The simultaneous single-fuel form is governed by
`CandidateShadow.no_tmBarrierSlot` (unchanged, not relitigated).
The variants here split simultaneity in three named ways and are
SPEC-CHANGES relative to RUN 1607/1617 wherever staging is used:

* V1 per-code clock: `clock p` replaces the single global fuel.
* V2 staged fuels: universal at `fuel0`, breakRel at `fuel1`.
* V3 clocked subclass: global fuel, quantification restricted
  to a subclass predicate (pump codes may fall outside it).

Inhabitants below are TOY machines: `oracleCost` is always
`tmCost` at the variant clock (machine-computed), while `Qb` and
the V1 clock are stipulated finite objects, labelled as such.
Spectrum computations run over a structural replica evaluator
`evalB` (budget recursion, kernel-reducible) proved equal to
`OEvalnQ` at sufficient budget, so `decide` stays kernel grade.
-/

namespace CandidatePhaseShadow

open SlotIIAtom

/-- Code size (number of constructors). -/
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

/-- Structural equality on codes (`OCode` has no `DecidableEq`). -/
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

instance : DecidableEq OCode := fun a b =>
  if h : codeEqB a b = true then Decidable.isTrue (codeEqB_eq_true.mp h)
  else Decidable.isFalse (fun heq => h (codeEqB_eq_true.mpr heq))

def pairEqB (p q : OCode × Nat) : Bool :=
  codeEqB p.1 q.1 && p.2 == q.2

theorem pairEqB_eq_true {p q : OCode × Nat} :
    pairEqB p q = true ↔ p = q := by
  simp [pairEqB, codeEqB_eq_true, Prod.ext_iff]

/-- Unconditional query pump: `q` executed queries on input 0,
at any fuel `>= 1`, under any oracle (count is oracle-independent). -/
def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval_any (O : Nat → Bool) :
    ∀ (k n : Nat), ∃ y, OEvalnQ O (k + 1) (pumpCode n) 0 = some (y, n) := by
  intro k n
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ]
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨Nat.pair (if O 0 then 1 else 0) y, ?_⟩
    simp [pumpCode, OEvalnQ, hy]
    omega

theorem pump_tmCost_any (O : Nat → Bool) (k q : Nat) :
    tmCost O (k + 1) (pumpCode q) 0 = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any O k q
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

/-! ## Structural replica evaluator (budget recursion)

`evalB O B F c x` mirrors `OEvalnQ O F c x` clause by clause, but
every recursive call decreases the budget `B` (pair/comp subcalls
keep fuel `F`; prec/rfind recursion passes `F - 1`). Hence `evalB`
is structural on `B` and kernel `decide` can evaluate it, unlike
the well-founded `OEvalnQ`. -/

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

/-- Replica cost at sufficient budget. -/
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

/-- Finite false-set property used by every toy below. -/
def engQb : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (7, 3) then false else true

theorem engQb_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h7 : c ≠ (7, 3)) :
    engQb c = true := by
  simp [engQb, h1, h7]

/-! ## Finite spectrum experiment: codes by exact size -/

def exactOf (prev : List (List OCode)) (i : Nat) : List OCode :=
  prev.getD i []

/-- Codes of exact size `m + 2` from codes of smaller exact sizes
(index `i - 1` holds exact size `i`). -/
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

/-- Spectrum at per-code clock `size + input + 1 = B`, over the
generated table `codesUpTo (B - 1)` (completeness of the table as
ALL codes of size `<= B - 1` is a named UNKNOWN; see loop record),
costs computed by the replica `costB` (= `tmCost` by `costB_eq_tmCost`). -/
def spectrumCosts (O : Nat → Bool) (B : Nat) : List Cost :=
  (codesUpTo (B - 1)).flatMap fun c =>
    if codeSize c ≤ B - 1 then
      [costB O B c (B - 1 - codeSize c)]
    else []

/-! ## V1: per-code clock -/

structure ClockSlotV1 where
  clock : (OCode × Nat) → Nat
  oracleCost : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCost O p = tmCost (fun n => O (OCode.query, n)) (clock p) p.1 p.2
  universal : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCost O p

structure ClockBarrierV1 extends ClockSlotV1 where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- V1 conditional pump: impossibility returns exactly under the
extra hypothesis that the clock is constant (value `>= 1`) on the
pump family and on the breaking code. -/
theorem v1_pump_imp (C : ClockBarrierV1) (O : (OCode × Nat) → Bool)
    (p : OCode × Nat) (hbreak : C.Qb (C.oracleCost O p) = false)
    (hconst : ∀ q, C.clock (pumpCode q, 0) = C.clock p)
    (hpos : 1 ≤ C.clock p) : False := by
  obtain ⟨k, hk⟩ : ∃ k, C.clock p = k + 1 := ⟨C.clock p - 1, by omega⟩
  obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) (C.clock p) p.1 p.2
  have hcost : C.oracleCost O p = (C.clock p, q') := by
    rw [C.tm_consistent]; exact hq'
  have huniv := C.universal (pumpCode q', 0)
  have hemp : C.oracleCost (fun _ => false) (pumpCode q', 0) = (C.clock p, q') := by
    rw [C.tm_consistent, hconst q', hk]
    exact pump_tmCost_any (fun _ => false) k q'
  rw [hemp] at huniv
  rw [hcost, huniv] at hbreak
  exact Bool.noConfusion hbreak

/-- V1 zero-clock conditional: clock identically 0 kills
`cost_nonconstant`, as in the simultaneous form. -/
theorem v1_zero_imp (C : ClockBarrierV1) (hz : ∀ p, C.clock p = 0) : False := by
  obtain ⟨p, q, hpq⟩ := C.cost_nonconstant
  apply hpq
  have hp : C.oracleCost (fun _ => false) p = (0, 0) := by
    rw [C.tm_consistent, hz p]; exact tmCost_zero _ _ _
  have hq : C.oracleCost (fun _ => false) q = (0, 0) := by
    rw [C.tm_consistent, hz q]; exact tmCost_zero _ _ _
  rw [hp, hq]

/-- The branching seed code for C6: one query per `rfind'` step,
stopping when the queried value is `false`. Empty oracle: 1 query.
Oracle true at 0 and 1, false at 2: 3 queries. -/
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

/-- TOY engineered V1 clock: the natural clock `size + input + 1`,
except the branching pair is singled out at clock 7 and every other
pair whose natural clock would be 7 is bumped to 8. This makes the
universal field provable by construction; the natural clock itself
is the spectrum experiment below. -/
def clockEng (p : OCode × Nat) : Nat :=
  if pairEqB p branchPair then 7
  else if codeSize p.1 + p.2 + 1 = 7 then 8
  else codeSize p.1 + p.2 + 1

theorem clockEng_branchPair : clockEng branchPair = 7 := by
  simp [clockEng, pairEqB_branchPair]

theorem clockEng_ne_five_of_ne {p : OCode × Nat} (hp : p ≠ branchPair) :
    clockEng p ≠ 7 := by
  have hb : pairEqB p branchPair = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hp (pairEqB_eq_true.mp h)
  simp [clockEng, hb]
  split <;> omega

theorem clockEng_ge_two_of_ne {p : OCode × Nat} (hp : p ≠ branchPair) :
    2 ≤ clockEng p := by
  have hb : pairEqB p branchPair = false := by
    rw [Bool.eq_false_iff]
    intro h
    exact hp (pairEqB_eq_true.mp h)
  have hpos := codeSize_pos p.1
  simp [clockEng, hb]
  split <;> omega

def algCostEng (clock : (OCode × Nat) → Nat) :
    ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At (OCode.query, 0) == 2 && pairEqB p branchPair then (7, 3)
    else tmCost (fun n => At (OCode.query, n) = 1) (clock p) p.1 p.2

/-- TOY V1 inhabitant (machine-computed costs, stipulated clock and
`Qb`): all `ClockBarrierV1` fields, kernel-checked. NOT a filler. -/
def engineeredClockBarrierV1 : ClockBarrierV1 where
  clock := clockEng
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockEng p) p.1 p.2
  algCost := algCostEng clockEng
  Qb := engQb
  f := (1, 0)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockEng p) p.1 p.2
    show engQb (tmCost (fun _ => false) (clockEng p) p.1 p.2) = true
    rw [hq]
    by_cases hp : p = branchPair
    · subst hp
      rw [clockEng_branchPair] at hq
      have hq1 : q = 1 := by
        have h := hq.symm.trans branch_empty_cost
        simp at h
        exact h
      simp [engQb, hq1]
    · apply engQb_true_of_ne
      · intro hcon
        have h1 := congrArg Prod.fst hcon
        simp at h1
        have h2 := clockEng_ge_two_of_ne hp
        omega
      · intro hcon
        have h1 := congrArg Prod.fst hcon
        simp at h1
        exact clockEng_ne_five_of_ne hp h1
  hf_notQ := by simp [engQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨branchPair, (.zero, 0), by simp [branchPair, branchCode]⟩
  cost_nonconstant := by
    refine ⟨branchPair, (.zero, 0), ?_⟩
    have h2 : clockEng (OCode.zero, 0) = 2 := by
      have hb : pairEqB (OCode.zero, 0) branchPair = false := by
        simp [pairEqB, branchPair, branchCode, codeEqB]
      simp [clockEng, hb, codeSize]
    show tmCost (fun _ => false) (clockEng branchPair) branchCode 0
      ≠ tmCost (fun _ => false) (clockEng (OCode.zero, 0)) OCode.zero 0
    rw [clockEng_branchPair, h2, branch_empty_cost]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostEng clockEng (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostEng
    have hcond : ((fun a => if O a then (1 : Int) else 0) (OCode.query, 0) == 2
        && pairEqB p branchPair) = false := by
      cases hO : O (OCode.query, 0) <;> simp [hO]
    rw [if_neg (by simp [hcond] : ¬ ((fun a => if O a then (1 : Int) else 0)
      (OCode.query, 0) == 2 && pairEqB p branchPair) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]
  breakRel := by
    refine ⟨fun a => a.2 == 0 || a.2 == 1, branchPair, ?_⟩
    show engQb (tmCost (fun n => n == 0 || n == 1) (clockEng branchPair)
      branchCode 0) = false
    rw [clockEng_branchPair, branch_oracle_cost]
    simp [engQb]
  breakAlg := by
    refine ⟨fun a => if pairEqB a (OCode.query, 0) then 2 else 0,
      branchPair, ?_, ?_⟩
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
    · show engQb (algCostEng clockEng
        (fun a => if pairEqB a (OCode.query, 0) then 2 else 0) branchPair) = false
      have hAt : (fun a => if pairEqB a (OCode.query, 0) then (2 : Int) else 0)
          (OCode.query, 0) = 2 := by
        simp [pairEqB, codeEqB]
      simp [algCostEng, hAt, pairEqB_branchPair, engQb]
  boundedViolators := by
    refine ⟨11, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h7 : c = (7, 3)
      · subst h7; simp [bits, actions] at hc
      · exact engQb_true_of_ne h1 h7

/-! ## Spectrum experiment results (kernel `decide` over `evalB`) -/

/-- C1 point under natural clock 3: `(3,2)` is oracle-attainable
(mask 1: only query value 0 true) and empty-unattainable, over the
generated table. -/
theorem spec_clock3_C1 :
    (3, 2) ∉ spectrumCosts (fun _ => false) 3
    ∧ (3, 2) ∈ spectrumCosts (fun n => Nat.testBit 1 n) 3 := by
  constructor <;> decide

/-- C2 point under natural clock 4: `(4,2)` IS empty-attainable
(pair of queries, size 3, input 0), so the C2 band fails at V1. -/
theorem spec_clock4_C2 :
    (4, 2) ∈ spectrumCosts (fun _ => false) 4 := by decide

/-- C6 point under natural clock 5 FAILS as a gap: `(5,3)` is
empty-attainable by the prec pump `prec(query,query)` at input 1
(size 3, clock 5). Kernel proof by explicit witness. -/
theorem spec_clock5_prec_pump :
    (5, 3) ∈ spectrumCosts (fun _ => false) 5 := by
  unfold spectrumCosts
  apply List.mem_flatMap.mpr
  refine ⟨.prec .query .query, ?_, ?_⟩
  · decide
  · simp [codeSize]
    decide

/-- C5 point under natural clock 2: `(2,9)` unattainable under
every mask oracle (only size-1 codes at input 0 have clock 2). -/
theorem spec_clock2_C5 :
    (2, 9) ∉ (List.range 8).flatMap (fun m => spectrumCosts (fun n => Nat.testBit m n) 2)
    ∧ (2, 9) ∉ spectrumCosts (fun _ => false) 2 := by
  constructor <;> decide

/-! ## V2: staged fuels (SPEC-CHANGE, RUN 1617)

Universal evaluated at `fuelU`, breakRel at `fuelB`, ONE Qb.
Staging does not fill slot (ii) (RUN 1617 SLOT-II-NOT-FILLED-BY-STAGING);
inhabitants below are TOY machines. -/

def engQb53 : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (5, 3) then false else true

theorem engQb53_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h5 : c ≠ (5, 3)) :
    engQb53 c = true := by
  simp [engQb53, h1, h5]

structure StagedSlotV2 where
  fuelU : Nat
  fuelB : Nat
  oracleCostU : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  oracleCostB : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tmU : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCostU O p = tmCost (fun n => O (OCode.query, n)) fuelU p.1 p.2
  tmB : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCostB O p = tmCost (fun n => O (OCode.query, n)) fuelB p.1 p.2
  universal : ∀ p, Qb (oracleCostU (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCostU (fun _ => false) p ≠ oracleCostU (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCostB O p

structure StagedBarrierV2 extends StagedSlotV2 where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    Qb (oracleCostB O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- V2 conditional pump: impossibility returns exactly when the
staged fuels coincide (and are >= 1). -/
theorem v2_pump_imp (C : StagedBarrierV2) (hEq : C.fuelU = C.fuelB)
    (hpos : 1 ≤ C.fuelU) : False := by
  obtain ⟨O, p, hbreak⟩ := C.breakRel
  obtain ⟨k, hk⟩ : ∃ k, C.fuelU = k + 1 := ⟨C.fuelU - 1, by omega⟩
  obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) C.fuelB p.1 p.2
  have hcost : C.oracleCostB O p = (C.fuelB, q') := by
    rw [C.tmB]; exact hq'
  have huniv := C.universal (pumpCode q', 0)
  have hemp : C.oracleCostU (fun _ => false) (pumpCode q', 0)
      = (C.fuelB, q') := by
    rw [← hEq, C.tmU, hk]
    exact pump_tmCost_any (fun _ => false) k q'
  rw [hemp] at huniv
  rw [hcost, huniv] at hbreak
  exact Bool.noConfusion hbreak

/-- V2 zero-fuelU conditional: `cost_nonconstant` at U fails. -/
theorem v2_zero_imp (C : StagedBarrierV2) (h : C.fuelU = 0) : False := by
  obtain ⟨p, q, hpq⟩ := C.cost_nonconstant
  apply hpq
  have hp : C.oracleCostU (fun _ => false) p = (0, 0) := by
    rw [C.tmU, h]; exact tmCost_zero _ _ _
  have hq : C.oracleCostU (fun _ => false) q = (0, 0) := by
    rw [C.tmU, h]; exact tmCost_zero _ _ _
  rw [hp, hq]

def algCostV2 : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At p == 2 then (5, 3)
    else tmCost (fun n => At (OCode.query, n) = 1) 5 p.1 p.2

/-- TOY V2 inhabitant (machine-computed oracle costs at fuels 3/5,
stipulated Qb and algCost override). NOT a filler; staging is a
SPEC-CHANGE (RUN 1617). -/
def engineeredStagedV2 : StagedBarrierV2 where
  fuelU := 3
  fuelB := 5
  oracleCostU := fun O p =>
    tmCost (fun n => O (OCode.query, n)) 3 p.1 p.2
  oracleCostB := fun O p =>
    tmCost (fun n => O (OCode.query, n)) 5 p.1 p.2
  algCost := algCostV2
  Qb := engQb53
  f := (1, 0)
  tmU := fun _ _ => rfl
  tmB := fun _ _ => rfl
  universal := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) 3 p.1 p.2
    show engQb53 (tmCost (fun _ => false) 3 p.1 p.2) = true
    rw [hq]
    apply engQb53_true_of_ne
    · intro hcon; simp at hcon
    · intro hcon; simp at hcon
  hf_notQ := by simp [engQb53]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨(.zero, 0), (.succ, 0), by simp⟩
  cost_nonconstant := by
    refine ⟨(pumpCode 0, 0), (pumpCode 1, 0), ?_⟩
    show tmCost (fun _ => false) 3 (pumpCode 0) 0
      ≠ tmCost (fun _ => false) 3 (pumpCode 1) 0
    rw [pump_tmCost_any (fun _ => false) 2 0,
      pump_tmCost_any (fun _ => false) 2 1]
    decide
  costA_bool := by
    intro O p
    show algCostV2 (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostV2
    have hcond : ((fun a => if O a then (1 : Int) else 0) p == 2) = false := by
      cases hO : O p <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) p == 2) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]
  breakRel := by
    refine ⟨fun _ => true, (pumpCode 3, 0), ?_⟩
    show engQb53 (tmCost (fun _ => true) 5 (pumpCode 3) 0) = false
    rw [pump_tmCost_any (fun _ => true) 4 3]
    simp [engQb53]
  breakAlg := by
    refine ⟨fun _ => 2, (OCode.zero, 0), ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show engQb53 (algCostV2 (fun _ => 2) (OCode.zero, 0)) = false
      simp [algCostV2, engQb53]
  boundedViolators := by
    refine ⟨9, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h5 : c = (5, 3)
      · subst h5; simp [bits, actions] at hc
      · exact engQb53_true_of_ne h1 h5

/-! ## V3: clocked subclass (SPEC-CHANGE)

Global fuel, but universal/breakRel quantify only over a subclass
predicate. Pump codes may fall outside the subclass. -/

def engQb52 : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (5, 2) then false else true

theorem engQb52_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h2 : c ≠ (5, 2)) :
    engQb52 c = true := by
  simp [engQb52, h1, h2]

structure SubclassSlotV3 where
  fuel : Nat
  pred : (OCode × Nat) → Prop
  oracleCost : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCost O p = tmCost (fun n => O (OCode.query, n)) fuel p.1 p.2
  universal : ∀ p, pred p → Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_sub : ∃ p q, pred p ∧ pred q ∧ p ≠ q
  cost_nonconstant_sub : ∃ p q, pred p ∧ pred q
    ∧ oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCost O p

structure SubclassBarrierV3 extends SubclassSlotV3 where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    pred p ∧ Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    pred p
      ∧ (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- V3 conditional pump: impossibility returns exactly when the
pump family lies inside the subclass (fuel >= 1). -/
theorem v3_pump_imp (C : SubclassBarrierV3) (hpos : 1 ≤ C.fuel)
    (hpump : ∀ q, C.pred (pumpCode q, 0)) : False := by
  obtain ⟨O, p, _hpred, hbreak⟩ := C.breakRel
  obtain ⟨k, hk⟩ : ∃ k, C.fuel = k + 1 := ⟨C.fuel - 1, by omega⟩
  obtain ⟨q', hq'⟩ := tmCost_mem (fun n => O (OCode.query, n)) C.fuel p.1 p.2
  have hcost : C.oracleCost O p = (C.fuel, q') := by
    rw [C.tm_consistent]; exact hq'
  have huniv := C.universal (pumpCode q', 0) (hpump q')
  have hemp : C.oracleCost (fun _ => false) (pumpCode q', 0)
      = (C.fuel, q') := by
    rw [C.tm_consistent, hk]
    exact pump_tmCost_any (fun _ => false) k q'
  rw [hemp] at huniv
  rw [hcost, huniv] at hbreak
  exact Bool.noConfusion hbreak

/-- V3 zero-fuel conditional. -/
theorem v3_zero_imp (C : SubclassBarrierV3) (h : C.fuel = 0) : False := by
  obtain ⟨p, q, _hp, _hq, hpq⟩ := C.cost_nonconstant_sub
  apply hpq
  have hp : C.oracleCost (fun _ => false) p = (0, 0) := by
    rw [C.tm_consistent, h]; exact tmCost_zero _ _ _
  have hq : C.oracleCost (fun _ => false) q = (0, 0) := by
    rw [C.tm_consistent, h]; exact tmCost_zero _ _ _
  rw [hp, hq]

/-- Finite subclass list: codes of size <= 2, inputs 0 or 1. -/
def subListV3 : List (OCode × Nat) :=
  (codesUpTo 2).flatMap fun c => [0, 1].map fun x => (c, x)

def rfindQueryPair : OCode × Nat := (.rfind' .query, 0)

theorem rfindQueryPair_mem : rfindQueryPair ∈ subListV3 := by decide

theorem rfindQuery_empty_cost :
    tmCost (fun _ => false) 5 (.rfind' .query) 0 = (5, 1) := by
  rw [← costB_eq_tmCost]
  decide

theorem rfindQuery_oracle_cost :
    tmCost (fun n => n == 0) 5 (.rfind' .query) 0 = (5, 2) := by
  rw [← costB_eq_tmCost]
  simp [costB, evalB, codeSize]
  decide

theorem subListV3_all_ok :
    subListV3.all (fun p =>
      costB (fun _ => false) 5 p.1 p.2 != (5, 2)
      && costB (fun _ => false) 5 p.1 p.2 != (1, 0)) = true := by
  decide

def algCostV3 : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At (OCode.query, 0) == 2 && pairEqB p rfindQueryPair then (5, 2)
    else tmCost (fun n => At (OCode.query, n) = 1) 5 p.1 p.2

/-- TOY V3 inhabitant (machine-computed costs at fuel 5, subclass
the finite list above, stipulated Qb/algCost override). NOT a
filler; class restriction is a SPEC-CHANGE. -/
def engineeredSubclassV3 : SubclassBarrierV3 where
  fuel := 5
  pred := fun p => p ∈ subListV3
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) 5 p.1 p.2
  algCost := algCostV3
  Qb := engQb52
  f := (1, 0)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p hp
    have hall := List.all_eq_true.mp subListV3_all_ok p hp
    simp only [Bool.and_eq_true, bne_iff_ne] at hall
    show engQb52 (tmCost (fun _ => false) 5 p.1 p.2) = true
    rw [← costB_eq_tmCost]
    exact engQb52_true_of_ne hall.2 hall.1
  hf_notQ := by simp [engQb52]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_sub := ⟨(.zero, 0), (.query, 0), by decide, by decide, by simp⟩
  cost_nonconstant_sub := by
    refine ⟨(.zero, 0), (.query, 0), by decide, by decide, ?_⟩
    show tmCost (fun _ => false) 5 OCode.zero 0
      ≠ tmCost (fun _ => false) 5 OCode.query 0
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostV3 (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostV3
    have hcond : ((fun a => if O a then (1 : Int) else 0) (OCode.query, 0) == 2
        && pairEqB p rfindQueryPair) = false := by
      cases hO : O (OCode.query, 0) <;> simp [hO]
    rw [if_neg (by simp [hcond] : ¬ ((fun a => if O a then (1 : Int) else 0)
      (OCode.query, 0) == 2 && pairEqB p rfindQueryPair) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]
  breakRel := by
    refine ⟨fun a => a.2 == 0, rfindQueryPair, rfindQueryPair_mem, ?_⟩
    show engQb52 (tmCost (fun n => n == 0) 5 (.rfind' .query) 0) = false
    rw [rfindQuery_oracle_cost]
    simp [engQb52]
  breakAlg := by
    refine ⟨fun a => if pairEqB a (OCode.query, 0) then 2 else 0,
      rfindQueryPair, rfindQueryPair_mem, ?_, ?_⟩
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
    · show engQb52 (algCostV3
        (fun a => if pairEqB a (OCode.query, 0) then 2 else 0)
        rfindQueryPair) = false
      have hAt : (fun a => if pairEqB a (OCode.query, 0) then (2 : Int) else 0)
          (OCode.query, 0) = 2 := by
        simp [pairEqB, codeEqB]
      have hpair : pairEqB rfindQueryPair rfindQueryPair = true := by
        simp [pairEqB, rfindQueryPair, codeEqB]
      simp [algCostV3, hAt, hpair, engQb52]
  boundedViolators := by
    refine ⟨8, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h2 : c = (5, 2)
      · subst h2; simp [bits, actions] at hc
      · exact engQb52_true_of_ne h1 h2

/- Clock 6 spectrum (`(6,7)` empty side) is NOT kernel-decided here:
`decide` failed to reduce over the generated table (see loop record
item1_03 for the compiled `#eval` evidence and the named experiment).
No theorem is claimed for clock 6 in this file. -/

#print axioms evalB_eq_OEvalnQ
#print axioms costB_eq_tmCost
#print axioms pump_tmCost_any
#print axioms v1_pump_imp
#print axioms v1_zero_imp
#print axioms engineeredClockBarrierV1
#print axioms spec_clock3_C1
#print axioms spec_clock4_C2
#print axioms spec_clock5_prec_pump
#print axioms spec_clock2_C5
#print axioms v2_pump_imp
#print axioms v2_zero_imp
#print axioms engineeredStagedV2
#print axioms v3_pump_imp
#print axioms v3_zero_imp
#print axioms engineeredSubclassV3
#print axioms subListV3_all_ok
#print axioms rfindQuery_oracle_cost

end CandidatePhaseShadow
