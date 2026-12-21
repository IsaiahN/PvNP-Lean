import SlotIIAtom

/-!
# Input-only clocks: degenerate classification (design/shadow only)

Question (clock_grouping_coverage slot 2): classify clocks
`κ(p,x) = f(x)` for arbitrary `f : Nat → Nat`. No filler existence is
claimed, no P vs NP claim, no circuit lower bound.

Findings proved here (all kernel, no `native_decide`):

* The suggested query bound `q ≤ fuel` for `OEvalnQ` is FALSE.
  `pumpCode 5` at fuel 2, input 0 makes 5 queries (fuel is not consumed
  by `pair` recursion). No `q' ≤ K` hypothesis is needed for pumps.
* Breaking attainability holds for EVERY input-only `f`
  (`attainableBreakingIn_all`, unconditional). There is no evasion
  inside input-only clocks at breaking grade: a fiber all of whose
  inputs are `≥ K` is guard-dead for the oracle too, so the oracle can
  only attain `q' = 0` there, a count empty attains at the same pair.
* Full attainability and `RichPad` (replayed from RichnessShadow,
  attribution below) coincide for input-only clocks, and both are
  equivalent to the sub-clock witness criterion
  `SubClockWitness f := ∀ c ∈ range f, 1 ≤ c → ∃ x < c, f x = c`.
  Degenerate `f(x)=x` fails it (witness would need `x=c<c`), so
  RichPad and full fail for `f(x)=x`, while breaking holds.
* Per-family verdicts are proved below: `x+2`, `2x`, periodic
  `x%3+2`, constant `≥1` satisfy the criterion; `x`, `x^2`, and the
  spike `1` at `x=1` (0 elsewhere) fail it at `c=1`.

Machinery replayed with attribution (sister files read-only):
pumpCode / pump_tmCost_any / tmCost_guard / tmCost_zero and
padPair / padPair_tmCost / padPump_tmCost from
CandidateAttainShadow (item1_09, item1_13); clock-grade vocabulary
EmptyAttainsAt / OracleAttainsAt / AttainableBreakingClock shape and
the RichPad definition from RichnessShadow (richness_01, itself
attributing SaturationShadow). This file stands alone against
SlotIIAtom. Axiom audit: `#print axioms` at the end; standard trio
where the OEvalnQ equation lemmas intrude, 0 `sorryAx`.
-/

namespace InputClockShadow

open SlotIIAtom

/-! ## Replay: pump codes and the fuel guard
(CandidateAttainShadow classes 1-2, attribution) -/

def pumpCode : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair .query (pumpCode n)

theorem pump_eval_any (O : Nat → Bool) :
    ∀ (k n x : Nat), x ≤ k →
      ∃ y, OEvalnQ O (k + 1) (pumpCode n) x = some (y, n) := by
  intro k n
  induction n with
  | zero =>
    intro x hx
    refine ⟨0, ?_⟩
    simp [pumpCode, OEvalnQ, hx]
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy⟩ := ih x hx
    refine ⟨Nat.pair (if O x then 1 else 0) y, ?_⟩
    simp [pumpCode, OEvalnQ, hy, hx]
    omega

theorem pump_tmCost_any (O : Nat → Bool) (k q x : Nat) (hx : x ≤ k) :
    tmCost O (k + 1) (pumpCode q) x = (k + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any O k q x hx
  simp [tmCost, hy]

theorem tmCost_zero (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O 0 c x = (0, 0) := by
  simp [tmCost, OEvalnQ]

/-- Top-level fuel guard (CandidateAttainShadow, attribution). -/
theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

/-- Guard form used throughout: fuel `K ≥ 1` at input `x ≥ K`
exhausts to `(K, 0)` for every code and every oracle. -/
theorem tmCost_guard_ge {K : Nat} {c : OCode} {x : Nat}
    (hK : 1 ≤ K) (hx : K ≤ x) (O : Nat → Bool) :
    tmCost O K c x = (K, 0) := by
  obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [hk]
  exact tmCost_guard (k := k) (c := c) (x := x) (by omega) O

/-- Pump at arbitrary fuel above the input: no condition relating
the query count `q` to the fuel `K` appears (see the refutation of
the query bound below). -/
theorem pump_tmCost_at (O : Nat → Bool) (K q x : Nat)
    (hK : 1 ≤ K) (hx : x < K) :
    tmCost O K (pumpCode q) x = (K, q) := by
  obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [hk]
  exact pump_tmCost_any O k q x (by omega)

/-! ## Replay: pair-with-zero padding
(CandidateAttainShadow item1_13, attribution) -/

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

theorem padPair_tmCost (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    ∀ k, tmCost O F (padPair c k) x = tmCost O F c x := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show tmCost O F (.pair (padPair c k) .zero) x = _
    rw [tmCost_pair_zero, ih]

/-- Padded pumps execute exactly `q'` queries at any input below the
fuel, at every fuel above the input (RichnessShadow, attribution). -/
theorem padPump_tmCost (O : Nat → Bool) (K q' k x : Nat)
    (hK : 1 ≤ K) (hx : x < K) :
    tmCost O K (padPair (pumpCode q') k) x = (K, q') := by
  rw [padPair_tmCost]
  exact pump_tmCost_at O K q' x hK hx

/-! ## The query bound `q ≤ fuel` is false

`pair` recursion keeps the same fuel, so a wide pump tree makes
arbitrarily many queries at small fuel. The pump needs no
`q' ≤ K` side condition anywhere below. -/

theorem queries_exceed_fuel_example :
    tmCost (fun _ => false) 2 (pumpCode 5) 0 = (2, 5) ∧ (2 : Nat) < 5 :=
  ⟨pump_tmCost_any (fun _ => false) 1 5 0 (Nat.zero_le 1), by norm_num⟩

theorem no_queries_le_fuel :
    ¬ ∀ (O : Nat → Bool) (K : Nat) (c : OCode) (x q : Nat),
      tmCost O K c x = (K, q) → q ≤ K := by
  intro h
  have h5 := h (fun _ => false) 2 (pumpCode 5) 0 5
    queries_exceed_fuel_example.1
  omega

/-! ## Input-only clocks: vocabulary -/

def clockIn (f : Nat → Nat) : OCode × Nat → Nat := fun p => f p.2

def EmptyAttainsIn (f : Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, f x = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsIn (f : Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, f x = K ∧ tmCost O K c x = (K, q')

/-- Breaking attainability at clock grade for `clockIn f`
(RichnessShadow `AttainableBreakingClock` shape, specialised). -/
def AttainableBreakingIn (f : Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsIn f K q' → EmptyAttainsIn f K q'

/-- Full attainability: every query count is empty-attained at every
clock value `K ≥ 1` in the range of `f`. -/
def FullAttainsIn (f : Nat → Nat) : Prop :=
  ∀ K q', (∃ x, f x = K) → 1 ≤ K → EmptyAttainsIn f K q'

/-- The sub-clock witness criterion: every clock value `c ≥ 1` in
the range has a fiber input strictly below `c`. -/
def SubClockWitness (f : Nat → Nat) : Prop :=
  ∀ c, (∃ x, f x = c) → 1 ≤ c → ∃ x, x < c ∧ f x = c

/-- RichPad, replayed verbatim in form from RichnessShadow
(richness_01, attribution): padded-pump richness for a general
clock `κ`. -/
def RichPad (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

/-- Breaking-grade separation for input clocks: an oracle-attained
count with no empty witness in the fiber. -/
def SeparatedIn (f : Nat → Nat) : Prop :=
  ∃ K q', OracleAttainsIn f K q' ∧ ¬ EmptyAttainsIn f K q'

/-! ## (1) Pump attainability at a fiber input

`pumpCode q'` at a fiber input `x` with `x < f x` attains
`(f x, q')` at the empty oracle, for EVERY `q'` (no query bound).
This is the attainability input behind both derivations below. -/

theorem pump_attains_in (f : Nat → Nat) (x q' : Nat) (hx : x < f x) :
    EmptyAttainsIn f (f x) q' :=
  ⟨pumpCode q', x, rfl,
    pump_tmCost_at (fun _ => false) (f x) q' x (by omega) hx⟩

theorem pump_attains_at (f : Nat → Nat) (K q' x : Nat)
    (hxK : f x = K) (hx : x < K) (hK : 1 ≤ K) :
    EmptyAttainsIn f K q' :=
  ⟨pumpCode q', x, hxK,
    pump_tmCost_at (fun _ => false) K q' x hK hx⟩

/-! ## (2) No evasion inside input-only clocks

Breaking attainability is unconditional for input-only clocks.
Case analysis at clock value `K`:
* `K = 0`: every cost is `(0,0)`; oracle and empty agree.
* some fiber input `x < K`: the pump attains every `q'` empty.
* no fiber input `< K`: the oracle witness pair itself is
  guard-dead (`K ≤ x`), so the oracle attains only `q' = 0`, which
  the same pair attains empty by the same guard lemma.
Fiber separation (all fiber inputs `≥ K`) therefore separates
nothing at breaking grade: the oracle gadget is dead there too. -/

theorem attainableBreakingIn_all (f : Nat → Nat) :
    AttainableBreakingIn f := by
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
    by_cases hwit : ∃ x', x' < K ∧ f x' = K
    · obtain ⟨x', hxlt, hxeq⟩ := hwit
      exact pump_attains_at f K q' x' hxeq hxlt hK1
    · have hxge : K ≤ x := by
        by_contra hlt
        push Not at hlt
        exact hwit ⟨x, hlt, hκ⟩
      have hgO := tmCost_guard_ge hK1 hxge O (c := c)
      rw [hgO] at hcost
      have hq0 : q' = 0 := by
        have h := congrArg Prod.snd hcost
        simpa using h.symm
      exact ⟨c, x, hκ, by rw [tmCost_guard_ge hK1 hxge (fun _ => false), hq0]⟩

/-- Oracle-death on a separated fiber: if every fiber input of `K`
is `≥ K`, every code at every such input costs `(K, 0)` under every
oracle, empty or not. The would-be gadget cannot query there. -/
theorem oracle_dead_of_fiber_ge (f : Nat → Nat) (K : Nat)
    (hfib : ∀ x, f x = K → K ≤ x) (hK : 1 ≤ K)
    (c : OCode) (x : Nat) (O : Nat → Bool) (hx : f x = K) :
    tmCost O K c x = (K, 0) :=
  tmCost_guard_ge hK (hfib x hx) O

theorem not_separatedIn_all (f : Nat → Nat) : ¬ SeparatedIn f := by
  rintro ⟨K, q', hor, hnot⟩
  exact hnot (attainableBreakingIn_all f K q' hor)

/-- Degenerate boundary `f(x)=x`, kernel form: at fuel `x` on input
`x` every code under every oracle costs `(x, 0)` (guard vacuity,
item1_09 D3, now kernel at breaking grade). -/
theorem degenerate_id_cost (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O x c x = (x, 0) := by
  cases x with
  | zero => simpa using (tmCost_zero O c 0)
  | succ k =>
    have h := tmCost_guard_ge (K := k + 1) (c := c) (x := k + 1)
      (by omega) (le_refl (k + 1)) O
    simpa using h

/-! ## Full attainability and RichPad: the exact criterion -/

theorem fullAttainsIn_iff_subClockWitness (f : Nat → Nat) :
    FullAttainsIn f ↔ SubClockWitness f := by
  constructor
  · intro hF c hrange hc1
    by_cases hex : ∃ x, x < c ∧ f x = c
    · exact hex
    · exfalso
      obtain ⟨c', x', hfx', hcost⟩ := hF c 1 hrange hc1
      have hxge : c ≤ x' := by
        by_contra hlt
        push Not at hlt
        exact hex ⟨x', hlt, hfx'⟩
      have hg := tmCost_guard_ge hc1 hxge (fun _ => false) (c := c')
      rw [hg] at hcost
      have h := congrArg Prod.snd hcost
      simp at h
  · intro hw K q' hrange hK
    obtain ⟨x, hxlt, hxeq⟩ := hw K hrange hK
    exact pump_attains_at f K q' x hxeq hxlt hK

/-- RichPad for an input-only clock is exactly the sub-clock
witness criterion: padding is irrelevant since the clock reads
only the input, and `k = 0` always suffices. -/
theorem richPad_clockIn_iff_subClockWitness (f : Nat → Nat) :
    RichPad (clockIn f) ↔ SubClockWitness f := by
  constructor
  · intro hR c hrange hc1
    obtain ⟨x0, hx0⟩ := hrange
    have hp : 1 ≤ clockIn f (OCode.zero, x0) := by
      show 1 ≤ f x0
      rw [hx0]; exact hc1
    obtain ⟨_k, x, hxlt, hκ⟩ := hR (OCode.zero, x0) 0 hp
    refine ⟨x, ?_, ?_⟩
    · have h1 : x < f x0 := hxlt
      rw [hx0] at h1; exact h1
    · have h2 : f x = f x0 := hκ
      rw [hx0] at h2; exact h2
  · intro hw p q' hp
    obtain ⟨x, hxlt, hxeq⟩ := hw (f p.2) ⟨p.2, rfl⟩ hp
    refine ⟨0, x, ?_, ?_⟩
    · show x < f p.2; exact hxlt
    · show f x = f p.2; exact hxeq

theorem richPad_clockIn_iff_fullAttainsIn (f : Nat → Nat) :
    RichPad (clockIn f) ↔ FullAttainsIn f :=
  (richPad_clockIn_iff_subClockWitness f).trans
    (fullAttainsIn_iff_subClockWitness f).symm

/-! ## Per-family verdicts

Each entry states the `SubClockWitness` verdict; RichPad and full
verdicts follow by the two iffs above, breaking holds for every
family by `attainableBreakingIn_all`. -/

def fId : Nat → Nat := fun x => x
def fPlus2 : Nat → Nat := fun x => x + 2
def fDouble : Nat → Nat := fun x => 2 * x
def fSq : Nat → Nat := fun x => x * x
def fConst (c : Nat) : Nat → Nat := fun _ => c
def fPeriodic : Nat → Nat := fun x => x % 3 + 2
def fSpike : Nat → Nat := fun x => if x = 1 then 1 else 0

theorem subClock_plus2 : SubClockWitness fPlus2 := by
  intro c ⟨x, hx⟩ _
  have hx2 : x + 2 = c := hx
  exact ⟨x, by omega, hx⟩

theorem subClock_double : SubClockWitness fDouble := by
  intro c ⟨x, hx⟩ hc1
  have hx2 : 2 * x = c := hx
  exact ⟨x, by omega, hx⟩

/-- Gaps in the range do not matter: `1 ∉ range (2x)`, yet the
criterion holds on every value that is in the range. -/
theorem double_gap_one : ¬ ∃ x, fDouble x = 1 := by
  rintro ⟨x, hx⟩
  have hx2 : 2 * x = 1 := hx
  omega

theorem subClock_const_pos {c : Nat} (hc : 1 ≤ c) :
    SubClockWitness (fConst c) := by
  intro c0 ⟨x, hx⟩ _
  have hcc : c = c0 := hx
  exact ⟨0, by omega, hx⟩

/-- Constant 0: the criterion (and RichPad, and full in the
`1 ≤ K` form) holds vacuously, since no clock value `≥ 1` is in
the range. -/
theorem subClock_const_zero : SubClockWitness (fConst 0) := by
  intro c ⟨x, hx⟩ hc1
  have h0 : (0 : Nat) = c := hx
  omega

theorem fPeriodic_periodic (x : Nat) :
    fPeriodic (x + 3) = fPeriodic x := by
  simp [fPeriodic, Nat.add_mod_right]

/-- A (pure, hence eventually) periodic clock: range `{2,3,4}`,
witnesses `0,1,2` respectively, all sub-clock. -/
theorem subClock_periodic : SubClockWitness fPeriodic := by
  intro c ⟨x, hx⟩ hc1
  have hx3 : x % 3 + 2 = c := hx
  have hlt : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
  rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h
  · exact ⟨0, by omega, by simp [fPeriodic]; omega⟩
  · exact ⟨1, by omega, by simp [fPeriodic]; omega⟩
  · exact ⟨2, by omega, by simp [fPeriodic]; omega⟩

/-- Degenerate `f(x)=x`: the fiber of `c=1` is `{1}`, and `1 < 1`
is false. RichPad and full fail; breaking holds (explicit below). -/
theorem not_subClock_id : ¬ SubClockWitness fId := by
  intro hw
  obtain ⟨x, hxlt, hxeq⟩ := hw 1 ⟨1, rfl⟩ (le_refl 1)
  have hx1 : x = 1 := hxeq
  omega

/-- `f(x)=x^2`: fails at `c=1` (fiber `{1}`), regardless of the gaps
elsewhere in the range. -/
theorem not_subClock_sq : ¬ SubClockWitness fSq := by
  intro hw
  obtain ⟨x, hxlt, hxeq⟩ := hw 1 ⟨1, rfl⟩ (le_refl 1)
  have h1 : x * x = 1 := hxeq
  have hx1 : x = 1 := by
    by_cases h0 : x = 0
    · subst h0; simp at h1
    · by_cases h1' : x = 1
      · exact h1'
      · have h2 : 2 ≤ x := by omega
        have hge : 2 * 2 ≤ x * x := Nat.mul_le_mul h2 h2
        omega
  omega

/-- Zero-almost-everywhere clock with a boundary spike: fails at
`c=1`, whose only fiber input is `1`. -/
theorem not_subClock_spike : ¬ SubClockWitness fSpike := by
  intro hw
  obtain ⟨x, hxlt, hxeq⟩ := hw 1 ⟨1, rfl⟩ (le_refl 1)
  have hx1 : x = 1 := by
    by_contra hne
    have h0 : fSpike x = 0 := by simp [fSpike, hne]
    rw [h0] at hxeq
    exact absurd hxeq (by norm_num)
  omega

theorem richPad_plus2 : RichPad (clockIn fPlus2) :=
  (richPad_clockIn_iff_subClockWitness fPlus2).mpr subClock_plus2

theorem richPad_double : RichPad (clockIn fDouble) :=
  (richPad_clockIn_iff_subClockWitness fDouble).mpr subClock_double

theorem richPad_periodic : RichPad (clockIn fPeriodic) :=
  (richPad_clockIn_iff_subClockWitness fPeriodic).mpr subClock_periodic

theorem richPad_const_pos {c : Nat} (hc : 1 ≤ c) :
    RichPad (clockIn (fConst c)) :=
  (richPad_clockIn_iff_subClockWitness _).mpr (subClock_const_pos hc)

theorem not_richPad_id : ¬ RichPad (clockIn fId) :=
  fun h => not_subClock_id ((richPad_clockIn_iff_subClockWitness fId).mp h)

theorem not_richPad_sq : ¬ RichPad (clockIn fSq) :=
  fun h => not_subClock_sq ((richPad_clockIn_iff_subClockWitness fSq).mp h)

theorem not_richPad_spike : ¬ RichPad (clockIn fSpike) :=
  fun h =>
    not_subClock_spike ((richPad_clockIn_iff_subClockWitness fSpike).mp h)

theorem not_full_id : ¬ FullAttainsIn fId :=
  fun h => not_subClock_id ((fullAttainsIn_iff_subClockWitness fId).mp h)

theorem not_full_sq : ¬ FullAttainsIn fSq :=
  fun h => not_subClock_sq ((fullAttainsIn_iff_subClockWitness fSq).mp h)

theorem not_full_spike : ¬ FullAttainsIn fSpike :=
  fun h =>
    not_subClock_spike ((fullAttainsIn_iff_subClockWitness fSpike).mp h)

/-- Degenerate verdict, explicit: `f(x)=x` is breaking-attainable
(the oracle is guard-dead at every pair, so only `q'=0` is ever
demanded) while RichPad and full fail. Attainability via other
pumps cannot rescue full: at clock `1` the only fiber input is
`1 ≥ 1`, so every code guard-exhausts to `(1,0)` empty. -/
theorem breaking_id_degenerate : AttainableBreakingIn fId ∧
    ¬ RichPad (clockIn fId) ∧ ¬ FullAttainsIn fId :=
  ⟨attainableBreakingIn_all fId, not_richPad_id, not_full_id⟩

theorem full_double : FullAttainsIn fDouble :=
  (fullAttainsIn_iff_subClockWitness fDouble).mpr subClock_double

theorem full_plus2 : FullAttainsIn fPlus2 :=
  (fullAttainsIn_iff_subClockWitness fPlus2).mpr subClock_plus2

#print axioms queries_exceed_fuel_example
#print axioms no_queries_le_fuel
#print axioms attainableBreakingIn_all
#print axioms oracle_dead_of_fiber_ge
#print axioms not_separatedIn_all
#print axioms degenerate_id_cost
#print axioms fullAttainsIn_iff_subClockWitness
#print axioms richPad_clockIn_iff_subClockWitness
#print axioms richPad_clockIn_iff_fullAttainsIn
#print axioms subClock_double
#print axioms subClock_periodic
#print axioms not_subClock_id
#print axioms not_subClock_sq
#print axioms breaking_id_degenerate

end InputClockShadow
