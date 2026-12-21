import SlotIIAtom

/-!
# Both-clocks collapse shadow: RichPad verdicts for product and weighted clocks

Question (clock_grouping_coverage.md slots 4/5): do linear-both clocks
(s+2x, 2s+x, and the natural s+x+1 of RichnessShadow) and the
product-type clock s*(x+1) unify under one characterization
(RichPad, loop_richness_01), or are they genuinely different
mechanisms? This file decides the RichPad side for every named
both-clock and records kernel oracle-reach witnesses at K = 16, 24, 36
for the product clock. Attainability gap persistence for the product
clock is NOT decided here (see loop_collapse_02): the exact empty-bound
lemma that would decide it is named in the record.

Conventions: clockProd p = codeSize p.1 * (p.2 + 1) (as in
CombinedClockShadow). The variant clockProd0 p = codeSize p.1 * p.2
is also tested: at input 0 it gives clock 0 (degenerate), which the
RichPad guard 1 <= kappa p excludes; the refutation below uses
p = (zero, 1).

Machinery replayed with attribution from RichnessShadow.lean
(codeSize, pumpCode and pump costs, padPair lemmas, evalB/costB
replica) and CombinedClockShadow.lean (clock vocabulary, pump ranges);
RichnessShadow.lean itself is that room's file and is read only here.
This file stands alone against SlotIIAtom. No filler existence is
claimed, no P vs NP claim, no circuit lower bound.

DISCLOSED native chunks: `prodK16_oracle`, `prodK24_oracle` and
`prodK36_oracle` are `native_decide` (kernel `decide` over evalB at
fuels 16/24/36 failed to reduce, observed this loop; axiom
Lean.ofReduceBool, visible in `#print axioms`). Every other theorem
here is kernel (standard trio where the OEvalnQ equation lemmas
intrude). This matches the disclosure pattern of
CombinedClockShadow.
-/

namespace BothCollapseShadow

open SlotIIAtom

/-! ## Replay: codeSize (RichnessShadow, attribution) -/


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


/-! ## Replay: pump codes, pair-with-zero padding (RichnessShadow) -/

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

/-! ## Replay: evalB/costB replica evaluator (RichnessShadow) -/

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

/-! ## Clock-grade vocabulary (RichnessShadow / CombinedClockShadow) -/

def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

/-- Breaking-grade attainability for a clock function. -/
def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

/-- R2: padded-pump richness (RichnessShadow, loop_richness_01). -/
def RichPad (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

/-! ## The four both-clocks under test, plus the natural clock -/

/-- Product clock (main convention, CombinedClockShadow): s*(x+1). -/
def clockProd : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

/-- Product variant: s*x. Degenerate at x = 0 (clock 0). -/
def clockProd0 : OCode × Nat → Nat := fun p => codeSize p.1 * p.2

/-- Weighted linear clock: s + 2x. -/
def clockLinS2X : OCode × Nat → Nat := fun p => codeSize p.1 + 2 * p.2

/-- Weighted linear clock: 2s + x. -/
def clockLin2SX : OCode × Nat → Nat := fun p => 2 * codeSize p.1 + p.2

/-- Natural clock s + x + 1 (RichnessShadow replay of the verdict). -/
def clockNat : OCode × Nat → Nat := fun p => codeSize p.1 + p.2 + 1

theorem padPump_size (q' k : Nat) :
    codeSize (padPair (pumpCode q') k) = 2 * q' + 1 + 2 * k := by
  rw [padPair_size, codeSize_pumpCode]

/-! ## RichPad refutations: every both-clock fails R2.

Mechanism (one line for all five): at a fixed minimal pair p the clock
value c is small (1 or 2), while a padded pump for q' = 1 already has
size at least 3, and each clock below is at least its code size (for
clockProd0 when the clock value is positive), so the padded-pump clock
value exceeds c. This is the same size-excess argument as
RichnessShadow's `not_richPad_clockNat` / `not_richPad_clockSizeId`,
now checked clock by clock. No parity or primality subtlety is needed:
the large-q' size excess alone refutes R2 at the minimal pair. -/

theorem not_richPad_clockProd : ¬ RichPad clockProd := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockProd, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) * (x + 1) = 1 := hκ
  rw [padPump_size] at hκ1
  have hle : 3 * 1 ≤ (2 * 1 + 1 + 2 * k) * (x + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem not_richPad_clockProd0 : ¬ RichPad clockProd0 := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 1) 1 (by simp [clockProd0, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) * x = 1 := hκ
  rw [padPump_size] at hκ1
  cases x with
  | zero => simp at hκ1
  | succ x =>
    have hle : 3 * 1 ≤ (2 * 1 + 1 + 2 * k) * (x + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega

theorem not_richPad_clockLinS2X : ¬ RichPad clockLinS2X := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockLinS2X, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 1) k) + 2 * x = 1 := hκ
  rw [padPump_size] at hκ1
  omega

theorem not_richPad_clockLin2SX : ¬ RichPad clockLin2SX := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 1 (by simp [clockLin2SX, codeSize])
  have hκ1 : 2 * codeSize (padPair (pumpCode 1) k) + x = 2 := hκ
  rw [padPump_size] at hκ1
  omega

/-- Natural clock replay (RichnessShadow `not_richPad_clockNat`):
same mechanism, c = 2 at (zero, 0), q' = 5 pump size at least 11. -/
theorem not_richPad_clockNat : ¬ RichPad clockNat := by
  intro hR
  obtain ⟨k, x, _hx, hκ⟩ := hR (OCode.zero, 0) 5 (by simp [clockNat, codeSize])
  have hκ1 : codeSize (padPair (pumpCode 5) k) + x + 1 = 2 := hκ
  rw [padPump_size] at hκ1
  omega

/-! ## Product-clock empty pump capacity: every q' <= (K-1)/2 is
empty-attained at every K >= 1 (odd K by size-K padding at input 0,
CombinedClockShadow `prod_pump_range_odd`; even K by the rfind'-wrapped
pump of size 2q'+2 at input 0). So the empty spectrum at clock K
contains the full pump interval [0, floor((K-1)/2)] at every K. -/

/-- Pump at arbitrary clock value above the input (kernel). -/
theorem empty_pump_at (K q' x : Nat) (hK : 1 ≤ K) (hx : x < K) :
    tmCost (fun _ => false) K (pumpCode q') x = (K, q') := by
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any_input (fun _ => false) k0 q' x (by omega)

/-- `size*(input+1)` pump range at odd `K` (CombinedClockShadow,
replayed): pad the pump to size exactly `K` at input `0`. -/
theorem prod_pump_range_odd (K q' : Nat) (hK : Odd K)
    (h : 2 * q' + 1 ≤ K) :
    EmptyAttainsAt clockProd K q' := by
  obtain ⟨t, ht⟩ := hK
  have hpad : (2 * q' + 1) + 2 * ((K - (2 * q' + 1)) / 2) = K := by
    omega
  refine ⟨padPair (pumpCode q') ((K - (2 * q' + 1)) / 2), 0, ?_, ?_⟩
  · show codeSize (padPair (pumpCode q') ((K - (2 * q' + 1)) / 2)) * (0 + 1) = K
    rw [padPair_size, codeSize_pumpCode]
    omega
  · rw [padPair_tmCost]
    exact empty_pump_at K q' 0 (by omega) (by omega)

/-- Under the empty oracle the pump output is 0 (every query answers
false, and Nat.pair 0 0 = 0 by induction down the pump). -/
theorem pump_empty_zero : ∀ (k q x : Nat), x ≤ k →
    OEvalnQ (fun _ => false) (k + 1) (pumpCode q) x = some (0, q) := by
  intro k q
  induction q with
  | zero =>
    intro x hx
    simp [pumpCode, OEvalnQ, hx]
  | succ q ih =>
    intro x hx
    have hy := ih x hx
    simp [pumpCode, OEvalnQ, hy, hx]
    exact ⟨rfl, by omega⟩

/-- The rfind'-wrapped pump attains q at input 0 under the empty
oracle: the wrapped pump evaluates to some (0, q) at pair 0 0, so the
rfind stops immediately with q queries. Size is 2q+2. -/
theorem rfindpump_tmCost (K q : Nat) (hK : 1 ≤ K) :
    tmCost (fun _ => false) K (.rfind' (pumpCode q)) 0 = (K, q) := by
  obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  subst hk
  have h := pump_empty_zero k q 0 (Nat.zero_le k)
  have h' : OEvalnQ (fun _ => false) (k + 1) (pumpCode q) (Nat.pair 0 0)
      = some (0, q) := h
  simp [tmCost, OEvalnQ, h']

theorem codeSize_rfindpump (q : Nat) :
    codeSize (.rfind' (pumpCode q)) = 2 * q + 2 := by
  simp [codeSize, codeSize_pumpCode]
  omega

/-- Even-K pump range: pad the rfind'-wrapped pump (even size 2q+2)
to size exactly K at input 0. -/
theorem prod_pump_range_even (q' t : Nat) :
    EmptyAttainsAt clockProd (2 * q' + 2 + 2 * t) q' := by
  refine ⟨padPair (.rfind' (pumpCode q')) t, 0, ?_, ?_⟩
  · show codeSize (padPair (.rfind' (pumpCode q')) t) * (0 + 1)
      = 2 * q' + 2 + 2 * t
    rw [padPair_size, codeSize_rfindpump]
    omega
  · rw [padPair_tmCost]
    exact rfindpump_tmCost _ q' (by omega)

/-- Full pump capacity at every clock value: 2q'+1 <= K implies q'
is empty-attained under clockProd at K. -/
theorem prod_pump_capacity (K q' : Nat) (hK : 1 ≤ K)
    (h : 2 * q' + 1 ≤ K) :
    EmptyAttainsAt clockProd K q' := by
  rcases Nat.even_or_odd K with hev | hod
  · obtain ⟨t, ht⟩ := hev
    have htq : q' + 1 ≤ t := by omega
    have hKeq : K = 2 * q' + 2 + 2 * (t - q' - 1) := by omega
    rw [hKeq]
    exact prod_pump_range_even q' (t - q' - 1)
  · exact prod_pump_range_odd K q' hod h

/-! ## Oracle-reach witnesses for clockProd at K = 16, 24, 36.

These are single-code computations (kernel `decide` via costB unless
noted). They show the oracle spectrum at these K reaches the stated
counts at the stated (size, input) representations. They do NOT by
themselves prove gap points: the empty side at the remaining
representations (in particular (K, 0), whose empty spectrum is
reached by prec/rfind towers, see loop_collapse_02) is not bounded
by any lemma proved here or in CombinedClockShadow. Gap status at
these K is therefore UNKNOWN, pending the named empty-bound lemma. -/

/-- Anchor (CombinedClockShadow `prodK4_oracle`, replayed): delta-at-0
oracle, rfind'(pair query query) size 4 at input 0, fuel 4: 4 queries.
Clock: 4*(0+1) = 4. -/
theorem prodK4_oracle :
    tmCost (fun n => Nat.testBit 1 n) 4
      (.rfind' (.pair .query .query)) 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

/-- K = 16, representation (size 8, input 1): oracle (n <= 4),
prec (comp right (rfind' (pair query query))) left attains 16.
Found by offline structured-mask search (loop_collapse_02). -/
theorem prodK16_oracle :
    tmCost (fun n => decide (n ≤ 4)) 16
      (.prec (.comp .right (.rfind' (.pair .query .query))) .left) 1
      = (16, 16) := by
  rw [← costB_eq_tmCost]
  native_decide

theorem prodK16_oracleAttains : OracleAttainsAt clockProd 16 16 :=
  ⟨.prec (.comp .right (.rfind' (.pair .query .query))) .left, 1,
    fun n => decide (n ≤ 4), by decide, prodK16_oracle⟩

/-- K = 24, representation (size 6, input 3): delta-at-2 oracle,
rfind' (prec (prec query query) query) attains 18. -/
theorem prodK24_oracle :
    tmCost (fun n => decide (n = 2)) 24
      (.rfind' (.prec (.prec .query .query) .query)) 3 = (24, 18) := by
  rw [← costB_eq_tmCost]
  native_decide

theorem prodK24_oracleAttains : OracleAttainsAt clockProd 24 18 :=
  ⟨.rfind' (.prec (.prec .query .query) .query), 3,
    fun n => decide (n = 2), by decide, prodK24_oracle⟩

/-- K = 36, representation (size 6, input 5): oracle (n <= 1),
prec (rfind' (prec query query)) query attains 26. -/
theorem prodK36_oracle :
    tmCost (fun n => decide (n ≤ 1)) 36
      (.prec (.rfind' (.prec .query .query)) .query) 5 = (36, 26) := by
  rw [← costB_eq_tmCost]
  native_decide

theorem prodK36_oracleAttains : OracleAttainsAt clockProd 36 26 :=
  ⟨.prec (.rfind' (.prec .query .query)) .query, 5,
    fun n => decide (n ≤ 1), by decide, prodK36_oracle⟩

#print axioms not_richPad_clockProd
#print axioms not_richPad_clockProd0
#print axioms not_richPad_clockLinS2X
#print axioms not_richPad_clockLin2SX
#print axioms not_richPad_clockNat
#print axioms prod_pump_range_odd
#print axioms prod_pump_range_even
#print axioms prod_pump_capacity
#print axioms prodK4_oracle
#print axioms prodK16_oracle
#print axioms prodK16_oracleAttains
#print axioms prodK24_oracle
#print axioms prodK24_oracleAttains
#print axioms prodK36_oracle
#print axioms prodK36_oracleAttains

end BothCollapseShadow

