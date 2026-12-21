import SlotIIAtom

/-!
# Code-only clocks in general (loop codeclock, design/shadow only)

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. This file characterizes attainability (A4 of item1_06/07/08)
for GENERAL code-only clocks `κ : OCode → Nat` (input-independent),
beyond the syntactic-size clocks of item1_08 and the size-power
clocks of the saturation room (not duplicated here).

Reusable machinery (`pumpCode`, `codeSize`, `evalB` replica,
`costB`, the `SchemaSlot` copy) is copied from
CandidateCoverageShadow / CandidateAttainShadow with attribution;
this file stands alone against SlotIIAtom. All concrete-cost
checks are kernel `decide` over the `evalB` replica (no
`native_decide` in this file).

Findings, kernel-checked below:
- Generic evasion: a separating clock (some code oracle-attains a
  query count its whole κ-fiber misses at the empty oracle) is
  never attainable, in either full or breaking form. Fiber
  separation is the WEAKEST such hypothesis: it is exactly
  `¬AttainableBreaking` (boundary theorem). Injectivity of κ
  (global, or on the fiber) is a sufficient route to separation;
  injectivity on the pumpCode family alone is NOT (non-pump codes
  in the fiber are uncontrolled), see the loop record.
- Concrete evasion clock: the Gödel-number clock
  `godelClock p = codeNum p + 7` with `codeNum` an injective
  Nat.pair encoding. It separates at `branchCode`
  (empty queries ≤ 1 at every input, oracle queries = 3), and a
  toy SchemaBarrier instance (`godelBarrier`) mirrors
  `sizeEvasionBarrier` pattern-for-pattern.
- Generic pump: pump-richness (`PumpRichκ`: every clock value in
  the range, ≥ 1, admits empty-oracle witnesses for every query
  count) implies breaking attainability, and full attainability
  when every clock value is ≥ 1. Constant clocks ≥ 1 are
  pump-rich via `pumpCode`.
- Boundary: full attainability ↔ spectrum-richness (exact);
  breaking attainability ↔ non-separation (exact). The two
  notions differ: the middle clock `midClock` (injective
  Gödel-style values on size-1 codes, constant 7 elsewhere) is
  breaking-attainable and pump-rich at clock 7, yet not jointly
  spectrum-rich and not full-attainable: at the singleton clock
  of `.zero` the empty spectrum is {(8,0)} only. Finite spectra
  over small codes are decided below.
- Checker consequence: `godelClock` is computable by an `OCode`
  on Gödel numbers: `succChain 6` outputs `n + 7` at fuel `n + 7`
  for every `n`, hence `codeNum p + 7` on input `codeNum p`. A
  computable separating clock kills "noncomputable clock" as the
  evasion excuse for this κ. (This is clock computability on
  code numbers, not a filler checker claim.)
-/

namespace CodeClockShadow

open SlotIIAtom

/-! ## Copied machinery (attribution: CandidateCoverageShadow /
CandidateAttainShadow) -/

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

theorem pumpCode_size : ∀ q, codeSize (pumpCode q) = 2 * q + 1 := by
  intro q
  induction q with
  | zero => rfl
  | succ q ih => simp [pumpCode, codeSize, ih]; omega

theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

theorem tmCost_zero (O : Nat → Bool) (c : OCode) (x : Nat) :
    tmCost O 0 c x = (0, 0) := by
  simp [tmCost, OEvalnQ]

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

/-! ## Code-only clocks: attainability notions -/

/-- Full attainability for a code-only clock `κ`: every query
count has an empty-oracle witness in the same κ-fiber (some
input allowed; preds are `True` throughout this file). -/
def Attainableκ (κ : OCode → Nat) : Prop :=
  ∀ (p : OCode) (q : Nat), ∃ p' x, κ p' = κ p
    ∧ tmCost (fun _ => false) (κ p') p' x = (κ p, q)

/-- Breaking attainability: only query counts actually attained
at `p` under some oracle need an empty-oracle fiber witness.
This is the form the schema pump (`schema_pump_imp'`, item1_08
class 2) actually uses. -/
def AttainableBreakingκ (κ : OCode → Nat) : Prop :=
  ∀ (p : OCode) (q : Nat),
    (∃ O x, tmCost O (κ p) p x = (κ p, q)) →
    ∃ p' x, κ p' = κ p
      ∧ tmCost (fun _ => false) (κ p') p' x = (κ p, q)

/-- Separation: some code oracle-attains a query count that no
code in its κ-fiber attains at the empty oracle. This is the
weakest separation hypothesis: the boundary theorem below shows
it is exactly the negation of breaking attainability, so no
weaker κ-only hypothesis can yield evasion. -/
def Separatedκ (κ : OCode → Nat) : Prop :=
  ∃ (p : OCode) (q : Nat),
    (∃ O x, tmCost O (κ p) p x = (κ p, q))
    ∧ (∀ p' x, κ p' = κ p →
        tmCost (fun _ => false) (κ p') p' x ≠ (κ p, q))

/-- Spectrum-richness: every clock value in the range attains
every query count at the empty oracle. -/
def SpectrumRichκ (κ : OCode → Nat) : Prop :=
  ∀ (c q : Nat), (∃ p, κ p = c) →
    ∃ p x, κ p = c ∧ tmCost (fun _ => false) (κ p) p x = (c, q)

/-- Pump-richness (explicit pump-closure on κ): every clock
value in the range that is ≥ 1 admits, for every query count,
a code in the fiber attaining it at the empty oracle at some
input below the clock. The constant-clock case is realized by
`pumpCode q` at input 0; the saturation room works the
size-power instances of this shape. -/
def PumpRichκ (κ : OCode → Nat) : Prop :=
  ∀ (c q : Nat), (∃ p, κ p = c) → 1 ≤ c →
    ∃ p x, κ p = c ∧ x < c
      ∧ tmCost (fun _ => false) (κ p) p x = (c, q)

/-! ## (1) Generic evasion and (3) boundary, breaking form -/

theorem not_attainable_of_separated {κ : OCode → Nat}
    (hS : Separatedκ κ) : ¬ Attainableκ κ := by
  obtain ⟨p, q, _hor, hsep⟩ := hS
  intro hA
  obtain ⟨p', x, hκ, hcost⟩ := hA p q
  exact hsep p' x hκ hcost

theorem not_attainableBreaking_of_separated {κ : OCode → Nat}
    (hS : Separatedκ κ) : ¬ AttainableBreakingκ κ := by
  obtain ⟨p, q, hor, hsep⟩ := hS
  intro hA
  obtain ⟨p', x, hκ, hcost⟩ := hA p q hor
  exact hsep p' x hκ hcost

/-- BOUNDARY (breaking form): separation is exactly the failure
of breaking attainability. The (1)/(2) hypotheses partition the
breaking question; there is no middle zone for this form. -/
theorem attainableBreaking_iff_not_separated {κ : OCode → Nat} :
    AttainableBreakingκ κ ↔ ¬ Separatedκ κ := by
  classical
  constructor
  · intro hB hS
    exact not_attainableBreaking_of_separated hS hB
  · intro hnot p q hor
    by_cases hex : ∃ p' x, κ p' = κ p
        ∧ tmCost (fun _ => false) (κ p') p' x = (κ p, q)
    · exact hex
    · exfalso
      apply hnot
      refine ⟨p, q, hor, ?_⟩
      intro p' x hκ hcost
      exact hex ⟨p', x, hκ, hcost⟩

/-- BOUNDARY (full form): spectrum-richness is exactly full
attainability. -/
theorem spectrumRich_iff_attainable {κ : OCode → Nat} :
    SpectrumRichκ κ ↔ Attainableκ κ := by
  constructor
  · intro hR p q
    obtain ⟨p', x, hκ, hcost⟩ := hR (κ p) q ⟨p, rfl⟩
    exact ⟨p', x, hκ, hcost⟩
  · intro hA c q ⟨p, hp⟩
    obtain ⟨p', x, hκ, hcost⟩ := hA p q
    refine ⟨p', x, by rw [hκ, hp], ?_⟩
    rw [hp] at hcost
    exact hcost

theorem attainableBreaking_of_attainable {κ : OCode → Nat}
    (hA : Attainableκ κ) : AttainableBreakingκ κ :=
  fun _p _q _hor => hA _p _q

/-- Sufficient route to separation: global injectivity of κ plus
an empty-query bound at the singled-out code. Injectivity on
the pumpCode family alone does not suffice for this step: the
fiber may contain non-pump codes attaining `q` at the empty
oracle, and the hypothesis must control the whole fiber. -/
theorem separated_of_injective {κ : OCode → Nat}
    (hinj : Function.Injective κ) {pstar : OCode} {q : Nat}
    (hor : ∃ O x, tmCost O (κ pstar) pstar x = (κ pstar, q))
    (hempty : ∀ x, tmCost (fun _ => false) (κ pstar) pstar x
      ≠ (κ pstar, q)) :
    Separatedκ κ := by
  refine ⟨pstar, q, hor, ?_⟩
  intro p' x hκ
  have hpp : p' = pstar := hinj hκ
  subst hpp
  exact hempty x

/-! ## (2) Generic pump -/

theorem pumpRich_imp_attainableBreaking {κ : OCode → Nat}
    (hR : PumpRichκ κ) : AttainableBreakingκ κ := by
  intro p q hor
  by_cases hc : κ p = 0
  · obtain ⟨O, x, horcost⟩ := hor
    have hq : q = 0 := by
      have hs := congrArg Prod.snd horcost
      simp [hc, tmCost_zero] at hs
      exact hs.symm
    refine ⟨p, 0, rfl, ?_⟩
    rw [hc, hq]
    exact tmCost_zero _ _ _
  · obtain ⟨p', x, hκ, _hx, hcost⟩ := hR (κ p) q ⟨p, rfl⟩ (by omega)
    exact ⟨p', x, hκ, hcost⟩

theorem pumpRich_imp_attainable_of_pos {κ : OCode → Nat}
    (hR : PumpRichκ κ) (hpos : ∀ p, 1 ≤ κ p) : Attainableκ κ := by
  intro p q
  obtain ⟨p', x, hκ, _hx, hcost⟩ := hR (κ p) q ⟨p, rfl⟩ (hpos p)
  exact ⟨p', x, hκ, hcost⟩

/-- Constant clocks ≥ 1 are pump-rich, realized by `pumpCode q`
at input 0. This is the κ-general form of the single-fuel
regime; size-power instances are the saturation room's. -/
theorem pumpRich_const {c : Nat} (hc : 1 ≤ c) :
    PumpRichκ (fun _ => c) := by
  intro c' q hc' hc''
  obtain ⟨p0, hp0⟩ := hc'
  obtain ⟨k, hk⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  subst hk
  have hcc : c' = k + 1 := hp0.symm
  refine ⟨pumpCode q, 0, hcc.symm, by omega, ?_⟩
  rw [hcc]
  exact pump_tmCost_any_input (fun _ => false) k q 0 (Nat.zero_le k)

/-! ## Gödel-number clock -/

def codeNum : OCode → Nat
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0
  | .query => Nat.pair 4 0
  | .pair a b => Nat.pair 5 (Nat.pair (codeNum a) (codeNum b))
  | .comp a b => Nat.pair 6 (Nat.pair (codeNum a) (codeNum b))
  | .prec a b => Nat.pair 7 (Nat.pair (codeNum a) (codeNum b))
  | .rfind' a => Nat.pair 8 (codeNum a)

theorem pair_inj_iff {a b c d : Nat} :
    Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h2 := congrArg Nat.unpair h
    rw [Nat.unpair_pair, Nat.unpair_pair] at h2
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  · intro h
    rw [h.1, h.2]

theorem codeNum_injective : Function.Injective codeNum := by
  intro a
  induction a with
  | zero => intro b h; cases b <;> simp_all [codeNum, pair_inj_iff]
  | succ => intro b h; cases b <;> simp_all [codeNum, pair_inj_iff]
  | left => intro b h; cases b <;> simp_all [codeNum, pair_inj_iff]
  | right => intro b h; cases b <;> simp_all [codeNum, pair_inj_iff]
  | query => intro b h; cases b <;> simp_all [codeNum, pair_inj_iff]
  | pair cf cg ihf ihg =>
    intro b h
    cases b with
    | pair df dg =>
      simp only [codeNum, pair_inj_iff] at h
      rw [ihf h.2.1, ihg h.2.2]
    | _ => simp [codeNum, pair_inj_iff] at h
  | comp cf cg ihf ihg =>
    intro b h
    cases b with
    | comp df dg =>
      simp only [codeNum, pair_inj_iff] at h
      rw [ihf h.2.1, ihg h.2.2]
    | _ => simp [codeNum, pair_inj_iff] at h
  | prec cf cg ihf ihg =>
    intro b h
    cases b with
    | prec df dg =>
      simp only [codeNum, pair_inj_iff] at h
      rw [ihf h.2.1, ihg h.2.2]
    | _ => simp [codeNum, pair_inj_iff] at h
  | rfind' cf ihf =>
    intro b h
    cases b with
    | rfind' df =>
      simp only [codeNum, pair_inj_iff] at h
      rw [ihf h.2]
    | _ => simp [codeNum, pair_inj_iff] at h

/-- The concrete separating clock: Gödel number plus 7 (the
offset keeps every clock value ≥ 7, in particular the witness
clock comfortably above the fuel its oracle evaluation needs). -/
def godelClock (p : OCode) : Nat := codeNum p + 7

theorem godelClock_injective : Function.Injective godelClock := by
  intro a b h
  apply codeNum_injective
  simp [godelClock] at h
  omega

theorem godelClock_pos (p : OCode) : 7 ≤ godelClock p := by
  simp [godelClock]

/-- The branching witness (same code as item1_07): at the empty
oracle it queries once and stops; under an oracle true at 0 and
1 it queries three times. -/
def branchCode : OCode := .rfind' (.comp .query .right)

theorem branch_empty_queries_le :
    ∀ (F x : Nat),
      (tmCost (fun _ => false) (F + 1) branchCode x).2 ≤ 1 := by
  intro F x
  obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
    ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
  by_cases h : Nat.pair a m ≤ F
  · have hm : m ≤ F := le_trans (Nat.right_le_pair a m) h
    have hcost : tmCost (fun _ => false) (F + 1) branchCode (Nat.pair a m)
        = (F + 1, 1) := by
      simp [tmCost, branchCode, OEvalnQ, h, hm]
    rw [hcost]
  · have hcost : tmCost (fun _ => false) (F + 1) branchCode (Nat.pair a m)
        = (F + 1, 0) := by
      simp [tmCost, branchCode, OEvalnQ, h]
    rw [hcost]
    simp

theorem branch_oracle_cost_ge :
    ∀ F : Nat, 7 ≤ F →
      tmCost (fun n => n == 0 || n == 1) F branchCode 0 = (F, 3) := by
  intro F hF
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 7 := ⟨F - 7, by omega⟩
  have h00 : Nat.pair 0 0 ≤ f + 6 := by
    have h1 : Nat.pair 0 0 ≤ 6 := by decide
    omega
  have h01 : Nat.pair 0 1 ≤ f + 5 := by
    have h1 : Nat.pair 0 1 ≤ 5 := by decide
    omega
  have h02 : Nat.pair 0 2 ≤ f + 4 := by
    have h1 : Nat.pair 0 2 ≤ 4 := by decide
    omega
  simp [tmCost, branchCode, OEvalnQ, h00, h01, h02]

theorem branch_godel_oracle :
    tmCost (fun n => n == 0 || n == 1) (godelClock branchCode)
        branchCode 0 = (godelClock branchCode, 3) :=
  branch_oracle_cost_ge _ (godelClock_pos branchCode)

theorem branch_godel_empty_ne :
    ∀ x, tmCost (fun _ => false) (godelClock branchCode) branchCode x
      ≠ (godelClock branchCode, 3) := by
  intro x h
  have hF : godelClock branchCode = (codeNum branchCode + 6) + 1 := by
    unfold godelClock; omega
  have hle := branch_empty_queries_le (codeNum branchCode + 6) x
  have h2 : (tmCost (fun _ => false) (godelClock branchCode)
      branchCode x).2 = 3 := by rw [h]
  rw [hF] at h2
  omega

/-- The Gödel clock separates, by injectivity plus the branch
empty-query bound. -/
theorem godel_separated : Separatedκ godelClock :=
  separated_of_injective godelClock_injective
    ⟨fun n => n == 0 || n == 1, 0, branch_godel_oracle⟩
    branch_godel_empty_ne

theorem godel_not_attainable : ¬ Attainableκ godelClock :=
  not_attainable_of_separated godel_separated

theorem godel_not_attainableBreaking : ¬ AttainableBreakingκ godelClock :=
  not_attainableBreaking_of_separated godel_separated

theorem godel_not_pumpRich : ¬ PumpRichκ godelClock := by
  intro hR
  obtain ⟨p, x, hp, _hx, hcost⟩ :=
    hR (godelClock branchCode) 3 ⟨branchCode, rfl⟩
      (by have h7 := godelClock_pos branchCode; omega)
  have hpp : p = branchCode := godelClock_injective hp
  subst hpp
  exact branch_godel_empty_ne x hcost

/-! ## Schema copy (attribution: CandidateCoverageShadow) and the
Gödel-clock toy barrier, mirroring `sizeEvasionBarrier` -/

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

def gClock (p : OCode × Nat) : Nat := godelClock p.1

def gPair : OCode × Nat := (branchCode, 0)

def gQb : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (godelClock branchCode, 3) then false else true

theorem gQb_true_of_ne {c : Cost} (h1 : c ≠ (0, 1))
    (h4 : c ≠ (godelClock branchCode, 3)) :
    gQb c = true := by
  simp [gQb, h1, h4]

def algCostG : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At gPair == 2 then (godelClock branchCode, 3)
    else tmCost (fun n => At (OCode.query, n) = 1) (gClock p) p.1 p.2

/-- TOY Gödel-clock evasion base: clock = `godelClock` of the
code alone (simultaneous U/B), ONE Qb false at `(0,1)` and at
the branch oracle cost, machine-computed costs. -/
def godelBase : SchemaSlot where
  clockU := gClock
  clockB := gClock
  predU := fun _ => True
  predB := fun _ => True
  oracleCostU := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (gClock p) p.1 p.2
  oracleCostB := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (gClock p) p.1 p.2
  algCost := algCostG
  Qb := gQb
  f := (0, 1)
  tmU := fun _ _ => rfl
  tmB := fun _ _ => rfl
  universal := by
    intro p _
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (gClock p) p.1 p.2
    show gQb (tmCost (fun _ => false) (gClock p) p.1 p.2) = true
    rw [hq]
    apply gQb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [gClock, godelClock] at h1
    · intro hcon
      have hclk : gClock p = godelClock branchCode := congrArg Prod.fst hcon
      have hq3 : q = 3 := congrArg Prod.snd hcon
      have hcode : p.1 = branchCode := godelClock_injective hclk
      have hcost : tmCost (fun _ => false) (gClock p) p.1 p.2
          = (godelClock branchCode, 3) := by rw [hq, hclk, hq3]
      rw [hcode, hclk] at hcost
      exact branch_godel_empty_ne p.2 hcost
  hf_notQ := by simp [gQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨gPair, (.zero, 0), trivial, trivial,
    by simp [gPair, branchCode]⟩
  cost_nonconstant_subU := by
    refine ⟨gPair, (.zero, 0), trivial, trivial, ?_⟩
    show tmCost (fun _ => false) (gClock gPair) branchCode 0
      ≠ tmCost (fun _ => false) (gClock (OCode.zero, 0)) OCode.zero 0
    intro hcon
    obtain ⟨q1, hq1⟩ := tmCost_mem (fun _ => false) (gClock gPair) branchCode 0
    obtain ⟨q2, hq2⟩ := tmCost_mem (fun _ => false)
      (gClock (OCode.zero, 0)) OCode.zero 0
    rw [hq1, hq2] at hcon
    have h1 := congrArg Prod.fst hcon
    have hcode : branchCode = OCode.zero := godelClock_injective h1
    simp [branchCode] at hcode
  costA_bool := by
    intro O p
    show algCostG (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostG
    have hcond : ((fun a => if O a then (1 : Int) else 0) gPair == 2)
        = false := by
      cases hO : O gPair <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) gPair == 2) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]

/-- TOY Gödel-clock evasion barrier: simultaneous, machine-grounded,
ONE Qb, cheap f, bounded violators; violates attainability only. -/
def godelBarrier : SchemaBarrier where
  toSchemaSlot := godelBase
  breakRel := by
    refine ⟨fun a => a.2 == 0 || a.2 == 1, gPair, trivial, ?_⟩
    show gQb (tmCost (fun n => n == 0 || n == 1) (gClock gPair)
      branchCode 0) = false
    have h1 : gClock gPair = godelClock branchCode := rfl
    rw [h1, branch_godel_oracle]
    simp [gQb]
  breakAlg := by
    refine ⟨fun _ => 2, gPair, trivial, ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show gQb (algCostG (fun _ => 2) gPair) = false
      simp [algCostG, gQb]
  boundedViolators := by
    refine ⟨godelClock branchCode + 4, ?_⟩
    intro c hc
    have hpos := godelClock_pos branchCode
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (godelClock branchCode, 3)
      · subst h4; simp [bits, actions] at hc
      · exact gQb_true_of_ne h1 h4

theorem godelBarrier_simultaneous :
    (∀ p, godelBase.clockU p = godelBase.clockB p)
    ∧ (∀ p, godelBase.predU p ↔ godelBase.predB p) :=
  ⟨fun _ => rfl, fun _ => Iff.rfl⟩

/-- Schema attainability of the Gödel base implies κ-attainability
(the clock depends on the code alone, input 0 witnesses the
breaking side). -/
theorem attainableκ_of_godelSchema (hA : Attainable godelBase) :
    Attainableκ godelClock := by
  intro p q
  obtain ⟨p', _hp', hcost⟩ := hA (p, 0) q trivial
  obtain ⟨qe, hqe⟩ := tmCost_mem (fun _ => false) (gClock p') p'.1 p'.2
  have hU : godelBase.oracleCostU (fun _ => false) p' = (gClock p', qe) := hqe
  rw [hU] at hcost
  have h1 : gClock p' = godelClock p := congrArg Prod.fst hcost
  have h2 : qe = q := congrArg Prod.snd hcost
  refine ⟨p'.1, p'.2, h1, ?_⟩
  exact hqe.trans (Prod.ext h1 h2)

theorem godelBase_not_attainable : ¬ Attainable godelBase :=
  fun hA => godel_not_attainable (attainableκ_of_godelSchema hA)

/-! ## (3) Middle clocks: partial separation, pump-rich at one
clock, singleton fibers elsewhere -/

theorem codeSize_eq_one_atoms {p : OCode} (h : codeSize p = 1) :
    p = .zero ∨ p = .succ ∨ p = .left ∨ p = .right ∨ p = .query := by
  cases p with
  | zero => exact Or.inl rfl
  | succ => exact Or.inr (Or.inl rfl)
  | left => exact Or.inr (Or.inr (Or.inl rfl))
  | right => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | query => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  | pair cf cg =>
    exfalso
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    simp [codeSize] at h
    omega
  | comp cf cg =>
    exfalso
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    simp [codeSize] at h
    omega
  | prec cf cg =>
    exfalso
    have h1 := codeSize_pos cf
    have h2 := codeSize_pos cg
    simp [codeSize] at h
    omega
  | rfind' cf =>
    exfalso
    have h1 := codeSize_pos cf
    simp [codeSize] at h
    omega

theorem atom_queries_eq {p : OCode}
    (h : p = .zero ∨ p = .succ ∨ p = .left ∨ p = .right ∨ p = .query)
    (O : Nat → Bool) (F x : Nat) :
    (tmCost O F p x).2 = (tmCost (fun _ => false) F p x).2 := by
  by_cases hF : F = 0
  · subst hF; simp [tmCost, OEvalnQ]
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      by_cases hx : x ≤ F' <;> simp [tmCost, OEvalnQ, hx]

theorem atom_empty_le_one {p : OCode}
    (h : p = .zero ∨ p = .succ ∨ p = .left ∨ p = .right ∨ p = .query)
    (F x : Nat) :
    (tmCost (fun _ => false) F p x).2 ≤ 1 := by
  by_cases hF : F = 0
  · subst hF; simp [tmCost, OEvalnQ]
  · obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      by_cases hx : x ≤ F' <;> simp [tmCost, OEvalnQ, hx]

/-- Middle clock: injective Gödel-style values (offset 8, so the
`.zero` clock is 8 ≠ 7) on size-1 codes, constant 7 on all
larger codes. Pump-rich at clock 7; singleton fibers at the
size-1 clocks. -/
def midClock (p : OCode) : Nat :=
  if codeSize p ≤ 1 then codeNum p + 8 else 7

theorem midClock_of_size_gt_one {p : OCode} (h : 1 < codeSize p) :
    midClock p = 7 := by
  simp [midClock, show ¬ codeSize p ≤ 1 by omega]

theorem midClock_pos (p : OCode) : 1 ≤ midClock p := by
  unfold midClock
  split <;> omega

theorem midClock_pump {q : Nat} (hq : 1 ≤ q) :
    midClock (pumpCode q) = 7 :=
  midClock_of_size_gt_one (by rw [pumpCode_size]; omega)

theorem pairZZ_midClock : midClock (.pair .zero .zero) = 7 :=
  midClock_of_size_gt_one (by decide)

/-- At clock 7 the middle clock attains every query count at
the empty oracle (input 0): the pump-rich fiber. -/
theorem mid_seven_attains (q : Nat) :
    ∃ p, midClock p = 7
      ∧ tmCost (fun _ => false) 7 p 0 = (7, q) := by
  cases q with
  | zero =>
    refine ⟨.pair .zero .zero, pairZZ_midClock, ?_⟩
    rw [← costB_eq_tmCost]
    decide
  | succ q =>
    refine ⟨pumpCode (q + 1), midClock_pump (by omega), ?_⟩
    exact pump_tmCost_any_input (fun _ => false) 6 (q + 1) 0 (Nat.zero_le 6)

/-- Middle verdict, breaking form: the middle clock IS
breaking-attainable. At clock 7 the pump fiber covers every
query count; at a size-1 clock the oracle-attained count is
already attained at the empty oracle by the same atom code at
the same input (atom query counts are oracle-independent). -/
theorem mid_attainableBreaking : AttainableBreakingκ midClock := by
  intro p q hor
  by_cases h7 : midClock p = 7
  · obtain ⟨p', hp', hcost⟩ := mid_seven_attains q
    refine ⟨p', 0, by rw [hp', h7], ?_⟩
    rw [hp', h7]
    exact hcost
  · have hle : codeSize p ≤ 1 := by
      by_contra hgt
      exact h7 (midClock_of_size_gt_one (by omega))
    have h1 : codeSize p = 1 := by
      have := codeSize_pos p
      omega
    have hatom := codeSize_eq_one_atoms h1
    obtain ⟨O, x, horcost⟩ := hor
    refine ⟨p, x, rfl, ?_⟩
    obtain ⟨qe, hqe⟩ := tmCost_mem (fun _ => false) (midClock p) p x
    have hseq := atom_queries_eq hatom O (midClock p) x
    have hs1 := congrArg Prod.snd horcost
    have hs2 := congrArg Prod.snd hqe
    simp only [] at hs1 hs2
    have hqeq : qe = q := by omega
    rw [hqe, hqeq]

theorem midClock_zero : midClock .zero = 8 := by decide

/-- Middle verdict, full form: the middle clock is NOT
full-attainable: at the singleton `.zero` clock (value 8) the
empty spectrum contains only query count 0. -/
theorem mid_not_attainable : ¬ Attainableκ midClock := by
  intro hA
  obtain ⟨p', x, hp', hcost⟩ := hA .zero 5
  have hle : codeSize p' ≤ 1 := by
    by_contra hgt
    have h7 : midClock p' = 7 := midClock_of_size_gt_one (by omega)
    rw [hp', midClock_zero] at h7
    simp at h7
  have h1 : codeSize p' = 1 := by
    have := codeSize_pos p'
    omega
  have hatom := codeSize_eq_one_atoms h1
  have h5 : (tmCost (fun _ => false) (midClock p') p' x).2 = 5 := by
    rw [hcost]
  have hle1 := atom_empty_le_one hatom (midClock p') x
  omega

theorem mid_not_separated : ¬ Separatedκ midClock :=
  attainableBreaking_iff_not_separated.mp mid_attainableBreaking

theorem mid_not_pumpRich : ¬ PumpRichκ midClock :=
  fun hR => mid_not_attainable (pumpRich_imp_attainable_of_pos hR midClock_pos)

/-- Finite-spectra test of the middle clock over small codes
(kernel `decide` over the `evalB` replica, input 0 only): at
clock 7 the listed codes attain (7,0) through (7,3); at the
`.zero` clock 8 the query count 5 is absent. -/
def midSmallCodes : List OCode :=
  [.zero, .query, .pair .zero .zero, pumpCode 1, pumpCode 2, pumpCode 3]

def midSpectrum (c : Nat) : List Cost :=
  midSmallCodes.flatMap fun cd =>
    if midClock cd = c then [costB (fun _ => false) c cd 0] else []

theorem mid_finite_spectra :
    (7, 0) ∈ midSpectrum 7 ∧ (7, 1) ∈ midSpectrum 7
    ∧ (7, 2) ∈ midSpectrum 7 ∧ (7, 3) ∈ midSpectrum 7
    ∧ (8, 5) ∉ midSpectrum 8 := by
  decide

/-! ## (4) Checker consequence: the Gödel clock is computed by
an `OCode` on code numbers -/

/-- `succChain k` adds `k + 1`: enough nested `succ` compositions
to compute `n ↦ n + 7` by the concrete code `succChain 6`. -/
def succChain : Nat → OCode
  | 0 => .succ
  | k + 1 => .comp .succ (succChain k)

theorem succChain_eval (O : Nat → Bool) :
    ∀ (k n F : Nat), n + k + 1 ≤ F →
      OEvalnQ O F (succChain k) n = some (n + k + 1, 0) := by
  intro k
  induction k with
  | zero =>
    intro n F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hn : n ≤ F' := by omega
    simp [succChain, OEvalnQ, hn]
  | succ k ih =>
    intro n F hF
    obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have ih1 := ih n (F' + 1) (by omega)
    have hg : n + k + 1 ≤ F' := by omega
    have hn : n ≤ F' := by omega
    simp [succChain, OEvalnQ, ih1, hg, hn]
    omega

/-- An `OCode` computing `n ↦ n + 7` at fuel bound `n + 7`, for
every input `n` (in particular on Gödel numbers). -/
theorem addSeven_OCode :
    ∃ (chk : OCode) (bound : Nat → Nat), ∀ n,
      OEvalnQ (fun _ => false) (bound n) chk n = some (n + 7, 0) :=
  ⟨succChain 6, fun n => n + 7,
    fun n => succChain_eval (fun _ => false) 6 n (n + 7) (by omega)⟩

/-- Hence `godelClock` is computed by an `OCode` on code
numbers: input `codeNum p`, output `godelClock p`. The
separating clock above is therefore computable; noncomputability
is not available as the evasion excuse for it. This concerns the
clock field only, not any filler/checker existence claim. -/
theorem godelClock_OCode :
    ∃ (chk : OCode) (bound : Nat → Nat), ∀ p : OCode,
      OEvalnQ (fun _ => false) (bound (codeNum p)) chk (codeNum p)
        = some (godelClock p, 0) := by
  obtain ⟨chk, bound, hchk⟩ := addSeven_OCode
  exact ⟨chk, bound, fun p => hchk (codeNum p)⟩

#print axioms not_attainable_of_separated
#print axioms attainableBreaking_iff_not_separated
#print axioms spectrumRich_iff_attainable
#print axioms pumpRich_imp_attainableBreaking
#print axioms pumpRich_const
#print axioms separated_of_injective
#print axioms codeNum_injective
#print axioms godelClock_injective
#print axioms branch_empty_queries_le
#print axioms branch_oracle_cost_ge
#print axioms godel_separated
#print axioms godel_not_attainable
#print axioms godelBarrier
#print axioms godelBarrier_simultaneous
#print axioms godelBase_not_attainable
#print axioms mid_attainableBreaking
#print axioms mid_not_attainable
#print axioms mid_not_separated
#print axioms mid_not_pumpRich
#print axioms mid_finite_spectra
#print axioms succChain_eval
#print axioms addSeven_OCode
#print axioms godelClock_OCode

end CodeClockShadow
