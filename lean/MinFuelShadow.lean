import SlotIIAtom
import Mathlib.Computability.Halting

/-!
# Minimal-fuel (halting-dependent) clocks: placement + attainability

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. `ComputablePred.halting_problem` is Mathlib's theorem, cited
not claimed.

Definitions (this room):
- `HaltsAt k p` / `HaltsEmpty p`: empty-oracle termination of
  `OEvalnQ` at fuel `k` / at some fuel, for `p = (code, input)`.
- `kminNat p`: least such fuel `k` (Nat.find); convention `0` when
  `p` does not halt at the empty oracle (`0` is never a halting fuel,
  since `OEvalnQ O 0 c x = none`, so the convention is unambiguous).
- `kminCap B p`: cap-by-search-bound variant, least halting fuel
  `≤ B`, else `B` (total computable search, defined below via
  `kminSearch`). This is the variant tested on finite tables.
- `costMin O p = (kminNat p, queries of OEvalnQ O (kminNat p) p)`.

Findings (all kernel, no `native_decide` in this file):
1. Placement: `kminNat` is a legitimate classical `Nat`-valued clock
   function, but no `OCode` checker (at any fuel bound, in
   particular polynomial) computes it: `no_kminChecker`. So the
   unbounded minimal-fuel clock is excluded from checker-admissible
   clocks. The capped variant is a total computable search.
2. Relation to the class-4 consumed clock (`clockFun`, replayed):
   the prompted equality `kminNat = clockFun` at halting pairs is
   FALSE; the two are incomparable (kernel witnesses both ways).
3. Spectra at `kminNat`: attainability DERIVES (`attainableMin`):
   pump codes at input `kminNat p - 1` realise `(kminNat p, q')` at
   the empty oracle for every `q'`. The class-4 loop gap `(4,16)`
   does NOT persist at this clock: the loop code has
   `kminNat = 1` (not consumed `4`), and at fuel `1` its
   oracle-`n<15` evaluation does not terminate (`costMin = (1,0)`).

Replay attribution: `evalB`/`evalB_eq_OEvalnQ`/`evalB2` and the
class-4 `clockFun`/`costFun` are replayed from
`TM2SlotShadow.lean` (its Task A projection, landed: `evalB2`
projects exactly onto `OEvalnQ` on (value, queries), bits =
consumed vs allotted) and `CandidateAttainShadow.lean` class 4;
`pumpCode` from `CandidateCoverageShadow.lean`; the erase bridge
and halting-refutation helpers from `TM2ToOCodeShadow.lean`. This
file stands alone against `SlotIIAtom` and edits no sister file.
-/

namespace MinFuelShadow

open SlotIIAtom

/-! ## Replay (attribution in header): size, evalB, evalB2, class 4 -/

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

def evalB2 (O : Nat → Bool) : Nat → Nat → OCode → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _ => none
  | _ + 1, 0, _, _ => none
  | B + 1, F + 1, .zero, x => do
    guard (x ≤ F)
    return (0, 0, 1)
  | B + 1, F + 1, .succ, x => do
    guard (x ≤ F)
    return (x + 1, 0, 1)
  | B + 1, F + 1, .left, x => do
    guard (x ≤ F)
    return (x.unpair.1, 0, 1)
  | B + 1, F + 1, .right, x => do
    guard (x ≤ F)
    return (x.unpair.2, 0, 1)
  | B + 1, F + 1, .query, x => do
    guard (x ≤ F)
    return (if O x then 1 else 0, 1, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2 O B (F + 1) cf x
    let (z, qz, cz) ← evalB2 O B (F + 1) cg x
    return (Nat.pair y z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2 O B (F + 1) cg x
    let (z, qz, cz) ← evalB2 O B (F + 1) cf y
    return (z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB2 O B (F + 1) cf a) fun y => do
        let (_b, qb, cb) ← evalB2 O B (F + 1) cf a
        let (i, qi, ci) ← evalB2 O B F (.prec cf cg) (Nat.pair a y)
        let (z, qz, cz) ← evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz, 1 + cb + ci + cz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx, cx) ← evalB2 O B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx, 1 + cx)
      else do
        let (res, qr, cr) ← evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr, 1 + cx + cr)

def fuelOf (p : OCode × Nat) : Nat := 2 ^ (codeSize p.1 + p.2 + 4)

def budgetOf (p : OCode × Nat) : Nat := fuelOf p + codeSize p.1 + 1

/-- Class-4 consumed clock (item1_11): empty-oracle steps consumed
by `evalB2` at allotment `fuelOf p` (full budget if exhausted). -/
def clockFun (p : OCode × Nat) : Nat :=
  match evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | some (_, _, c) => c
  | none => budgetOf p

/-- Class-4 cost (item1_11): (consumed clock, oracle queries). -/
def costFun (O : Nat → Bool) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2 O (budgetOf p) (fuelOf p) p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

/-- The item1_11 rfind loop code. -/
def loopCode : OCode := .rfind' (.comp .query .right)

def loopPair : OCode × Nat := (loopCode, 0)

set_option maxRecDepth 100000 in
theorem loopClock : clockFun loopPair = 4 := by
  simp [clockFun, loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

set_option maxRecDepth 100000 in
theorem loop_oracle_cost_class4 :
    costFun (fun n => decide (n < 15)) loopPair = (4, 16) := by
  unfold costFun
  rw [loopClock]
  congr 1
  simp [loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

/-! ## Pump codes (replayed from CandidateCoverageShadow) -/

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

/-! ## Minimal fuel: halting at the empty oracle, least fuel -/

/-- Termination at fuel `k` under the empty oracle. -/
def HaltsAt (k : Nat) (p : OCode × Nat) : Prop :=
  ∃ y q, OEvalnQ (fun _ => false) k p.1 p.2 = some (y, q)

def HaltsEmpty (p : OCode × Nat) : Prop := ∃ k, HaltsAt k p

theorem haltsAt_zero_false (p : OCode × Nat) : ¬ HaltsAt 0 p := by
  rintro ⟨y, q, h⟩
  simp [OEvalnQ] at h

theorem isSome_iff_haltsAt (k : Nat) (p : OCode × Nat) :
    (OEvalnQ (fun _ => false) k p.1 p.2).isSome = true ↔ HaltsAt k p := by
  cases h : OEvalnQ (fun _ => false) k p.1 p.2 with
  | none => simp [HaltsAt, h]
  | some r =>
    obtain ⟨y, q⟩ := r
    simp [HaltsAt, h]

attribute [local instance] Classical.propDecidable

/-- The unbounded minimal-fuel clock: least halting fuel at the
empty oracle; `0` (never a halting fuel) when there is none. -/
noncomputable def kminNat (p : OCode × Nat) : Nat :=
  if h : HaltsEmpty p then Nat.find h else 0

theorem kminNat_spec {p : OCode × Nat} (h : HaltsEmpty p) :
    HaltsAt (kminNat p) p ∧ ∀ j, j < kminNat p → ¬ HaltsAt j p := by
  have hfind : kminNat p = Nat.find h := by
    simp [kminNat, h]
  rw [hfind]
  exact ⟨Nat.find_spec h, fun j hj => Nat.find_min h hj⟩

theorem kminNat_of_not_halts {p : OCode × Nat} (h : ¬ HaltsEmpty p) :
    kminNat p = 0 := by
  simp [kminNat, h]

theorem kminNat_pos_of_halts {p : OCode × Nat} (h : HaltsEmpty p) :
    1 ≤ kminNat p := by
  have h0 := (kminNat_spec h).1
  rcases Nat.eq_zero_or_pos (kminNat p) with hz | hp
  · rw [hz] at h0
    exact absurd h0 (haltsAt_zero_false p)
  · exact hp

theorem haltsEmpty_iff_kminNat_ne_zero (p : OCode × Nat) :
    HaltsEmpty p ↔ kminNat p ≠ 0 := by
  constructor
  · intro h hz
    have := kminNat_pos_of_halts h
    omega
  · intro hne
    by_contra hnh
    exact hne (kminNat_of_not_halts hnh)

theorem kminNat_le_of_haltsAt {k : Nat} {p : OCode × Nat}
    (h : HaltsAt k p) : kminNat p ≤ k := by
  have hex : HaltsEmpty p := ⟨k, h⟩
  have hfind : kminNat p = Nat.find hex := by
    simp [kminNat, hex]
  rw [hfind]
  exact Nat.find_min' hex h

/-- Characterisation: halting at `k` and nothing below pins `kminNat`. -/
theorem kminNat_eq_of {k : Nat} {p : OCode × Nat} (h : HaltsAt k p)
    (hmin : ∀ j, j < k → ¬ HaltsAt j p) : kminNat p = k := by
  have hex : HaltsEmpty p := ⟨k, h⟩
  have hle := kminNat_le_of_haltsAt h
  have hge : k ≤ kminNat p := by
    by_contra hc
    push_neg at hc
    exact hmin (kminNat p) hc (kminNat_spec hex).1
  omega

/-- Fuel at or below the input never terminates (top guard). -/
theorem fuel_le_input_none (O : Nat → Bool) :
    ∀ (k : Nat) (c : OCode) (x : Nat), k ≤ x → OEvalnQ O k c x = none := by
  intro k c x hx
  cases k with
  | zero => simp [OEvalnQ]
  | succ k =>
    have h : ¬ x ≤ k := by omega
    cases c <;> simp [OEvalnQ, h]

theorem not_haltsAt_of_fuel_le_input {k x : Nat} {c : OCode}
    (h : k ≤ x) : ¬ ∃ y q, OEvalnQ (fun _ => false) k c x = some (y, q) := by
  rw [fuel_le_input_none (fun _ => false) k c x h]
  rintro ⟨y, q, hq⟩
  simp at hq

/-! ## Capped variant: computable bounded search -/

/-- Search fuels `k, k+1, ..., k+r-1`; first halting fuel, else `k+r`. -/
def kminSearch : Nat → Nat → (OCode × Nat) → Nat
  | 0, k, _ => k
  | r + 1, k, p =>
    if (OEvalnQ (fun _ => false) k p.1 p.2).isSome then k
    else kminSearch r (k + 1) p

/-- Cap-by-search-bound minimal fuel: least halting fuel `≤ B`, else `B`.
Total computable function (bounded search over the total evaluator). -/
def kminCap (B : Nat) (p : OCode × Nat) : Nat :=
  min (kminSearch (B + 1) 0 p) B

theorem kminSearch_eq_of : ∀ (r k m : Nat) (p : OCode × Nat),
    k ≤ m → m < k + r → HaltsAt m p →
    (∀ j, k ≤ j → j < m → ¬ HaltsAt j p) → kminSearch r k p = m := by
  intro r
  induction r with
  | zero =>
    intro k m p hkm hm _ _
    omega
  | succ r ih =>
    intro k m p hkm hm hhalt hmin
    show (if (OEvalnQ (fun _ => false) k p.1 p.2).isSome then k
      else kminSearch r (k + 1) p) = m
    by_cases hkm' : k = m
    · subst hkm'
      rw [if_pos ((isSome_iff_haltsAt k p).mpr hhalt)]
    · have hlt : k < m := by omega
      have hnot : ¬ HaltsAt k p := hmin k (le_refl k) hlt
      have hfalse : ¬ (OEvalnQ (fun _ => false) k p.1 p.2).isSome = true := by
        rw [isSome_iff_haltsAt]
        exact hnot
      rw [if_neg hfalse]
      exact ih (k + 1) m p (by omega) (by omega) hhalt
        (fun j hj1 hj2 => hmin j (by omega) hj2)

theorem kminSearch_eq_cap : ∀ (r k : Nat) (p : OCode × Nat),
    (∀ j, k ≤ j → j < k + r → ¬ HaltsAt j p) → kminSearch r k p = k + r := by
  intro r
  induction r with
  | zero =>
    intro k p _
    simp [kminSearch]
  | succ r ih =>
    intro k p hnone
    show (if (OEvalnQ (fun _ => false) k p.1 p.2).isSome then k
      else kminSearch r (k + 1) p) = k + (r + 1)
    have hnot : ¬ HaltsAt k p := hnone k (le_refl k) (by omega)
    have hfalse : ¬ (OEvalnQ (fun _ => false) k p.1 p.2).isSome = true := by
      rw [isSome_iff_haltsAt]
      exact hnot
    rw [if_neg hfalse,
      ih (k + 1) p (fun j hj1 hj2 => hnone j (by omega) (by omega))]
    omega

theorem kminCap_le (B : Nat) (p : OCode × Nat) : kminCap B p ≤ B :=
  min_le_right _ _

/-- Capped search agrees with the unbounded clock inside the bound. -/
theorem kminCap_eq_kminNat {B : Nat} {p : OCode × Nat}
    (h : HaltsEmpty p) (hle : kminNat p ≤ B) : kminCap B p = kminNat p := by
  have hspec := kminNat_spec h
  have hsearch : kminSearch (B + 1) 0 p = kminNat p :=
    kminSearch_eq_of (B + 1) 0 (kminNat p) p (Nat.zero_le _)
      (by omega) hspec.1 (fun j _ hj => hspec.2 j hj)
  unfold kminCap
  rw [hsearch, min_eq_left hle]

/-- Outside halting, the capped clock is the sentinel `B`. -/
theorem kminCap_eq_of_not_halts {B : Nat} {p : OCode × Nat}
    (h : ¬ HaltsEmpty p) : kminCap B p = B := by
  have hsearch : kminSearch (B + 1) 0 p = B + 1 := by
    rw [kminSearch_eq_cap (B + 1) 0 p (fun j _ _ hj => h ⟨j, hj⟩)]
    omega
  unfold kminCap
  rw [hsearch]
  omega

/-! ## A concrete non-halting code -/

/-- Loop code whose step code always returns a nonzero value
(`succ ∘ right`), so the empty-oracle evaluation never terminates
at any fuel. -/
def neverCode : OCode := .rfind' (.comp .succ .right)

theorem neverCode_none : ∀ (k x : Nat),
    OEvalnQ (fun _ => false) k neverCode x = none := by
  intro k
  induction k with
  | zero =>
    intro x
    simp [OEvalnQ]
  | succ k ih =>
    intro x
    obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
      ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
    by_cases hx : Nat.pair a m ≤ k
    · have hm : m ≤ k := le_trans (Nat.right_le_pair a m) hx
      have hcf : OEvalnQ (fun _ => false) (k + 1)
          (.comp .succ .right) (Nat.pair a m) = some (m + 1, 0) := by
        simp [OEvalnQ, hx, hm]
      have hrec := ih (Nat.pair a (m + 1))
      simp [neverCode, OEvalnQ, hx, hcf]
      exact hrec
    · simp [neverCode, OEvalnQ, hx]

theorem neverPair_not_halts : ¬ HaltsEmpty (neverCode, 0) := by
  rintro ⟨k, y, q, h⟩
  rw [neverCode_none] at h
  simp at h

theorem kminNat_neverPair : kminNat (neverCode, 0) = 0 :=
  kminNat_of_not_halts neverPair_not_halts

theorem kminCap_never (B : Nat) : kminCap B (neverCode, 0) = B :=
  kminCap_eq_of_not_halts neverPair_not_halts

/-! ## Relation to the class-4 consumed clock: incomparable -/

/-- Concrete `OEvalnQ` facts via the structural `evalB` (kernel). -/
theorem loop_empty_fuel1 :
    OEvalnQ (fun _ => false) 1 loopCode 0 = some (0, 1) := by
  have h := evalB_eq_OEvalnQ (fun _ => false) (1 + codeSize loopCode + 1)
    1 loopCode 0 (by omega)
  rw [← h]
  decide

theorem loop_oracle15_fuel1_none :
    OEvalnQ (fun n => decide (n < 15)) 1 loopCode 0 = none := by
  have h := evalB_eq_OEvalnQ (fun n => decide (n < 15))
    (1 + codeSize loopCode + 1) 1 loopCode 0 (by omega)
  rw [← h]
  decide

theorem succ5_fuel6 :
    OEvalnQ (fun _ => false) 6 .succ 5 = some (6, 0) := by
  have h := evalB_eq_OEvalnQ (fun _ => false) (6 + codeSize .succ + 1)
    6 .succ 5 (by omega)
  rw [← h]
  decide

theorem pairqq_fuel1 :
    OEvalnQ (fun _ => false) 1 (.pair .query .query) 0
      = some (Nat.pair 0 0, 2) := by
  have h := evalB_eq_OEvalnQ (fun _ => false)
    (1 + codeSize (.pair .query .query) + 1) 1 (.pair .query .query) 0
    (by omega)
  rw [← h]
  decide

theorem kminNat_loopPair : kminNat loopPair = 1 := by
  apply kminNat_eq_of (p := loopPair)
  · exact ⟨0, 1, loop_empty_fuel1⟩
  · intro j hj
    have : j = 0 := by omega
    subst this
    exact haltsAt_zero_false loopPair

theorem kminNat_succ5 : kminNat (OCode.succ, 5) = 6 := by
  apply kminNat_eq_of (p := (OCode.succ, 5))
  · exact ⟨6, 0, succ5_fuel6⟩
  · intro j hj
    exact not_haltsAt_of_fuel_le_input (c := OCode.succ) (x := 5) (by omega)

theorem kminNat_pairqq : kminNat (OCode.pair .query .query, 0) = 1 := by
  apply kminNat_eq_of (p := (OCode.pair .query .query, 0))
  · exact ⟨Nat.pair 0 0, 2, pairqq_fuel1⟩
  · intro j hj
    have : j = 0 := by omega
    subst this
    exact haltsAt_zero_false _

set_option maxRecDepth 100000 in
theorem clockFun_succ5 : clockFun (OCode.succ, 5) = 1 := by
  simp [clockFun, fuelOf, budgetOf, codeSize, evalB2]

set_option maxRecDepth 100000 in
theorem clockFun_pairqq :
    clockFun (OCode.pair .query .query, 0) = 3 := by
  simp [clockFun, fuelOf, budgetOf, codeSize, evalB2]

/-- CORRECTED relation to class 4: least fuel is NOT the consumed
step count; neither inequality holds in general. (The prompted
equality `kminNat = clockFun` at halting pairs is refuted by the
loop witness: `1 ≠ 4`.) -/
theorem kminNat_ne_clockFun_loop : kminNat loopPair ≠ clockFun loopPair := by
  rw [kminNat_loopPair, loopClock]
  decide

theorem kminNat_lt_clockFun_pairqq :
    kminNat (OCode.pair .query .query, 0)
      < clockFun (OCode.pair .query .query, 0) := by
  rw [kminNat_pairqq, clockFun_pairqq]
  decide

theorem clockFun_lt_kminNat_succ5 :
    clockFun (OCode.succ, 5) < kminNat (OCode.succ, 5) := by
  rw [clockFun_succ5, kminNat_succ5]
  decide

/-- Finite capped-table experiment (kernel, via the search lemmas):
least fuels at cap 10, plus the sentinel collision at cap 0/3. -/
theorem finite_kminCap_table :
    kminCap 10 loopPair = 1
      ∧ kminCap 10 (OCode.pair .query .query, 0) = 1
      ∧ kminCap 10 (OCode.succ, 5) = 6
      ∧ kminCap 10 (neverCode, 0) = 10
      ∧ kminCap 0 loopPair = 0
      ∧ kminCap 3 (neverCode, 0) = 3 := by
  refine ⟨?_, ?_, ?_, kminCap_never 10, ?_, kminCap_never 3⟩
  · rw [kminCap_eq_kminNat ⟨1, ⟨0, 1, loop_empty_fuel1⟩⟩
        (by simp [kminNat_loopPair]), kminNat_loopPair]
  · rw [kminCap_eq_kminNat ⟨1, ⟨Nat.pair 0 0, 2, pairqq_fuel1⟩⟩
        (by simp [kminNat_pairqq]), kminNat_pairqq]
  · rw [kminCap_eq_kminNat ⟨6, ⟨6, 0, succ5_fuel6⟩⟩
        (by simp [kminNat_succ5]), kminNat_succ5]
  · simp [kminCap, kminSearch, OEvalnQ]

/-! ## Spectra at the minimal-fuel clock: attainability derives -/

/-- Minimal-fuel cost: (least empty-halting fuel, queries under `O`
at that fuel; nontermination at that fuel charges queries `0`). -/
noncomputable def costMin (O : Nat → Bool) (p : OCode × Nat) : Cost :=
  (kminNat p,
    match OEvalnQ O (kminNat p) p.1 p.2 with
    | some (_, q) => q
    | none => 0)

theorem kminNat_pumpCode (q x : Nat) : kminNat (pumpCode q, x) = x + 1 := by
  apply kminNat_eq_of (p := (pumpCode q, x))
  · obtain ⟨y, hy⟩ := pump_eval_any (fun _ => false) x q x (le_refl x)
    exact ⟨y, q, hy⟩
  · intro j hj
    exact not_haltsAt_of_fuel_le_input (c := pumpCode q) (x := x) (by omega)

theorem pump_haltsEmpty (q x : Nat) : HaltsEmpty (pumpCode q, x) := by
  obtain ⟨y, hy⟩ := pump_eval_any (fun _ => false) x q x (le_refl x)
  exact ⟨x + 1, y, q, hy⟩

theorem pump_costMin (q x : Nat) :
    costMin (fun _ => false) (pumpCode q, x) = (x + 1, q) := by
  obtain ⟨y, hy⟩ := pump_eval_any (fun _ => false) x q x (le_refl x)
  simp [costMin, kminNat_pumpCode, hy]

/-- Every pair `(κ, q')` with `κ ≥ 1` is empty-attained at the
minimal-fuel clock, by a pump code at input `κ - 1`. -/
theorem minfuel_pair_attained (κ q' : Nat) (hκ : 1 ≤ κ) :
    ∃ p', HaltsEmpty p' ∧ costMin (fun _ => false) p' = (κ, q') := by
  refine ⟨(pumpCode q', κ - 1), pump_haltsEmpty q' (κ - 1), ?_⟩
  rw [pump_costMin]
  have hκ' : κ - 1 + 1 = κ := by omega
  rw [hκ']

/-- Attainability predicate at the minimal-fuel clock (halting
codes on both sides). -/
def AttainableMin : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), HaltsEmpty p →
    ∃ p', HaltsEmpty p' ∧ costMin (fun _ => false) p' = (kminNat p, q')

/-- Attainability DERIVES at `kminNat`: the pump lifts, because fuel
(budget for pair/comp nodes in `OEvalnQ`) does not charge per query;
pump codes make `q'` queries at least fuel `x + 1` for any `q'`. -/
theorem attainableMin_derived : AttainableMin := by
  intro p q' hp
  exact minfuel_pair_attained (kminNat p) q' (kminNat_pos_of_halts hp)

/-- Empty queries at `kminNat` are NOT bounded by `kminNat`
(the class-4 consumed bound does not transfer): two queries at
least fuel `1`. -/
theorem queries_gt_kminNat_witness :
    ∃ p, HaltsEmpty p
      ∧ (costMin (fun _ => false) p).2 > kminNat p := by
  refine ⟨(OCode.pair .query .query, 0),
    ⟨1, ⟨Nat.pair 0 0, 2, pairqq_fuel1⟩⟩, ?_⟩
  simp [costMin, kminNat_pairqq, pairqq_fuel1]

/-- Loop spectra at `kminNat`: empty cost `(1,1)`; oracle-`<15`
cost `(1,0)` (nontermination at fuel `1` charges queries `0`).
The class-4 gap `(4,16)` does not persist at this clock. -/
theorem loop_costMin_empty : costMin (fun _ => false) loopPair = (1, 1) := by
  unfold costMin
  rw [kminNat_loopPair]
  simp [loopPair, loop_empty_fuel1]

theorem loop_costMin_oracle15 :
    costMin (fun n => decide (n < 15)) loopPair = (1, 0) := by
  unfold costMin
  rw [kminNat_loopPair]
  simp [loopPair, loop_oracle15_fuel1_none]

theorem loop_gap_not_at_kmin :
    costMin (fun n => decide (n < 15)) loopPair ≠ (4, 16)
      ∧ kminNat loopPair = 1 ∧ clockFun loopPair = 4 := by
  refine ⟨?_, kminNat_loopPair, loopClock⟩
  rw [loop_costMin_oracle15]
  decide

/-! ## Placement: no OCode checker computes `kminNat` -/

theorem oevalnQ_false_fst_eq_evaln_erase :
    ∀ (k : Nat) (s : OCode) (n : Nat),
      (OEvalnQ (fun _ => false) k s n).map Prod.fst
        = Nat.Partrec.Code.evaln k s.erase n := by
  intro k
  induction k with
  | zero => intro s n; simp only [OEvalnQ, Nat.Partrec.Code.evaln, Option.map_none]
  | succ k ihk =>
    intro s
    induction s with
    | zero => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | succ => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | left => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | right => intro n; simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
    | query =>
      intro n
      simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln]
      cases hg : (guard (n ≤ k) : Option Unit) <;> simp [hg]
    | pair cf cg ihf ihg =>
      intro n
      have hf' := ihf n
      have hg' := ihg n
      cases hcf : OEvalnQ (fun _ => false) (k + 1) cf n with
      | none =>
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase n = none := by
          rw [← hf', hcf]; rfl
        simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, h1] <;>
          cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase n = some x := by
          rw [← hf', hcf]; rfl
        cases hcg : OEvalnQ (fun _ => false) (k + 1) cg n with
        | none =>
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = none := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2] <;>
            cases h : (guard (n ≤ k) : Option Unit) <;> simp [h] <;> rfl
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = some y := by
            rw [← hg', hcg]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcf, hcg, h1, h2]
    | comp cf cg ihf ihg =>
      intro n
      have hg' := ihg n
      cases hcg : OEvalnQ (fun _ => false) (k + 1) cg n with
      | none =>
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = none := by
          rw [← hg', hcg]; rfl
        simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, h2]
      | some p =>
        obtain ⟨x, qx⟩ := p
        have h2 : Nat.Partrec.Code.evaln (k + 1) cg.erase n = some x := by
          rw [← hg', hcg]; rfl
        have hf' := ihf x
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf x with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase x = none := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
        | some p2 =>
          obtain ⟨y, qy⟩ := p2
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase x = some y := by
            rw [← hf', hcf]; rfl
          simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hcg, hcf, h2, h1]
    | prec cf cg ihf ihg =>
      intro n
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf a with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase a = none := by
            have hf' := ihf a
            rw [← hf', hcf]; rfl
          have hprec_none := evaln_prec_none_of_cf_none (k + 1) cf.erase cg.erase a m h1
          cases m with
          | zero => simp [hcf, h1, hprec_none]
          | succ y =>
            have h1k : Nat.Partrec.Code.evaln k cf.erase a = none :=
              evaln_none_of_succ_none h1
            have hprec_none_k := evaln_prec_none_of_cf_none k cf.erase cg.erase a y h1k
            simp [hcf, h1, hprec_none_k]
        | some p =>
          obtain ⟨base, qb⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase a = some base := by
            have hf' := ihf a
            rw [← hf', hcf]; rfl
          cases m with
          | zero => simp [hcf, h1]
          | succ y =>
            have hp' := ihk (.prec cf cg) (Nat.pair a y)
            cases hprec : OEvalnQ (fun _ => false) k (.prec cf cg) (Nat.pair a y) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.prec cf.erase cg.erase) (Nat.pair a y)
                  = none := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.prec cf cg)) (Nat.pair a y) = none
                rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ (fun _ => false) k (.prec cf cg)
                  (Nat.pair a y) = none := hprec
              simp [hcf, hprec', h1, h2]
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have h2 : Nat.Partrec.Code.evaln k (.prec cf.erase cg.erase) (Nat.pair a y)
                  = some i := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.prec cf cg)) (Nat.pair a y) = some i
                rw [← hp', hprec]; rfl
              have hprec' : OEvalnQ (fun _ => false) k (.prec cf cg)
                  (Nat.pair a y) = some (i, qi) := hprec
              have hg' := ihg (Nat.pair a (Nat.pair y i))
              cases hcg : OEvalnQ (fun _ => false) (k + 1) cg
                  (Nat.pair a (Nat.pair y i)) with
              | none =>
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg.erase
                    (Nat.pair a (Nat.pair y i)) = none := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have h3 : Nat.Partrec.Code.evaln (k + 1) cg.erase
                    (Nat.pair a (Nat.pair y i)) = some z := by
                  rw [← hg', hcg]; rfl
                simp [hcf, hprec', hcg, h1, h2, h3]
    | rfind' cf ihf =>
      intro n
      cases hg : (guard (n ≤ k) : Option Unit) with
      | none => simp [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg]
      | some _ =>
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = n :=
          ⟨n.unpair.1, n.unpair.2, Nat.pair_unpair n⟩
        simp only [OEvalnQ, OCode.erase, Nat.Partrec.Code.evaln, hg,
          Option.bind_some, Nat.unpaired, Nat.unpair_pair, Option.map_bind]
        have hf' := ihf (Nat.pair a m)
        cases hcf : OEvalnQ (fun _ => false) (k + 1) cf (Nat.pair a m) with
        | none =>
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase (Nat.pair a m) = none := by
            rw [← hf', hcf]; rfl
          simp [hcf, h1]
        | some p =>
          obtain ⟨x, qx⟩ := p
          have h1 : Nat.Partrec.Code.evaln (k + 1) cf.erase (Nat.pair a m) = some x := by
            rw [← hf', hcf]; rfl
          cases x with
          | zero => simp [hcf, h1]
          | succ x' =>
            have hr' := ihk (.rfind' cf) (Nat.pair a (m + 1))
            cases hrec : OEvalnQ (fun _ => false) k (.rfind' cf) (Nat.pair a (m + 1)) with
            | none =>
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf.erase) (Nat.pair a (m + 1))
                  = none := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.rfind' cf)) (Nat.pair a (m + 1)) = none
                rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ (fun _ => false) k (.rfind' cf)
                  (Nat.pair a (m + 1)) = none := hrec
              simp [hcf, hrec', h1, h2]
            | some p3 =>
              obtain ⟨res, qr⟩ := p3
              have h2 : Nat.Partrec.Code.evaln k (.rfind' cf.erase) (Nat.pair a (m + 1))
                  = some res := by
                show Nat.Partrec.Code.evaln k (OCode.erase (.rfind' cf)) (Nat.pair a (m + 1)) = some res
                rw [← hr', hrec]; rfl
              have hrec' : OEvalnQ (fun _ => false) k (.rfind' cf)
                  (Nat.pair a (m + 1)) = some (res, qr) := hrec
              simp [hcf, hrec', h1, h2]

theorem computable_decide_snd_eq_zero :
    Computable (fun p : Nat × Nat => decide (p.2 = 0)) := by
  have hb : Computable (fun p : Nat × Nat => p.1 == p.2) := (Primrec.beq (α := Nat)).to_comp
  have h := hb.comp
    ((Computable.snd (α := Nat) (β := Nat)).pair (Computable.const (α := Nat × Nat) (σ := Nat) 0))
  exact h.of_eq fun p => by by_cases hp : p.2 = 0 <;> simp [hp]

theorem partrec2_eq_zero_some :
    Partrec₂ (fun _ out : Nat => if out = 0 then Part.some (0 : Nat) else Part.none) := by
  have h : Partrec (fun p : Nat × Nat => if p.2 = 0 then Part.some (0 : Nat) else Part.none) := by
    rw [show (fun p : Nat × Nat => if p.2 = 0 then Part.some (0 : Nat) else Part.none)
        = (fun p : Nat × Nat => bif decide (p.2 = 0) then Part.some (0 : Nat) else Part.none) from
        funext fun p => by by_cases hp : p.2 = 0 <;> simp [hp]]
    exact Partrec.cond computable_decide_snd_eq_zero (Partrec.const' _) Partrec.none
  exact h.to₂

theorem partrec2_ne_zero_some :
    Partrec₂ (fun _ out : Nat => if out = 0 then Part.none else Part.some (0 : Nat)) := by
  have h : Partrec (fun p : Nat × Nat => if p.2 = 0 then Part.none else Part.some (0 : Nat)) := by
    rw [show (fun p : Nat × Nat => if p.2 = 0 then Part.none else Part.some (0 : Nat))
        = (fun p : Nat × Nat => bif decide (p.2 = 0) then Part.none else Part.some (0 : Nat)) from
        funext fun p => by by_cases hp : p.2 = 0 <;> simp [hp]]
    exact Partrec.cond computable_decide_snd_eq_zero Partrec.none (Partrec.const' _)
  exact h.to₂

theorem ofNatCode_encodeCode' :
    ∀ c : Nat.Partrec.Code,
      Nat.Partrec.Code.ofNatCode (Nat.Partrec.Code.encodeCode c) = c := by
  intro c
  induction c <;> simp [Nat.Partrec.Code.encodeCode, Nat.Partrec.Code.ofNatCode,
    Nat.div2_val, *]

theorem encode_eq_encodeCode (c : Nat.Partrec.Code) :
    Encodable.encode c = Nat.Partrec.Code.encodeCode c :=
  congrFun Nat.Partrec.Code.encodeCode_eq c

/-- Empty-oracle halting of an embedded Mathlib code is exactly
Mathlib-code halting (via SlotIIAtom's embed projection). -/
theorem haltsEmpty_embed_iff (c : Nat.Partrec.Code) (x : Nat) :
    HaltsEmpty (OCode.embed c, x) ↔ (Nat.Partrec.Code.eval c x).Dom := by
  constructor
  · rintro ⟨k, y, q, h⟩
    have hmap := congrArg (Option.map Prod.fst) h
    rw [SlotIIAtom.embed_evalnQ_fst_eq_evaln] at hmap
    simp only [Option.map_some] at hmap
    have hmem : y ∈ Nat.Partrec.Code.evaln k c x := Option.mem_def.mpr hmap
    have hev := Nat.Partrec.Code.evaln_sound hmem
    exact Part.dom_iff_mem.mpr ⟨y, hev⟩
  · intro hdom
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
    have hmem : y ∈ Nat.Partrec.Code.eval c x := hy
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    have hk' : Nat.Partrec.Code.evaln k c x = some y := Option.mem_def.mp hk
    have hmap := SlotIIAtom.embed_evalnQ_fst_eq_evaln k c x (fun _ => false)
    rw [hk'] at hmap
    cases hev : OEvalnQ (fun _ => false) k (OCode.embed c) x with
    | none =>
      rw [hev] at hmap
      simp at hmap
    | some r =>
      obtain ⟨y', q⟩ := r
      rw [hev] at hmap
      simp only [Option.map_some] at hmap
      have hyy : y' = y := Option.some.inj hmap
      exact ⟨k, y', q, hev⟩

/-- Input decoding for checkers: the Mathlib code obtained from the
first component, at the second component. -/
def decodedPair (m : Nat) : OCode × Nat :=
  (OCode.embed (Nat.Partrec.Code.ofNatCode m.unpair.1), m.unpair.2)

theorem decodedPair_pair_encode (c : Nat.Partrec.Code) (x : Nat) :
    decodedPair (Nat.pair (Encodable.encode c) x) = (OCode.embed c, x) := by
  simp [decodedPair, encode_eq_encodeCode, ofNatCode_encodeCode']

/-- A checker computing the unbounded minimal-fuel clock on decoded
inputs, at an arbitrary fuel bound function. -/
def KminChecker : Prop :=
  ∃ (chk : OCode) (bound : Nat → Nat),
    ∀ m, ∃ out q, OEvalnQ (fun _ => false) (bound m) chk m = some (out, q)
      ∧ out = kminNat (decodedPair m)

/-- No OCode checker computes `kminNat`, at ANY bound function
(hence none at a polynomial bound either): it would decide
empty-oracle halting, hence Mathlib halting at input `0`,
contradicting `ComputablePred.halting_problem` (Mathlib). -/
theorem no_kminChecker : ¬ KminChecker := by
  rintro ⟨chk, bound, hchk⟩
  -- Step A: the erased checker is total and reads off halting.
  have stepA : ∀ m : Nat, ∃ out : Nat,
      Nat.Partrec.Code.evaln (bound m) chk.erase m = some out ∧
      (out = 0 ↔ ¬ HaltsEmpty (decodedPair m)) := by
    intro m
    obtain ⟨out, qq, heval, hiff⟩ := hchk m
    have hmap := oevalnQ_false_fst_eq_evaln_erase (bound m) chk m
    rw [heval] at hmap
    have hmap' : (some (out, qq)).map Prod.fst = some out := rfl
    rw [hmap'] at hmap
    refine ⟨out, hmap.symm, ?_⟩
    rw [hiff]
    constructor
    · intro hout hhalt
      have := kminNat_pos_of_halts hhalt
      omega
    · intro hnh
      rw [kminNat_of_not_halts hnh]
  -- Step B: `eval chk.erase` is total, deciding halting on decodedPair.
  have evalEq : ∀ m : Nat, ∃ out : Nat,
      Nat.Partrec.Code.eval chk.erase m = Part.some out ∧
      (out = 0 ↔ ¬ HaltsEmpty (decodedPair m)) := by
    intro m
    obtain ⟨out, hevaln, hiff⟩ := stepA m
    refine ⟨out, ?_, hiff⟩
    rw [Part.eq_some_iff, Nat.Partrec.Code.evaln_complete]
    exact ⟨_, Option.mem_def.mpr hevaln⟩
  have hEvalPart : Partrec (fun m : Nat => Nat.Partrec.Code.eval chk.erase m) :=
    (Nat.Partrec.Code.eval_part.comp (Computable.const chk.erase) Computable.id).of_eq
      fun m => rfl
  have dom1 : ∀ m : Nat,
      ((Nat.Partrec.Code.eval chk.erase m).bind
        (fun out => if out = 0 then Part.none else Part.some (0 : Nat))).Dom
        ↔ HaltsEmpty (decodedPair m) := by
    intro m
    obtain ⟨out, hEval, hiff⟩ := evalEq m
    rw [hEval]
    constructor
    · intro hd
      by_cases ho : out = 0
      · exfalso
        simp [Part.bind_some, ho] at hd
      · by_contra hnh
        exact ho (hiff.mpr hnh)
    · intro hp
      have ho : out ≠ 0 := by
        intro h0
        exact (hiff.mp h0) hp
      simp [Part.bind_some, ho]
  have dom2 : ∀ m : Nat,
      ((Nat.Partrec.Code.eval chk.erase m).bind
        (fun out => if out = 0 then Part.some (0 : Nat) else Part.none)).Dom
        ↔ ¬ HaltsEmpty (decodedPair m) := by
    intro m
    obtain ⟨out, hEval, hiff⟩ := evalEq m
    rw [hEval]
    constructor
    · intro hd
      by_cases ho : out = 0
      · exact hiff.mp ho
      · exfalso
        simp [Part.bind_some, ho] at hd
    · intro hp
      have ho : out = 0 := hiff.mpr hp
      simp [Part.bind_some, ho]
  have re1 : REPred (fun m : Nat => HaltsEmpty (decodedPair m)) :=
    REPred.of_eq (Partrec.dom_re (hEvalPart.bind partrec2_ne_zero_some)) dom1
  have re2 : REPred (fun m : Nat => ¬ HaltsEmpty (decodedPair m)) :=
    REPred.of_eq (Partrec.dom_re (hEvalPart.bind partrec2_eq_zero_some)) dom2
  have hCompNat : ComputablePred (fun m : Nat => HaltsEmpty (decodedPair m)) :=
    ComputablePred.computable_iff_re_compl_re'.mpr ⟨re1, re2⟩
  -- Step C: transfer to codes at fixed input 0 via `Nat.pair (encode c) 0`.
  obtain ⟨f, hfcomp, hfeq⟩ := ComputablePred.computable_iff.mp hCompNat
  have hencodeComp : Computable (Encodable.encode : Nat.Partrec.Code → Nat) :=
    Primrec.encode.to_comp
  have hpairComp : Computable
      (fun c : Nat.Partrec.Code => Nat.pair (Encodable.encode c) 0) :=
    (Primrec₂.natPair).to_comp.comp hencodeComp (Computable.const 0)
  have hCompCode : ComputablePred
      (fun c : Nat.Partrec.Code =>
        HaltsEmpty (decodedPair (Nat.pair (Encodable.encode c) 0))) :=
    ComputablePred.computable_iff.mpr
      ⟨fun c => f (Nat.pair (Encodable.encode c) 0), hfcomp.comp hpairComp,
        funext fun c => congrFun hfeq _⟩
  have hcode : ComputablePred
      (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) := by
    apply hCompCode.of_eq
    intro c
    rw [decodedPair_pair_encode]
    exact haltsEmpty_embed_iff c 0
  exact ComputablePred.halting_problem 0 hcode

/-- Polynomial-bounded form (the `TMConstructivePoly` shape): still
no checker. The polynomial bound only strengthens the refutation's
hypothesis, so this is the placement statement for slot clocks. -/
theorem no_kminChecker_poly :
    ¬ ∃ (chk : OCode) (pol : Polynomial Nat),
      ∀ m, ∃ out q, OEvalnQ (fun _ => false) (pol.eval m) chk m
        = some (out, q) ∧ out = kminNat (decodedPair m) := by
  rintro ⟨chk, pol, hchk⟩
  exact no_kminChecker ⟨chk, fun m => pol.eval m, hchk⟩

/-- Placement, stated positively-classically: `kminNat` typechecks
as a slot clock field `(OCode × Nat) → Nat` (any function does);
what fails is checker-computability (`no_kminChecker`). -/
noncomputable def kminClock : (OCode × Nat) → Nat := kminNat

#print axioms kminNat_spec
#print axioms kminCap_eq_kminNat
#print axioms kminCap_eq_of_not_halts
#print axioms neverCode_none
#print axioms kminNat_ne_clockFun_loop
#print axioms kminNat_lt_clockFun_pairqq
#print axioms clockFun_lt_kminNat_succ5
#print axioms finite_kminCap_table
#print axioms pump_costMin
#print axioms attainableMin_derived
#print axioms queries_gt_kminNat_witness
#print axioms loop_costMin_oracle15
#print axioms loop_gap_not_at_kmin
#print axioms haltsEmpty_embed_iff
#print axioms no_kminChecker
#print axioms no_kminChecker_poly

end MinFuelShadow
