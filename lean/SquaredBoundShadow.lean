import SlotIIAtom

/-!
# Squared-clock empty-bound shadow: refutation of the conjectured
# linear empty bound, a corrected universal rank bound, and finite
# gap points at clockSq1 K=64 and clockSq0 K=16 (design/shadow only)

Attribution: `codeSize`, `pumpCode`, `evalB`/`costB`, the generated
code table (`codesUpTo` with completeness), the clock definitions
and the table-lift lemmas below are replayed from
`CombinedClockShadow.lean` (combinedclock_01 room, READ ONLY there,
not imported here), following its own attribution to
`CandidateAttainShadow.lean`. This file stands alone against
`SlotIIAtom`. New material in this file: the `rank` measure and the
universal query bound, the counterexample to the combined
room's conjectured empty bound
`q <= s + x + 2*floor(sqrt(x+1)) + 2`, and the finite gap points
`(64,22)` at `clockSq1` and `(16,9)` at `clockSq0`.

DISCLOSED native chunks (axiom `Lean.ofReduceBool`, itemized):
the native theorems are exactly:
(1) `wideTree_sq1_eval`, (2) `wideTree_sq0_eval`,
(3) the `conjBound` inequalities inside `conjBound_false_sq1`
and `conjBound_false_sq0` (kernel `decide` is stuck on
`Nat.sqrt`, so these two inequalities are `native_decide`),
(4) `sq1K64_table`, (5) `sq1K64_oracle`,
(6) `sq0K16_table`, (7) `sq0K16_oracle`.
Every other theorem in this file is kernel standard trio
(propext, Classical.choice, Quot.sound). See `#print axioms`.
No filler existence is claimed, no P vs NP claim, no circuit
lower bound.
-/

namespace SquaredBoundShadow

open SlotIIAtom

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

def exactOf (prev : List (List OCode)) (i : Nat) : List OCode :=
  prev.getD i []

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

theorem getD_append_left {α : Type} (l l' : List α) (i : Nat)
    (h : i < l.length) (d : α) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append, h]

theorem getD_append_last {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append]

theorem getD_mem_of_lt {α : Type} (l : List α) (i : Nat)
    (h : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  simp only [Option.getD_some]
  exact List.getElem_mem h

theorem codesBySize_length : ∀ n, (codesBySize n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ m => simp [codesBySize, ih]

theorem codesBySize_succ_eq {n : Nat} (hn : 1 ≤ n) :
    codesBySize (n + 1)
      = codesBySize n ++ [codesExactSucc (codesBySize n) (n - 1)] := by
  conv_lhs => rw [show n + 1 = (n - 1) + 2 by omega]
  simp [codesBySize, show (n - 1) + 1 = n by omega]

def exactList (i : Nat) : List OCode := (codesBySize i).getD (i - 1) []

theorem exactList_succ {i : Nat} (hi : 1 ≤ i) :
    exactList (i + 1) = codesExactSucc (codesBySize i) (i - 1) := by
  unfold exactList
  rw [codesBySize_succ_eq hi]
  have h := getD_append_last (codesBySize i)
    (codesExactSucc (codesBySize i) (i - 1)) []
  rw [codesBySize_length] at h
  exact h

theorem exactOf_codesBySize :
    ∀ (n i : Nat), 1 ≤ i → i ≤ n →
      exactOf (codesBySize n) (i - 1) = exactList i := by
  intro n
  induction n with
  | zero =>
    intro i hi1 hin
    omega
  | succ n ih =>
    intro i hi1 hin
    by_cases htop : i = n + 1
    · subst htop
      rfl
    · have hin' : i ≤ n := by omega
      cases n with
      | zero => omega
      | succ m =>
        unfold exactOf exactList
        rw [codesBySize_succ_eq (by omega : 1 ≤ m + 1)]
        have hlt : i - 1 < (codesBySize (m + 1)).length := by
          rw [codesBySize_length]; omega
        rw [getD_append_left _ _ _ hlt]
        exact ih i hi1 hin'

theorem mem_codesExactSucc_rfind' {prev : List (List OCode)} {m : Nat}
    {a : OCode} (ha : a ∈ exactOf prev m) :
    OCode.rfind' a ∈ codesExactSucc prev m := by
  simp [codesExactSucc, ha]

theorem mem_codesExactSucc_pair {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.pair a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_codesExactSucc_comp {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.comp a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_codesExactSucc_prec {prev : List (List OCode)} {m i j : Nat}
    {a b : OCode} (ha : a ∈ exactOf prev (i - 1))
    (hb : b ∈ exactOf prev (j - 1)) (hi : i < m + 2) (hj : i + j = m + 1)
    (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    OCode.prec a b ∈ codesExactSucc prev m := by
  simp only [codesExactSucc, List.mem_append, List.mem_flatMap,
    List.mem_range, List.mem_map]
  refine Or.inl ⟨i, hi, ?_⟩
  have hjeq : m + 1 - i = j := by omega
  rw [hjeq]
  simp [hi0, hj0, ha, hb]

theorem mem_exactList : ∀ c : OCode, c ∈ exactList (codeSize c) := by
  intro c
  induction c with
  | zero => decide
  | succ => decide
  | left => decide
  | right => decide
  | query => decide
  | pair cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.pair cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_pair hf hg (by omega) (by omega)
      (by omega) (by omega)
  | comp cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.comp cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_comp hf hg (by omega) (by omega)
      (by omega) (by omega)
  | prec cf cg ihf ihg =>
    have hsa := codeSize_pos cf
    have hsb := codeSize_pos cg
    have hsize : codeSize (OCode.prec cf cg)
        = (codeSize cf + codeSize cg) + 1 := by
      simp [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    have hf : cf ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cf - 1) := by
      rw [exactOf_codesBySize _ _ hsa (by omega)]
      exact ihf
    have hg : cg ∈ exactOf (codesBySize (codeSize cf + codeSize cg))
        (codeSize cg - 1) := by
      rw [exactOf_codesBySize _ _ hsb (by omega)]
      exact ihg
    exact mem_codesExactSucc_prec hf hg (by omega) (by omega)
      (by omega) (by omega)
  | rfind' cf ihf =>
    have hs := codeSize_pos cf
    have hsize : codeSize (OCode.rfind' cf) = codeSize cf + 1 := by
      simp only [codeSize]; omega
    rw [hsize, exactList_succ (by omega)]
    apply mem_codesExactSucc_rfind'
    rw [exactOf_codesBySize _ _ hs (by omega)]
    exact ihf

theorem mem_codesUpTo_self : ∀ c : OCode, c ∈ codesUpTo (codeSize c) := by
  intro c
  unfold codesUpTo
  apply List.mem_flatten.mpr
  refine ⟨exactList (codeSize c), ?_, mem_exactList c⟩
  unfold exactList
  apply getD_mem_of_lt
  rw [codesBySize_length]
  have := codeSize_pos c
  omega

theorem codesUpTo_subset_succ (n : Nat) :
    ∀ c ∈ codesUpTo n, c ∈ codesUpTo (n + 1) := by
  intro c hc
  cases n with
  | zero => simp [codesUpTo, codesBySize] at hc
  | succ m =>
    unfold codesUpTo at hc ⊢
    rw [codesBySize_succ_eq (by omega : 1 ≤ m + 1)]
    simp only [List.flatten_append, List.mem_append, List.mem_singleton]
    exact Or.inl hc

theorem mem_codesUpTo_mono {m n : Nat} (h : m ≤ n) :
    ∀ c ∈ codesUpTo m, c ∈ codesUpTo n := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  clear h
  intro c hc
  induction d with
  | zero => simpa using hc
  | succ d ih =>
    have h2 := codesUpTo_subset_succ (m + d) c ih
    rwa [show m + (d + 1) = (m + d) + 1 by omega]

theorem codeSize_pumpCode : ∀ q', codeSize (pumpCode q') = 2 * q' + 1 := by
  intro q'
  induction q' with
  | zero => rfl
  | succ q' ih =>
    show codeSize (.pair .query (pumpCode q')) = _
    simp [codeSize, ih]
    omega

def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

/-- Breaking-grade attainability for a clock function. -/
def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

def clockSq1 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2 + 1) ^ 2

def clockSq0 : OCode × Nat → Nat := fun p => (codeSize p.1 + p.2) ^ 2

def clockProd : OCode × Nat → Nat := fun p => codeSize p.1 * (p.2 + 1)

def clockLinS2X : OCode × Nat → Nat := fun p => codeSize p.1 + 2 * p.2

def clockLin2SX : OCode × Nat → Nat := fun p => 2 * codeSize p.1 + p.2

theorem eq_of_sq_eq {a b : Nat} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h3 : a ^ 2 < b ^ 2 :=
      Nat.pow_lt_pow_left hlt (by norm_num : (2 : Nat) ≠ 0)
    omega
  · exact heq
  · have h3 : b ^ 2 < a ^ 2 :=
      Nat.pow_lt_pow_left hgt (by norm_num : (2 : Nat) ≠ 0)
    omega

/-- Pump at arbitrary clock value above the input (kernel). -/
theorem empty_pump_at (K q' x : Nat) (hK : 1 ≤ K) (hx : x < K) :
    tmCost (fun _ => false) K (pumpCode q') x = (K, q') := by
  obtain ⟨k0, hk0⟩ : ∃ k0, K = k0 + 1 := ⟨K - 1, by omega⟩
  rw [hk0]
  exact pump_tmCost_any (fun _ => false) k0 q' x (by omega)

/-- `(size+input+1)^2` pump range: `2q'+2 ≤ k` gives empty
attainment of `q'` at clock value `k^2` (input absorbs slack). -/
theorem sq1_pump_range (k q' : Nat) (hk : 2 ≤ k) (h : 2 * q' + 2 ≤ k) :
    EmptyAttainsAt clockSq1 (k ^ 2) q' := by
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  refine ⟨pumpCode q', k - 2 * q' - 2, ?_, ?_⟩
  · show (codeSize (pumpCode q') + (k - 2 * q' - 2) + 1) ^ 2 = k ^ 2
    rw [codeSize_pumpCode]
    congr 1
    omega
  · exact empty_pump_at _ _ _ (Nat.one_le_pow 2 k (by omega)) (by omega)

/-- `(size+input)^2` pump range: `2q'+1 ≤ k` gives empty attainment
of `q'` at clock value `k^2`. -/
theorem sq0_pump_range (k q' : Nat) (h : 2 * q' + 1 ≤ k) :
    EmptyAttainsAt clockSq0 (k ^ 2) q' := by
  have hk2 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  refine ⟨pumpCode q', k - (2 * q' + 1), ?_, ?_⟩
  · show (codeSize (pumpCode q') + (k - (2 * q' + 1))) ^ 2 = k ^ 2
    rw [codeSize_pumpCode]
    congr 1
    omega
  · exact empty_pump_at _ _ _ (Nat.one_le_pow 2 k (by omega)) (by omega)

theorem sq1_empty_ne_of_table {K q' k : Nat} (hk : K = k ^ 2)
    (hall : (codesUpTo (k - 1)).all (fun c =>
      costB (fun _ => false) K c ((k - 1) - codeSize c) != (K, q')) = true)
    {c : OCode} {x : Nat} (h : clockSq1 (c, x) = K) :
    tmCost (fun _ => false) K c x ≠ (K, q') := by
  have hsum : codeSize c + x + 1 = k := by
    have h' : (codeSize c + x + 1) ^ 2 = k ^ 2 := by
      rw [← hk]; exact h
    exact eq_of_sq_eq h'
  have hsle : codeSize c ≤ k - 1 := by omega
  have hx : x = (k - 1) - codeSize c := by omega
  have hmem : c ∈ codesUpTo (k - 1) :=
    mem_codesUpTo_mono hsle c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp hall c hmem
  intro hh
  have hcost : costB (fun _ => false) K c ((k - 1) - codeSize c) = (K, q') := by
    rw [costB_eq_tmCost, ← hx]; exact hh
  rw [hcost] at hallc
  simp at hallc

/-- Generic `clockSq0` completeness lift from a generated table. -/
theorem sq0_empty_ne_of_table {K q' k : Nat} (hk : K = k ^ 2)
    (hall : (codesUpTo k).all (fun c =>
      costB (fun _ => false) K c (k - codeSize c) != (K, q')) = true)
    {c : OCode} {x : Nat} (h : clockSq0 (c, x) = K) :
    tmCost (fun _ => false) K c x ≠ (K, q') := by
  have hsum : codeSize c + x = k := by
    have h' : (codeSize c + x) ^ 2 = k ^ 2 := by
      rw [← hk]; exact h
    exact eq_of_sq_eq h'
  have hsle : codeSize c ≤ k := by omega
  have hx : x = k - codeSize c := by omega
  have hmem : c ∈ codesUpTo k :=
    mem_codesUpTo_mono hsle c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp hall c hmem
  intro hh
  have hcost : costB (fun _ => false) K c (k - codeSize c) = (K, q') := by
    rw [costB_eq_tmCost, ← hx]; exact hh
  rw [hcost] at hallc
  simp at hallc
/-! ## New material: rank measure and universal query bound

`rank` counts nested `prec`/`rfind'` constructors. The bound
`q <= codeSize c * (F+1)^(rank c)` is proved for an ARBITRARY
oracle `O` (the proof never uses that `O` is empty), by induction
on fuel `F` and, inside each fuel step, on the code. This is the
corrected universal bound replacing the conjectured linear bound
`q <= s + x + 2*floor(sqrt(x+1)) + 2`, which is false (next
section). Because the same bound holds for every oracle, it
cannot by itself separate empty from oracle spectra. -/

def rank : OCode → Nat
  | .zero => 0
  | .succ => 0
  | .left => 0
  | .right => 0
  | .query => 0
  | .pair cf cg => max (rank cf) (rank cg)
  | .comp cf cg => max (rank cf) (rank cg)
  | .prec cf cg => max (rank cf) (rank cg) + 1
  | .rfind' cf => rank cf + 1

theorem query_bound (O : Nat → Bool) :
    ∀ (F : Nat) (c : OCode) (x y q : Nat),
      OEvalnQ O F c x = some (y, q) →
      q ≤ codeSize c * (F + 1) ^ (rank c) := by
  intro F
  induction F with
  | zero =>
    intro c x y q h
    simp [OEvalnQ] at h
  | succ F ihF =>
    intro c
    induction c with
    | zero =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, rank]
    | succ =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [codeSize, rank]
    | left =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, rank]
    | right =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, rank]
    | query =>
      intro x y q h
      by_cases hx : x ≤ F <;> simp [OEvalnQ, hx] at h
      obtain ⟨-, rfl⟩ := h
      simp [codeSize, rank]
    | pair cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hf : OEvalnQ O (F + 1) cf x with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          cases hg : OEvalnQ O (F + 1) cg x with
          | none => simp [OEvalnQ, hx, hf, hg] at h
          | some pg =>
            obtain ⟨yf, qf⟩ := pf
            obtain ⟨yg, qg⟩ := pg
            simp [OEvalnQ, hx, hf, hg] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf x yf qf hf
            have h2 := ihg x yg qg hg
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
            have hp2 : (F + 1 + 1) ^ (rank cg)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
            have h1' : qf ≤ codeSize cf
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h1 (Nat.mul_le_mul_left _ hp1)
            have h2' : qg ≤ codeSize cg
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h2 (Nat.mul_le_mul_left _ hp2)
            show qf + qg ≤ codeSize (.pair cf cg)
              * (F + 1 + 1) ^ (rank (.pair cf cg))
            simp only [codeSize, rank]
            calc qf + qg
                ≤ codeSize cf * (F + 1 + 1) ^ (max (rank cf) (rank cg))
                  + codeSize cg * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
      · simp [OEvalnQ, hx] at h
    | comp cf cg ihf ihg =>
      intro x y q h
      by_cases hx : x ≤ F
      · cases hg : OEvalnQ O (F + 1) cg x with
        | none => simp [OEvalnQ, hx, hg] at h
        | some pg =>
          obtain ⟨yg, qg⟩ := pg
          cases hf : OEvalnQ O (F + 1) cf yg with
          | none => simp [OEvalnQ, hx, hg, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hg, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihg x yg qg hg
            have h2 := ihf yg yf qf hf
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
            have hp2 : (F + 1 + 1) ^ (rank cg)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
            have h1' : qg ≤ codeSize cg
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h1 (Nat.mul_le_mul_left _ hp2)
            have h2' : qf ≤ codeSize cf
                * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
              le_trans h2 (Nat.mul_le_mul_left _ hp1)
            show qg + qf ≤ codeSize (.comp cf cg)
              * (F + 1 + 1) ^ (rank (.comp cf cg))
            simp only [codeSize, rank]
            calc qg + qf
                ≤ codeSize cg * (F + 1 + 1) ^ (max (rank cf) (rank cg))
                  + codeSize cf * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.add_le_add h1' h2'
              _ = (codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) := by ring
              _ ≤ (1 + codeSize cf + codeSize cg)
                  * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                Nat.mul_le_mul_right _ (by omega)
      · simp [OEvalnQ, hx] at h
    | prec cf cg ihf ihg =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases m with
        | zero =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qf⟩ := pf
            simp [OEvalnQ, hx, hf] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf a yf qf hf
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg) + 1) :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have h1' : qf ≤ codeSize cf
                * (F + 1 + 1) ^ (max (rank cf) (rank cg) + 1) :=
              le_trans h1 (Nat.mul_le_mul_left _ hp1)
            show qf ≤ codeSize (.prec cf cg)
              * (F + 1 + 1) ^ (rank (.prec cf cg))
            simp only [codeSize, rank]
            exact le_trans h1'
              (Nat.mul_le_mul_right _ (by omega))
        | succ m =>
          cases hf : OEvalnQ O (F + 1) cf a with
          | none => simp [OEvalnQ, hx, hf] at h
          | some pf =>
            obtain ⟨yf, qb⟩ := pf
            cases hrec : OEvalnQ O F (.prec cf cg) (Nat.pair a m) with
            | none => simp [OEvalnQ, hx, hf, hrec] at h
            | some pr =>
              obtain ⟨i, qi⟩ := pr
              cases hg : OEvalnQ O (F + 1) cg
                  (Nat.pair a (Nat.pair m i)) with
              | none => simp [OEvalnQ, hx, hf, hrec, hg] at h
              | some pg =>
                obtain ⟨z, qz⟩ := pg
                simp [OEvalnQ, hx, hf, hrec, hg] at h
                obtain ⟨rfl, rfl⟩ := h
                have hqb := ihf a yf qb hf
                have hqz := ihg _ z qz hg
                have hqi := ihF (.prec cf cg) (Nat.pair a m) i qi hrec
                have hp1 : (F + 1 + 1) ^ (rank cf)
                    ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
                have hp2 : (F + 1 + 1) ^ (rank cg)
                    ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
                have hqb' : qb ≤ codeSize cf
                    * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  le_trans hqb (Nat.mul_le_mul_left _ hp1)
                have hqz' : qz ≤ codeSize cg
                    * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                  le_trans hqz (Nat.mul_le_mul_left _ hp2)
                have hpow : (F + 1) ^ (max (rank cf) (rank cg) + 1)
                    ≤ (F + 1)
                      * (F + 1 + 1) ^ (max (rank cf) (rank cg)) := by
                  have hbase : (F + 1) ^ (max (rank cf) (rank cg))
                      ≤ (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                    Nat.pow_le_pow_left (by omega) _
                  calc (F + 1) ^ (max (rank cf) (rank cg) + 1)
                      = (F + 1) * (F + 1) ^ (max (rank cf) (rank cg)) := by
                        rw [pow_succ]; ring
                    _ ≤ (F + 1)
                        * (F + 1 + 1) ^ (max (rank cf) (rank cg)) :=
                      Nat.mul_le_mul_left _ hbase
                have hqi' : qi ≤ (1 + codeSize cf + codeSize cg)
                    * ((F + 1)
                      * (F + 1 + 1) ^ (max (rank cf) (rank cg))) := by
                  have hqi'' : qi ≤ (1 + codeSize cf + codeSize cg)
                      * (F + 1) ^ (max (rank cf) (rank cg) + 1) := by
                    have := hqi
                    simp only [codeSize, rank] at this
                    exact this
                  exact le_trans hqi''
                    (Nat.mul_le_mul_left _ hpow)
                show qb + qi + qz ≤ codeSize (.prec cf cg)
                  * (F + 1 + 1) ^ (rank (.prec cf cg))
                simp only [codeSize, rank, pow_succ]
                nlinarith [hqb', hqz', hqi',
                  Nat.zero_le (codeSize cf), Nat.zero_le (codeSize cg),
                  Nat.zero_le ((F + 1 + 1) ^ (max (rank cf) (rank cg)))]
      · simp [OEvalnQ, hx] at h
    | rfind' cf ihf =>
      intro x y q h
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      by_cases hx : Nat.pair a m ≤ F
      · cases hf : OEvalnQ O (F + 1) cf (Nat.pair a m) with
        | none => simp [OEvalnQ, hx, hf] at h
        | some pf =>
          obtain ⟨yv, qx⟩ := pf
          by_cases hy : yv = 0
          · simp [OEvalnQ, hx, hf, hy] at h
            obtain ⟨rfl, rfl⟩ := h
            have h1 := ihf _ yv qx hf
            show qx ≤ codeSize (.rfind' cf)
              * (F + 1 + 1) ^ (rank (.rfind' cf))
            simp only [codeSize, rank, pow_succ]
            have hp1 : (F + 1 + 1) ^ (rank cf)
                ≤ (F + 1 + 1) ^ (rank cf) * (F + 1 + 1) := by
              conv_rhs => rw [← pow_succ]
              exact Nat.pow_le_pow_right (by omega) (by omega)
            nlinarith [h1, hp1, Nat.zero_le (codeSize cf),
              Nat.zero_le ((F + 1 + 1) ^ (rank cf))]
          · cases hrec : OEvalnQ O F (.rfind' cf)
                (Nat.pair a (m + 1)) with
            | none => simp [OEvalnQ, hx, hf, hy, hrec] at h
            | some pr =>
              obtain ⟨res, qr⟩ := pr
              simp [OEvalnQ, hx, hf, hy, hrec] at h
              obtain ⟨rfl, rfl⟩ := h
              have hqx := ihf _ yv qx hf
              have hqr := ihF (.rfind' cf) _ res qr hrec
              have hpow : (F + 1) ^ (rank cf + 1)
                  ≤ (F + 1) * (F + 1 + 1) ^ (rank cf) := by
                have hbase : (F + 1) ^ (rank cf)
                    ≤ (F + 1 + 1) ^ (rank cf) :=
                  Nat.pow_le_pow_left (by omega) _
                calc (F + 1) ^ (rank cf + 1)
                    = (F + 1) * (F + 1) ^ (rank cf) := by
                      rw [pow_succ]; ring
                  _ ≤ (F + 1) * (F + 1 + 1) ^ (rank cf) :=
                    Nat.mul_le_mul_left _ hbase
              have hqr' : qr ≤ (1 + codeSize cf)
                  * ((F + 1) * (F + 1 + 1) ^ (rank cf)) := by
                have hqr'' : qr ≤ (1 + codeSize cf)
                    * (F + 1) ^ (rank cf + 1) := by
                  have := hqr
                  simp only [codeSize, rank] at this
                  exact this
                exact le_trans hqr'' (Nat.mul_le_mul_left _ hpow)
              show qx + qr ≤ codeSize (.rfind' cf)
                * (F + 1 + 1) ^ (rank (.rfind' cf))
              simp only [codeSize, rank, pow_succ]
              nlinarith [hqx, hqr',
                Nat.zero_le (codeSize cf),
                Nat.zero_le ((F + 1 + 1) ^ (rank cf))]
      · simp [OEvalnQ, hx] at h

/-- Fuel-clock form of the universal bound, for any oracle. -/
theorem tmCost_query_bound (O : Nat → Bool) (F : Nat) (c : OCode)
    (x q : Nat) (h : tmCost O F c x = (F, q)) :
    q ≤ codeSize c * (F + 1) ^ (rank c) := by
  cases he : OEvalnQ O F c x with
  | none =>
    simp [tmCost, he] at h
    omega
  | some p =>
    obtain ⟨y, q'⟩ := p
    simp [tmCost, he] at h
    obtain ⟨-, rfl⟩ := h
    exact query_bound O F c x y q he

/-! ## Refutation of the conjectured linear empty bound

The combined room's candidate `q <= s + x + 2*floor(sqrt(x+1)) + 2`
(for the empty oracle, at clock fuel) is false in general. The
counterexample is a wide query tree inside `prec`: with
`queryTree n` the right-nested pair tree of `n+1` query leaves
(size `2n+1`), the code `prec succ (queryTree 17)` has size 37,
and at input `16 = pair 0 4` its `prec` iterates 4 times, each
iteration evaluating all 18 query leaves of the tree at inputs
below the clock fuel (empty answers make every tree output 0, so
successive `prec` values stay 0). Empty query count is therefore
`4 * 18 = 72`, at clockSq1 fuel `(37+16+1)^2 = 2916` (resp.
clockSq0 fuel `(37+16)^2 = 2809`), while the conjectured bound
gives `37 + 16 + 2*4 + 2 = 63`. The combined room's probe
(sizes <= 5) could not see this: a wide tree needs size growing
with the leaf count, while the bound grows only with total size
plus the input. -/

def conjBound (s x : Nat) : Nat := s + x + 2 * Nat.sqrt (x + 1) + 2

/-- Right-nested pair tree of query leaves: `queryTree n` has
`n + 1` leaves and size `2n + 1`. -/
def queryTree : Nat → OCode
  | 0 => .query
  | n + 1 => .pair .query (queryTree n)

theorem queryTree_size : ∀ n, codeSize (queryTree n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [queryTree, codeSize, ih]
    omega

def wideTree : OCode := .prec .succ (queryTree 17)

theorem wideTree_size : codeSize wideTree = 37 := by
  show codeSize (.prec .succ (queryTree 17)) = 37
  simp [codeSize, queryTree_size]

/-- DISCLOSED native chunk (1): counterexample evaluation at
`clockSq1` fuel 2916. -/
theorem wideTree_sq1_eval :
    tmCost (fun _ => false) 2916 wideTree 16 = (2916, 72) := by
  native_decide

/-- DISCLOSED native chunk (2): counterexample evaluation at
`clockSq0` fuel 2809. -/
theorem wideTree_sq0_eval :
    tmCost (fun _ => false) 2809 wideTree 16 = (2809, 72) := by
  native_decide

theorem conjBound_false_sq1 :
    ∃ c x, tmCost (fun _ => false) ((codeSize c + x + 1) ^ 2) c x
        = ((((codeSize c + x + 1) ^ 2)), 72)
      ∧ conjBound (codeSize c) x < 72 := by
  refine ⟨wideTree, 16, ?_, ?_⟩
  · have hf : (codeSize wideTree + 16 + 1) ^ 2 = 2916 := by
      rw [wideTree_size]
      norm_num
    rw [hf]
    exact wideTree_sq1_eval
  · rw [wideTree_size]
    native_decide

theorem conjBound_false_sq0 :
    ∃ c x, tmCost (fun _ => false) ((codeSize c + x) ^ 2) c x
        = ((((codeSize c + x) ^ 2)), 72)
      ∧ conjBound (codeSize c) x < 72 := by
  refine ⟨wideTree, 16, ?_, ?_⟩
  · have hf : (codeSize wideTree + 16) ^ 2 = 2809 := by
      rw [wideTree_size]
      norm_num
    rw [hf]
    exact wideTree_sq0_eval
  · rw [wideTree_size]
    native_decide

/-! ## Finite gap points: `clockSq1` K=64 (q=22), `clockSq0` K=16 (q=9)

Completeness lifts are the replayed `sq1_empty_ne_of_table` /
`sq0_empty_ne_of_table`. Oracle witnesses use threshold oracles
`fun n => decide (n <= T)`: at `clockSq1` K=64,
`rfind' (comp right (rfind' query))` (size 5) at input 2 with
threshold 17 attains 22 queries (nested search: the inner
`rfind' query` runs at each outer step); at `clockSq0` K=16,
`rfind' (prec query query)` (size 4) at input 0 with threshold 1
attains 9 queries. -/

/-- DISCLOSED native chunk (4): empty spectrum at `clockSq1`
K=64 (representations sizes <= 7) excludes `(64,22)`. -/
theorem sq1K64_table :
    (codesUpTo 7).all (fun c =>
      costB (fun _ => false) 64 c (7 - codeSize c) != (64, 22)) = true := by
  native_decide

theorem sq1K64_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 64) :
    tmCost (fun _ => false) 64 c x ≠ (64, 22) :=
  sq1_empty_ne_of_table (k := 8) (by norm_num) sq1K64_table h

/-- DISCLOSED native chunk (5): threshold-oracle witness at
`(64,22)`. -/
theorem sq1K64_oracle :
    tmCost (fun n => decide (n ≤ 17)) 64
      (.rfind' (.comp .right (.rfind' .query))) 2 = (64, 22) := by
  native_decide

theorem sq1K64_oracleAttains : OracleAttainsAt clockSq1 64 22 :=
  ⟨.rfind' (.comp .right (.rfind' .query)), 2, fun n => decide (n ≤ 17),
    by decide, sq1K64_oracle⟩

theorem sq1K64_gap :
    OracleAttainsAt clockSq1 64 22 ∧ ¬ EmptyAttainsAt clockSq1 64 22 :=
  ⟨sq1K64_oracleAttains, by
    rintro ⟨c, x, hκ, hcost⟩
    exact sq1K64_empty_ne hκ hcost⟩

theorem clockSq1_not_attainable' : ¬ AttainableBreakingClock clockSq1 := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 64 22 sq1K64_oracleAttains
  exact sq1K64_empty_ne hκ hcost

/-- DISCLOSED native chunk (6): empty spectrum at `clockSq0`
K=16 (representations sizes <= 4) excludes `(16,9)`. -/
theorem sq0K16_table :
    (codesUpTo 4).all (fun c =>
      costB (fun _ => false) 16 c (4 - codeSize c) != (16, 9)) = true := by
  native_decide

theorem sq0K16_empty_ne {c : OCode} {x : Nat} (h : clockSq0 (c, x) = 16) :
    tmCost (fun _ => false) 16 c x ≠ (16, 9) :=
  sq0_empty_ne_of_table (k := 4) (by norm_num) sq0K16_table h

/-- DISCLOSED native chunk (7): threshold-oracle witness at
`(16,9)`. -/
theorem sq0K16_oracle :
    tmCost (fun n => decide (n ≤ 1)) 16
      (.rfind' (.prec .query .query)) 0 = (16, 9) := by
  native_decide

theorem sq0K16_oracleAttains : OracleAttainsAt clockSq0 16 9 :=
  ⟨.rfind' (.prec .query .query), 0, fun n => decide (n ≤ 1),
    by decide, sq0K16_oracle⟩

theorem sq0K16_gap :
    OracleAttainsAt clockSq0 16 9 ∧ ¬ EmptyAttainsAt clockSq0 16 9 :=
  ⟨sq0K16_oracleAttains, by
    rintro ⟨c, x, hκ, hcost⟩
    exact sq0K16_empty_ne hκ hcost⟩

theorem clockSq0_not_attainable' : ¬ AttainableBreakingClock clockSq0 := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 16 9 sq0K16_oracleAttains
  exact sq0K16_empty_ne hκ hcost

#print axioms query_bound
#print axioms tmCost_query_bound
#print axioms conjBound_false_sq1
#print axioms conjBound_false_sq0
#print axioms sq1K64_table
#print axioms sq1K64_gap
#print axioms clockSq1_not_attainable'
#print axioms sq0K16_table
#print axioms sq0K16_gap
#print axioms clockSq0_not_attainable'

end SquaredBoundShadow
