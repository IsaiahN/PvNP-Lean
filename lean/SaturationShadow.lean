import SlotIIAtom

/-!
# Saturation shadow: general attainability for syntactic size clocks
(`2^size` and `size^2`, class 1b), design/shadow only.

Question: for a size clock `κ = F(size)` with `F = 2^s` or `F = s^2`,
does every oracle-attained query count at clock value `K` have an
empty-oracle witness at the same clock value (attainability,
A4-at-clock-grade)? Combined clocks and generic clock-richness
conditions are separate rooms and are not treated here.
No filler existence is claimed, no P vs NP claim, no circuit lower
bound.

Machinery (codeSize, evalB, costB, generation by size, pumpCode,
padPair, completeness of the generated tables) is replayed from
`CandidateAttainShadow.lean` with attribution at each block; that
file is sister-owned and is not edited here.

Disclosed `native_decide` chunks (compiled evaluation, axiom
`Lean.ofReduceBool`, named here and printed by `#print axioms`):
`size4F16_table`, `size4F16_attains35`. Kernel `decide` over
generated tables was already observed stuck on generation
beta-redexes (CandidateAttainShadow item1_08 note); these two
chunks are the disclosed fallback. Every other theorem is kernel
(standard trio or axiom-free as printed); the separating witness
`witness4_oracle` is kernel `decide +kernel`.
-/

namespace SaturationShadow

open SlotIIAtom

/-! ## Replay block 1: codeSize, pumpCode (from CandidateAttainShadow) -/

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

/-- Replay (CandidateAttainShadow): decidable equality on codes,
needed by the leaf `decide` cases of `mem_exactList` below. -/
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

theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

/-! ## Replay block 2: evalB/costB evaluator (from CandidateAttainShadow) -/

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

/-! ## Replay block 3: generation by exact size and its completeness
(from CandidateAttainShadow: getD lemmas, codesBySize_length,
codesBySize_succ_eq, exactList_succ, exactOf_codesBySize,
mem_codesExactSucc_*, mem_exactList, mem_codesUpTo_self,
codesUpTo_subset_succ, mem_codesUpTo_mono; replayed verbatim). -/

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

/-! ## Replay block 4: pair-with-zero padding (from CandidateAttainShadow) -/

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

/-- Replay (CandidateAttainShadow `attainable_sizeClock_small`):
pump + pair padding attains every `q'` with `2q'+1 ≤ s` of matching
parity at exact size `s`, any clock value `≥ 1`. -/
theorem attainable_sizeClock_small (F : Nat → Nat) (s q' : Nat)
    (hs : 2 * q' + 1 ≤ s) (hpar : Even (s - (2 * q' + 1)))
    (hF : 1 ≤ F s) :
    ∃ c, codeSize c = s
      ∧ tmCost (fun _ => false) (F s) c 0 = (F s, q') := by
  obtain ⟨k, hk⟩ : ∃ k, s - (2 * q' + 1) = 2 * k := by
    obtain ⟨k, hk⟩ := hpar
    exact ⟨k, by omega⟩
  refine ⟨padPair (pumpCode q') k, ?_, ?_⟩
  · rw [padPair_size, codeSize_pumpCode]
    omega
  · rw [padPair_tmCost]
    obtain ⟨k0, hk0⟩ : ∃ k0, F s = k0 + 1 := ⟨F s - 1, by omega⟩
    rw [hk0]
    exact pump_tmCost_any (fun _ => false) k0 q' 0 (Nat.zero_le k0)

/-! ## Clock-grade attainability vocabulary -/

def EmptyAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x, κ (c, x) = K ∧ tmCost (fun _ => false) K c x = (K, q')

def OracleAttainsAt (κ : OCode × Nat → Nat) (K q' : Nat) : Prop :=
  ∃ c x O, κ (c, x) = K ∧ tmCost O K c x = (K, q')

/-- Breaking-grade attainability for a clock function: every
oracle-attained `(K, q')` is empty-attained at the same clock value. -/
def AttainableBreakingClock (κ : OCode × Nat → Nat) : Prop :=
  ∀ K q', OracleAttainsAt κ K q' → EmptyAttainsAt κ K q'

/-! ## Named size clocks -/

def clockPow : OCode × Nat → Nat := fun p => 2 ^ codeSize p.1

def clockSqSize : OCode × Nat → Nat := fun p => (codeSize p.1) ^ 2

/-- Code-only clocks in the pump range, via replayed
`attainable_sizeClock_small`: for `2^size` and `size^2`, every `q'`
with `2q'+1 ≤ s` of matching parity is empty-attained at clock
`F s`. Injectivity of the clock in `s` blocks R2 outside this range
(pump size must equal `s` exactly). -/
theorem pow_pump_range (s q' : Nat) (hs : 2 * q' + 1 ≤ s)
    (hpar : Even (s - (2 * q' + 1))) :
    EmptyAttainsAt clockPow (2 ^ s) q' := by
  obtain ⟨c, hsize, hcost⟩ :=
    attainable_sizeClock_small (fun s => 2 ^ s) s q' hs hpar
      (Nat.one_le_pow s 2 (by norm_num))
  refine ⟨c, 0, by simp [clockPow, hsize], ?_⟩
  simpa using hcost

theorem sqsize_pump_range (s q' : Nat) (hs : 2 * q' + 1 ≤ s)
    (hpar : Even (s - (2 * q' + 1))) :
    EmptyAttainsAt clockSqSize (s ^ 2) q' := by
  obtain ⟨c, hsize, hcost⟩ :=
    attainable_sizeClock_small (fun s => s ^ 2) s q' hs hpar
      (Nat.one_le_pow 2 s (by omega))
  refine ⟨c, 0, by simp [clockSqSize, hsize], ?_⟩
  simpa using hcost

/-! ## Arithmetic helpers for square-clock values -/

theorem eq_of_sq_eq {a b : Nat} (h : a ^ 2 = b ^ 2) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h3 : a ^ 2 < b ^ 2 :=
      Nat.pow_lt_pow_left hlt (by norm_num : (2:Nat) ≠ 0)
    omega
  · exact heq
  · have h3 : b ^ 2 < a ^ 2 :=
      Nat.pow_lt_pow_left hgt (by norm_num : (2:Nat) ≠ 0)
    omega

/-! ## 1b verdict: gap at s=4, F=16 (both 2^size and size^2)

DISCLOSED native chunk `size4F16_table`: compiled evaluation shows
the empty spectrum at exact size 4, fuel 16 is a subset of
`{0,1,2,3,5}` (attainment of each member is kernel-decided below);
in particular `(16,4)` is empty-unattainable. This corrects the
item1_13 record phrase "empty exactly {0,1,2,3,4,5,6,8,9}": that set
is the ORACLE spectrum (compiled probe, loop_saturation_01), and the
native theorem there proved only the subset direction.
The oracle side is a single kernel-`decide` witness. -/

theorem size4F16_table :
    (exactList 4).all (fun c => (List.range 16).all (fun x =>
      let v := costB (fun _ => false) 16 c x
      v == (16, 0) || v == (16, 1) || v == (16, 2) || v == (16, 3)
        || v == (16, 5))) = true := by
  native_decide

theorem size4_empty_ne4 {c : OCode} {x : Nat}
    (hc : codeSize c = 4) (hx : x < 16) :
    costB (fun _ => false) 16 c x ≠ (16, 4) := by
  have hmem : c ∈ exactList 4 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hxmem : x ∈ List.range 16 := List.mem_range.mpr hx
  have hall := List.all_eq_true.mp size4F16_table c hmem
  have hallx := List.all_eq_true.mp hall x hxmem
  intro hcon
  rw [hcon] at hallx
  simp at hallx

theorem size4_tmCost_ne4 {c : OCode} {x : Nat} (hc : codeSize c = 4) :
    tmCost (fun _ => false) 16 c x ≠ (16, 4) := by
  by_cases hx : x < 16
  · rw [← costB_eq_tmCost]
    exact size4_empty_ne4 hc hx
  · have hg := tmCost_guard (O := fun _ => false) (k := 15) (c := c)
      (x := x) (by omega)
    rw [hg]
    simp

/-- Empty attainment of the subset spectrum members (kernel decide),
so the subset `{0,1,2,3,5}` is the exact empty spectrum at s=4. -/
theorem size4_empty_attains :
    tmCost (fun _ => false) 16 (.pair .zero (.rfind' .zero)) 0 = (16, 0)
    ∧ tmCost (fun _ => false) 16 (.pair .zero (.rfind' .query)) 0 = (16, 1)
    ∧ tmCost (fun _ => false) 16 (.pair .query (.rfind' .query)) 0 = (16, 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← costB_eq_tmCost] <;> decide

/-- DISCLOSED native chunk `size4F16_attains35`: compiled evaluation
attains `(16,3)` and `(16,5)` at exact size 4 (kernel `decide` over
the `prec` evaluator stuck to reduce; see header). Together with
`size4F16_table` and `size4_empty_attains` this makes the empty
spectrum at s=4 exactly `{0,1,2,3,5}`. -/
theorem size4F16_attains35 :
    ((exactList 4).flatMap fun c => (List.range 16).map fun x =>
      costB (fun _ => false) 16 c x).contains (16, 3) = true
    ∧ ((exactList 4).flatMap fun c => (List.range 16).map fun x =>
      costB (fun _ => false) 16 c x).contains (16, 5) = true := by
  native_decide

def witness4 : OCode := .pair .zero (.rfind' .query)

theorem witness4_size : codeSize witness4 = 4 := rfl

/-- Kernel-decided oracle witness: mask bits {0,1,4} set, bit 9
clear (mask 19 by `Nat.testBit`). Iterations query 0,1,4 (true,
continue) then 9 (false, stop): 4 queries. -/
theorem witness4_oracle :
    tmCost (fun n => Nat.testBit 19 n) 16 (.pair .zero (.rfind' .query)) 0
      = (16, 4) := by
  rw [← costB_eq_tmCost]
  decide +kernel

theorem clockPow_not_attainable : ¬ AttainableBreakingClock clockPow := by
  intro hA
  have hor : OracleAttainsAt clockPow 16 4 :=
    ⟨.pair .zero (.rfind' .query), 0, fun n => Nat.testBit 19 n,
      by decide, witness4_oracle⟩
  obtain ⟨c, x, hκ, hcost⟩ := hA 16 4 hor
  have hsize : codeSize c = 4 := by
    have h2s : (2:Nat) ^ codeSize c = 16 := by
      simpa [clockPow] using hκ
    have hlt : codeSize c < 2 ^ codeSize c := Nat.lt_two_pow_self
    set s := codeSize c with hsdef
    have hpos : 1 ≤ s := by rw [hsdef]; exact codeSize_pos c
    have hlt16 : s < 16 := by omega
    interval_cases s <;> norm_num at h2s <;> rfl
  exact size4_tmCost_ne4 hsize hcost

theorem clockSqSize_not_attainable : ¬ AttainableBreakingClock clockSqSize := by
  intro hA
  have hor : OracleAttainsAt clockSqSize 16 4 :=
    ⟨.pair .zero (.rfind' .query), 0, fun n => Nat.testBit 19 n,
      by decide, witness4_oracle⟩
  obtain ⟨c, x, hκ, hcost⟩ := hA 16 4 hor
  have hsize : codeSize c = 4 := by
    have h2 : (codeSize c) ^ 2 = 4 ^ 2 := by
      have := hκ
      simp only [clockSqSize] at this
      have h16 : (4:Nat) ^ 2 = 16 := by norm_num
      rw [← h16] at this
      exact this
    exact eq_of_sq_eq h2
  exact size4_tmCost_ne4 hsize hcost

#print axioms pow_pump_range
#print axioms sqsize_pump_range
#print axioms size4F16_table
#print axioms size4_empty_ne4
#print axioms size4_tmCost_ne4
#print axioms size4_empty_attains
#print axioms size4F16_attains35
#print axioms witness4_oracle
#print axioms clockPow_not_attainable
#print axioms clockSqSize_not_attainable

end SaturationShadow
