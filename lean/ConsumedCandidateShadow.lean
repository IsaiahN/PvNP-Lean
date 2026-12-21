import SlotIIAtom

/-!
# Consumed-clock candidates + C3 numerals (new room, shadow only)

No filler existence is claimed, no P vs NP claim, no circuit lower
bound. Base HEAD 763451ee. Sister files `CandidateAttainShadow.lean`
(item1 room) and `CandidateInventShadow.lean` (invention room) are
READ ONLY here: machinery is replayed from
`CandidateAttainShadow.lean` (HEAD) with attribution, so this file
stands alone against `SlotIIAtom`.

Task 1 cost definition (precise): `Alg = OCode \times Nat`. For
`p = (c, x)`, allotment `fuelOf p = 2^(codeSize c + x + 4)`, budget
`budgetOf p = fuelOf p + codeSize c + 1`. The consumed-clock cost is
`costFun O p = (clockFun p, queries)`, where `clockFun p` is the
steps CONSUMED by `evalB2` at the empty oracle (the full budget on
exhaustion, `none`), and `queries` is the query count of `evalB2 O`
at the same allotment/budget (0 on exhaustion). The cost is TOTAL
on all codes/inputs: `evalB2`, `clockFun` and `costFun` are total
functions (the `none` cases are charged the stated sentinels).
Queries projection: by `TM2SlotShadow` Task A at HEAD 763451ee
(`costFun_eq_tmCost_snd`, `costB2_snd_eq_tmCost_snd`,
`evalB2_some_projection`), the queries coordinate of this cost
equals the `tmCost` actions coordinate at allotted fuel `fuelOf p`
for every oracle; only the bits coordinate diverges (consumed
steps vs allotted fuel). That projection is CITED, not reproved.

Task 2: C3 diagonal numerals `q* = 0..5` at the V1 natural clock
`size + input + 1 = 5`, replaying the clock-3 completeness pattern
of `CandidateAttainShadow` (`mem_codesUpTo_self`,
`clock3_complete`) at clock 5. Disclosed `native_decide` is used
only for the two finite clock-5 table exclusions (empty spectrum
no-4, finite-mask oracle no-5); those theorems carry
`Lean.ofReduceBool`, visible in `#print axioms`. All other
theorems are kernel standard trio.
-/

namespace ConsumedCandidateShadow

open SlotIIAtom

/-! ## Replay from CandidateAttainShadow (attribution): codeSize,
codeEqB/DecidableEq instance, tmCost_mem, evalB/costB -/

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

theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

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

/-! ## Replay from CandidateAttainShadow (attribution): generated
code tables `codesUpTo` and completeness `mem_codesUpTo_self`,
plus monotonicity (HEAD lines 1897-1917). -/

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

/-- Size-clock spectrum: codes of exact size `s`, clock `F s`,
inputs below the fuel guard bound. -/
def sizeSpectrum (F : Nat → Nat) (s : Nat) (O : Nat → Bool) : List Cost :=
  (codesUpTo s).flatMap fun c =>
    if codeSize c = s then
      (List.range (F s)).map fun x => costB O (F s) c x
    else []

/-! ## Class 1: size clocks. Completeness of the generated table. -/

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
  intro c hc
  induction d with
  | zero => simpa using hc
  | succ d ih =>
    have h1 : c ∈ codesUpTo (m + d) := ih (by omega)
    have h2 := codesUpTo_subset_succ (m + d) c h1
    rwa [show m + (d + 1) = (m + d) + 1 by omega]

/-- Generalised completeness: every code of size `<= n` is in the
generated table `codesUpTo n` (the clock-5 analogue of
`mem_codesUpTo2_of_size_le` / `clock3_complete`). -/
theorem mem_codesUpTo_of_size_le {n : Nat} {c : OCode} (h : codeSize c <= n) :
    c ∈ codesUpTo n := by
  apply mem_codesUpTo_mono (m := codeSize c) (n := n) h
  exact mem_codesUpTo_self c

/-! ## Replay from CandidateAttainShadow class 4 (attribution):
`evalB2`, the consumed clock and cost, and their two bounds. -/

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

theorem evalB2_queries_le_consumed :
    ∀ (B F : Nat) (c : OCode) (x : Nat) (O : Nat → Bool)
      (y q cons : Nat),
      evalB2 O B F c x = some (y, q, cons) → q ≤ cons := by
  intro B
  induction B with
  | zero =>
    intro F c x O y q cons h
    simp [evalB2] at h
  | succ B ih =>
    intro F c x O y q cons h
    cases F with
    | zero => simp [evalB2] at h
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | query =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cf x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cg x with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              have i1 := ih (F + 1) cf x O y1 q1 c1 h1
              have i2 := ih (F + 1) cg x O y2 q2 c2 h2
              omega
        · simp [evalB2, hx] at h
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cg x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cf y1 with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              have i1 := ih (F + 1) cf y1 O y2 q2 c2 h2
              have i2 := ih (F + 1) cg x O y1 q1 c1 h1
              omega
        · simp [evalB2, hx] at h
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2, hx, guard_true, Nat.unpaired, Nat.unpair_pair] at h
            exact ih (F + 1) cf a O y q cons h
          | succ n =>
            cases h1 : evalB2 O B (F + 1) cf a with
            | none => simp [evalB2, hx, h1] at h
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              cases h2 : evalB2 O B F (.prec cf cg) (Nat.pair a n) with
              | none => simp [evalB2, hx, h1, h2] at h
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                cases h3 : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none => simp [evalB2, hx, h1, h2, h3] at h
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  simp [evalB2, hx, h1, h2, h3] at h
                  have i1 := ih (F + 1) cf a O _ qb cb h1
                  have i2 := ih F (.prec cf cg) (Nat.pair a n) O i qi ci h2
                  have i3 := ih (F + 1) cg (Nat.pair a (Nat.pair n i)) O z qz cz h3
                  omega
        · simp [evalB2, hx] at h
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2 O B (F + 1) cf (Nat.pair a m) with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            have icf := ih (F + 1) cf (Nat.pair a m) O y0 qx cx h1
            by_cases hy : y0 = 0
            · simp [evalB2, hx, h1, hy] at h
              omega
            · cases h2 : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalB2, hx, h1, h2, hy] at h
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                simp [evalB2, hx, h1, h2, hy] at h
                have irec := ih F (.rfind' cf) (Nat.pair a (m + 1)) O res qr cr h2
                omega
        · simp [evalB2, hx] at h

def fuelOf (p : OCode × Nat) : Nat := 2 ^ (codeSize p.1 + p.2 + 4)

def budgetOf (p : OCode × Nat) : Nat := fuelOf p + codeSize p.1 + 1

/-- Evaluator-computed clock: steps consumed at the empty oracle
(all of the budget if evaluation exhausts). -/
def clockFun (p : OCode × Nat) : Nat :=
  match evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | some (_, _, c) => c
  | none => budgetOf p

/-- Class-4 cost: (evaluator-consumed clock, oracle queries). -/
def costFun (O : Nat → Bool) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2 O (budgetOf p) (fuelOf p) p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

/-- Empty-oracle queries never exceed the empty-oracle consumed
clock (same evaluator, same oracle): the bound the evasion uses. -/
theorem costFun_empty_queries_le_clock {p : OCode × Nat} :
    (costFun (fun _ => false) p).2 ≤ clockFun p := by
  unfold costFun clockFun
  cases h1 : evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | none => simp
  | some r =>
    obtain ⟨y, q, c⟩ := r
    have hle := evalB2_queries_le_consumed (budgetOf p) (fuelOf p) p.1 p.2
      (fun _ => false) y q c h1
    simp [h1]
    exact hle

theorem evalB2_consumed_pos :
    ∀ (B F : Nat) (c : OCode) (x : Nat) (O : Nat → Bool)
      (y q cons : Nat),
      evalB2 O B F c x = some (y, q, cons) → 1 ≤ cons := by
  intro B
  induction B with
  | zero =>
    intro F c x O y q cons h
    simp [evalB2] at h
  | succ B ih =>
    intro F c x O y q cons h
    cases F with
    | zero => simp [evalB2] at h
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | query =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cf x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cg x with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              omega
        · simp [evalB2, hx] at h
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cg x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cf y1 with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              omega
        · simp [evalB2, hx] at h
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2, hx, guard_true, Nat.unpaired, Nat.unpair_pair] at h
            exact ih (F + 1) cf a O y q cons h
          | succ n =>
            cases h1 : evalB2 O B (F + 1) cf a with
            | none => simp [evalB2, hx, h1] at h
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              cases h2 : evalB2 O B F (.prec cf cg) (Nat.pair a n) with
              | none => simp [evalB2, hx, h1, h2] at h
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                cases h3 : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none => simp [evalB2, hx, h1, h2, h3] at h
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  simp [evalB2, hx, h1, h2, h3] at h
                  omega
        · simp [evalB2, hx] at h
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2 O B (F + 1) cf (Nat.pair a m) with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            by_cases hy : y0 = 0
            · simp [evalB2, hx, h1, hy] at h
              omega
            · cases h2 : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalB2, hx, h1, h2, hy] at h
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                simp [evalB2, hx, h1, h2, hy] at h
                omega
        · simp [evalB2, hx] at h

theorem clockFun_pos (p : OCode × Nat) : 1 ≤ clockFun p := by
  unfold clockFun
  cases h : evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | none =>
    simp [budgetOf, fuelOf]
  | some r =>
    obtain ⟨y, q, c⟩ := r
    simp only [h]
    exact evalB2_consumed_pos _ _ _ _ _ _ _ _ h

/-! ## Task 1: loop families at the consumed clock

`loopCode` is the item1_11 loop (rfind' of comp query right):
at input `pair 0 m` its guard queries the oracle at `m`. The
empty oracle stops after one iteration (consumed 4, queries 1);
an oracle true below `m + d` iterates `d + 1` times (queries
`d + 1`) within the same allotment, provided the pair guards
`(m + j)^2` fit the fuel. `loopCode` and `loopPair` replayed
from CandidateAttainShadow item1_11 (attribution). -/

def loopCode : OCode := .rfind' (.comp .query .right)

def loopPair : OCode × Nat := (loopCode, 0)

theorem pair_zero_eq (m : Nat) : Nat.pair 0 m = m * m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp [Nat.pair]

/-- Iteration formula for the loop guard, by induction on the
remaining iteration count `d`. Fuel condition `C(m,d,F)`:
`(m+d)^2 + d + 1 <= F` (the pair guard at the last level). -/
theorem evalB2_loop_iter :
    ∀ (d m B F : Nat),
      d + 3 ≤ B → (m + d) * (m + d) + d + 1 ≤ F →
      evalB2 (fun k => decide (k < m + d)) B F loopCode (Nat.pair 0 m)
        = some (m + d, d + 1, 4 * (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro m B F hB hF
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 3 := ⟨B - 3, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [Nat.add_zero] at hF
    have hpair := pair_zero_eq m
    have hguard : Nat.pair 0 m ≤ F := by
      rw [hpair]
      have hle : m * m ≤ F := by omega
      exact hle
    have hmF : m ≤ F + 1 := by
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        have h2 : (m + 1) * (m + 1) ≤ F := by omega
        omega
    have hcomp : evalB2 (fun k => decide (k < m + 0)) (B + 2) (F + 1 + 1)
        (.comp .query .right) (Nat.pair 0 m) = some (0, 1, 3) := by
      have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
      simp [evalB2, hg1, hmF, Nat.unpair_pair]
    simp only [Nat.add_zero] at hcomp ⊢
    have hmF0 : m ≤ F := by
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        omega
    simp [loopCode, evalB2, hguard, hcomp, hmF, hmF0, Nat.unpair_pair]
  | succ d ih =>
    intro m B F hB hF
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 4 := ⟨B - 4, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hpair := pair_zero_eq m
    have hguard : Nat.pair 0 m ≤ F := by
      rw [hpair]
      have hle : m * m ≤ (m + (d + 1)) * (m + (d + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmF : m ≤ F + 1 := by
      have hle : m * m ≤ (m + (d + 1)) * (m + (d + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        have hle2 : (m + 1) * (m + 1)
            ≤ (m + 1 + (d + 1)) * (m + 1 + (d + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    have hO : decide (m < m + (d + 1)) = true := by
      simp only [decide_eq_true_eq]
      omega
    have hcomp : evalB2 (fun k => decide (k < m + (d + 1))) (B + 3) (F + 1 + 1)
        (.comp .query .right) (Nat.pair 0 m) = some (1, 1, 3) := by
      have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
      simp [evalB2, hg1, hmF, hO, Nat.unpair_pair]
    have hrec := ih (m + 1) (B + 3) F (by omega) (by
      have e : (m + 1) + d = m + (d + 1) := by omega
      rw [e]
      omega)
    have hthr : (m + 1) + d = m + (d + 1) := by omega
    rw [hthr] at hrec
    rw [show (d + 1) + 1 = 1 + (d + 1) from by omega,
      show 4 * (1 + (d + 1)) = 1 + 3 + 4 * (d + 1) from by ring]
    have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
    have hmF0 : m ≤ F := by
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        have hle2 : (m + 1) * (m + 1)
            ≤ (m + 1 + (d + 1)) * (m + 1 + (d + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    simp [loopCode, evalB2, hguard, hg1, hmF, hmF0, hO, hcomp, hrec, Nat.unpair_pair]
    rw [show OCode.rfind' (OCode.comp OCode.query OCode.right) = loopCode from rfl, hrec]
    rfl

/-- Padding tree: consumed `2n+1`, queries 0, at any oracle. -/
def padTree : Nat → OCode
  | 0 => .zero
  | n + 1 => .pair (padTree n) .zero

def padVal : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.pair (padVal n) 0

theorem evalB2_padTree (O : Nat → Bool) :
    ∀ (n B F x : Nat), n + 2 ≤ B → x < F →
      evalB2 O B F (padTree n) x = some (padVal n, 0, 2 * n + 1) := by
  intro n
  induction n with
  | zero =>
    intro B F x hB hx
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp [evalB2, padTree, padVal, show x ≤ F by omega]
  | succ n ih =>
    intro B F x hB hx
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hpad := ih B (F + 1) x (by omega) (by omega)
    have hz : evalB2 O B (F + 1) .zero x = some (0, 0, 1) := by
      obtain ⟨B1, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
      simp [evalB2, show x ≤ F by omega]
    rw [show 2 * (n + 1) + 1 = 1 + (2 * n + 1) + 1 from by omega]
    simp [evalB2, padTree, padVal, show x ≤ F by omega, hpad, hz]

/-- Padded loop family: `pair loopCode (padTree n)` at input 0.
Empty consumed grows linearly in `n` (padding pays consumed
steps, no queries); the oracle iteration count is capped only
by the pair guard against the allotment `2^(2n+10)`. -/
def loopPadCode (n : Nat) : OCode := .pair loopCode (padTree n)

def loopPadPair (n : Nat) : OCode × Nat := (loopPadCode n, 0)

theorem codeSize_loopCode : codeSize loopCode = 4 := rfl

theorem codeSize_padTree : ∀ n, codeSize (padTree n) = 2 * n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [padTree, codeSize, ih]; omega

theorem codeSize_loopPadCode (n : Nat) :
    codeSize (loopPadCode n) = 2 * n + 6 := by
  simp [loopPadCode, codeSize, codeSize_loopCode, codeSize_padTree]
  omega

theorem fuelOf_loopPadPair (n : Nat) :
    fuelOf (loopPadPair n) = 2 ^ (2 * n + 10) := by
  simp [fuelOf, loopPadPair, codeSize_loopPadCode]

/-- Exponential allotment dominates the quadratic pair guard at
iteration count `t = 2n+6` (the `t` used below), for all `n`. -/
theorem pow_bound : ∀ n,
    (2 * n + 6) * (2 * n + 6) + (2 * n + 6) + 1 ≤ 2 ^ (2 * n + 10) := by
  intro n
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hstep : (2 * (n + 1) + 6) * (2 * (n + 1) + 6)
        ≤ 4 * ((2 * n + 6) * (2 * n + 6)) := by
      have hle : 2 * (n + 1) + 6 ≤ 2 * (2 * n + 6) := by omega
      calc (2 * (n + 1) + 6) * (2 * (n + 1) + 6)
          ≤ (2 * (2 * n + 6)) * (2 * (2 * n + 6)) :=
            Nat.mul_le_mul hle hle
        _ = 4 * ((2 * n + 6) * (2 * n + 6)) := by ring
    have hpow : (2 : Nat) ^ (2 * (n + 1) + 10) = 4 * 2 ^ (2 * n + 10) := by
      rw [show 2 * (n + 1) + 10 = (2 * n + 10) + 2 by omega, pow_add]
      ring
    omega

/-- One pair step at the padded loop: subcalls at `(B, F+1)`. -/
theorem evalB2_pair_loopPad {O : Nat → Bool} {B F n v q c : Nat}
    (hloop : evalB2 O B (F + 1) loopCode 0 = some (v, q, c))
    (hpad : evalB2 O B (F + 1) (padTree n) 0
      = some (padVal n, 0, 2 * n + 1)) :
    evalB2 O (B + 1) (F + 1) (.pair loopCode (padTree n)) 0
      = some (Nat.pair v (padVal n), q, 1 + c + (2 * n + 1)) := by
  simp [evalB2, hloop, hpad, show (0 : Nat) ≤ F from Nat.zero_le F]

theorem pad_eval_at (n : Nat) (O : Nat → Bool) :
    evalB2 O (fuelOf (loopPadPair n) + codeSize (loopPadCode n))
        (fuelOf (loopPadPair n)) (padTree n) 0
      = some (padVal n, 0, 2 * n + 1) := by
  apply evalB2_padTree
  · rw [fuelOf_loopPadPair, codeSize_loopPadCode]
    have hb := pow_bound n
    omega
  · rw [fuelOf_loopPadPair]
    have hpos : 0 < 2 ^ (2 * n + 10) := Nat.pow_pos (by norm_num)
    omega

/-- Padded-loop evaluation at its own allotment/budget, from a
loop evaluation at the subcall budget/fuel. -/
theorem evalB2_loopPad_at {O : Nat → Bool} {n v q c : Nat}
    (hloop : evalB2 O (fuelOf (loopPadPair n) + codeSize (loopPadCode n))
        (fuelOf (loopPadPair n)) loopCode 0 = some (v, q, c)) :
    evalB2 O (budgetOf (loopPadPair n)) (fuelOf (loopPadPair n))
        (loopPadCode n) 0
      = some (Nat.pair v (padVal n), q, 1 + c + (2 * n + 1)) := by
  obtain ⟨F, hF⟩ : ∃ F', fuelOf (loopPadPair n) = F' + 1 :=
    ⟨fuelOf (loopPadPair n) - 1, by
      rw [fuelOf_loopPadPair]
      have hpos : 0 < 2 ^ (2 * n + 10) := Nat.pow_pos (by norm_num)
      omega⟩
  have hbud : budgetOf (loopPadPair n)
      = (fuelOf (loopPadPair n) + codeSize (loopPadCode n)) + 1 := rfl
  rw [hF] at hloop
  have hpad := pad_eval_at n O
  rw [hF] at hpad
  rw [hbud, hF]
  show evalB2 O ((F + 1 + codeSize (loopPadCode n)) + 1) (F + 1)
      (.pair loopCode (padTree n)) 0 = _
  exact evalB2_pair_loopPad hloop hpad

theorem loop_eval_empty_at (n : Nat) :
    evalB2 (fun _ => false)
        (fuelOf (loopPadPair n) + codeSize (loopPadCode n))
        (fuelOf (loopPadPair n)) loopCode 0 = some (0, 1, 4) := by
  have h := evalB2_loop_iter 0 0
    (fuelOf (loopPadPair n) + codeSize (loopPadCode n))
    (fuelOf (loopPadPair n)) (by
    rw [fuelOf_loopPadPair, codeSize_loopPadCode]
    have hb := pow_bound n
    omega) (by
    rw [fuelOf_loopPadPair]
    have hpos : 0 < 2 ^ (2 * n + 10) := Nat.pow_pos (by norm_num)
    omega)
  simpa [pair_zero_eq] using h

theorem loop_eval_oracle_at (n : Nat) :
    evalB2 (fun k => decide (k < 2 * n + 6))
        (fuelOf (loopPadPair n) + codeSize (loopPadCode n))
        (fuelOf (loopPadPair n)) loopCode 0
      = some (2 * n + 6, 2 * n + 7, 4 * (2 * n + 7)) := by
  have h := evalB2_loop_iter (2 * n + 6) 0
    (fuelOf (loopPadPair n) + codeSize (loopPadCode n))
    (fuelOf (loopPadPair n)) (by
    rw [fuelOf_loopPadPair, codeSize_loopPadCode]
    have hb := pow_bound n
    omega) (by
    rw [fuelOf_loopPadPair]
    have hb := pow_bound n
    simp only [zero_add]
    omega)
  simpa [pair_zero_eq] using h

/-- Empty consumed clock of the padded loop: `2n + 6`. -/
theorem clockFun_loopPadPair (n : Nat) :
    clockFun (loopPadPair n) = 2 * n + 6 := by
  unfold clockFun
  show (match evalB2 (fun _ => false) (budgetOf (loopPadPair n))
    (fuelOf (loopPadPair n)) (loopPadCode n) 0 with
    | some (_, _, c) => c | none => budgetOf (loopPadPair n)) = 2 * n + 6
  rw [evalB2_loopPad_at (loop_eval_empty_at n)]
  show (1 + 4 + (2 * n + 1) : Nat) = 2 * n + 6
  omega

/-- Empty consumed cost of the padded loop: `(2n+6, 1)`. -/
theorem costFun_loopPad_empty (n : Nat) :
    costFun (fun _ => false) (loopPadPair n) = (2 * n + 6, 1) := by
  unfold costFun
  rw [clockFun_loopPadPair]
  show (2 * n + 6, match evalB2 (fun _ => false) (budgetOf (loopPadPair n))
    (fuelOf (loopPadPair n)) (loopPadCode n) 0 with
    | some (_, q, _) => q | none => 0) = (2 * n + 6, 1)
  rw [evalB2_loopPad_at (loop_eval_empty_at n)]

/-- Oracle consumed cost of the padded loop at threshold
`t = 2n+6`: `(2n+6, 2n+7)` (bits is the EMPTY clock `2n+6`
by the definition of `costFun`; actions is `t + 1`). -/
theorem costFun_loopPad_oracle (n : Nat) :
    costFun (fun k => decide (k < 2 * n + 6)) (loopPadPair n)
      = (2 * n + 6, 2 * n + 7) := by
  unfold costFun
  rw [clockFun_loopPadPair]
  show (2 * n + 6, match evalB2 (fun k => decide (k < 2 * n + 6))
    (budgetOf (loopPadPair n)) (fuelOf (loopPadPair n)) (loopPadCode n) 0 with
    | some (_, q, _) => q | none => 0) = (2 * n + 6, 2 * n + 7)
  rw [evalB2_loopPad_at (loop_eval_oracle_at n)]

/-- The unpadded loop pair: empty clock 4 (item1_11 `loopClock`,
here via `evalB2_loop_iter` at `d = 0`). -/
theorem clockFun_loopPair : clockFun loopPair = 4 := by
  have h := evalB2_loop_iter 0 0 (budgetOf (loopCode, 0)) (fuelOf (loopCode, 0))
    (by norm_num [budgetOf, fuelOf, codeSize_loopCode])
    (by norm_num [fuelOf, codeSize_loopCode])
  unfold clockFun
  show (match evalB2 (fun _ => false) (budgetOf (loopCode, 0))
    (fuelOf (loopCode, 0)) loopCode 0 with
    | some (_, _, c) => c | none => budgetOf (loopCode, 0)) = 4
  rw [show evalB2 (fun _ => false) (budgetOf (loopCode, 0))
      (fuelOf (loopCode, 0)) loopCode 0 = some (0, 1, 4) from by
      simpa [pair_zero_eq] using h]

/-- Fixed-loop family (item1_11 scale): oracle threshold `t <= 15`
gives `(4, t+1)`. Gap points `(4, q)`, `2 <= q <= 16`: bounded
(bits fixed at 4, actions `<= 16` by the allotment guard). -/
theorem costFun_loop_oracle {t : Nat} (ht : t ≤ 15) :
    costFun (fun k => decide (k < t)) loopPair = (4, t + 1) := by
  have h := evalB2_loop_iter t 0 (budgetOf (loopCode, 0)) (fuelOf (loopCode, 0))
    (by norm_num [budgetOf, fuelOf, codeSize_loopCode]; omega)
    (by
      have hle : t * t ≤ 15 * 15 := Nat.mul_le_mul ht ht
      norm_num [fuelOf, codeSize_loopCode]
      omega)
  unfold costFun
  rw [clockFun_loopPair]
  show (4, match evalB2 (fun k => decide (k < t)) (budgetOf (loopCode, 0))
    (fuelOf (loopCode, 0)) loopCode 0 with
    | some (_, q, _) => q | none => 0) = (4, t + 1)
  rw [show evalB2 (fun k => decide (k < t)) (budgetOf (loopCode, 0))
      (fuelOf (loopCode, 0)) loopCode 0
      = some (t, t + 1, 4 * (t + 1)) from by simpa [pair_zero_eq] using h]

/-- Any point with queries above bits is empty-unattainable at
the consumed clock, for every code (the bound
`costFun_empty_queries_le_clock`: empty queries <= empty
consumed). -/
theorem costFun_empty_ne_of_gt {C q : Nat} (h : C < q) {p : OCode × Nat} :
    costFun (fun _ => false) p ≠ (C, q) := by
  intro hh
  have hle := costFun_empty_queries_le_clock (p := p)
  have hC : clockFun p = C := congrArg Prod.fst hh
  rw [hh] at hle
  simp only [] at hle
  omega

/-- The padded-loop gap points `G_n = (2n+6, 2n+7)`. -/
def gapPoint (n : Nat) : Cost := (2 * n + 6, 2 * n + 7)

theorem gapPoint_oracle_attained (n : Nat) :
    costFun (fun k => decide (k < 2 * n + 6)) (loopPadPair n)
      = gapPoint n :=
  costFun_loopPad_oracle n

theorem gapPoint_empty_unattainable (n : Nat) (p : OCode × Nat) :
    costFun (fun _ => false) p ≠ gapPoint n :=
  costFun_empty_ne_of_gt (by simp [gapPoint])

/-- Conditional obstruction: a `Qb` false at every `G_n` has no
bounded-violators bound, since `bits G_n + actions G_n = 4n+13`
is unbounded. (A `Qb` singling one fixed `G_n` is not obstructed;
see the toy barrier below.) -/
theorem no_boundedViolators_of_gapPoint_false {Qb : Cost → Bool}
    (hfalse : ∀ n, Qb (gapPoint n) = false) :
    ¬ ∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → Qb c = true := by
  rintro ⟨N, hN⟩
  have h := hN (gapPoint N) (by simp [gapPoint, bits, actions]; omega)
  rw [hfalse N] at h
  exact Bool.noConfusion h

/-- The attainability-shaped predicate `actions <= bits` at the
consumed clock is false at every gap point, hence admits no
bounded-violators bound. -/
def qAttCons (c : Cost) : Bool := decide (actions c ≤ bits c)

theorem qAttCons_gapPoint_false (n : Nat) : qAttCons (gapPoint n) = false := by
  simp [qAttCons, gapPoint, bits, actions]

theorem qAttCons_not_bounded :
    ¬ ∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → qAttCons c = true :=
  no_boundedViolators_of_gapPoint_false qAttCons_gapPoint_false

/-! ## The consumed-clock slot variant (concrete) and toy barriers

`ConsumedSlot`: algorithms are pairs `OCode × Nat`; the oracle
cost is `costFun` (total, above): bits = empty-oracle consumed
steps of `evalB2`, actions = oracle queries at the same
allotment (equal to the `tmCost` actions at allotted fuel
`fuelOf p` by `TM2SlotShadow` Task A, cited in the header).
This is NOT an instance of the item1_06 `SchemaSlot`: there
`tmU`/`tmB` force the bits coordinate to be the allotted fuel
(`tmCost`), whereas here bits is consumed steps, so the schema
pump does not apply (the class-4 coverage hole, item1_11).
`algCost` in the toy below is the stipulated value-2 override
pattern of item1_07/item1_11, labelled TOY: only the
`costFun`-grounded fields are machine-computed. -/

structure ConsumedSlot where
  oracleCost : (Nat → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : Nat → Bool) (p : OCode × Nat),
    oracleCost O p = costFun O p
  universal : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_subU : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant_subU : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    algCost (fun a => if O a then (1 : Int) else 0) p
      = oracleCost (fun k => O (OCode.query, k)) p

structure ConsumedBarrierSlot extends ConsumedSlot where
  breakRel : ∃ (O : Nat → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

def consQb (n : Nat) : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = gapPoint n then false else true

theorem consQb_true_of_ne {n : Nat} {c : Cost}
    (h1 : c ≠ (0, 1)) (hg : c ≠ gapPoint n) : consQb n c = true := by
  simp [consQb, h1, hg]

/-- TOY algebraic cost: stipulated value-2 override at the
padded-loop pair (item1_07 pattern), bool-embedded `costFun`
elsewhere. Labelled TOY; no existence is claimed from it. -/
def algCostCons (n : Nat) : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At (loopPadPair n) == 2 then gapPoint n
    else costFun (fun k => At (OCode.query, k) = 1) p

theorem clockFun_zero_pair : clockFun (OCode.zero, 0) = 1 := by
  decide

theorem costFun_zero_pair :
    costFun (fun _ => false) (OCode.zero, 0) = (1, 0) := by
  unfold costFun
  rw [clockFun_zero_pair]
  show (1, match evalB2 (fun _ => false) (budgetOf (OCode.zero, 0))
    (fuelOf (OCode.zero, 0)) OCode.zero 0 with
    | some (_, q, _) => q | none => 0) = (1, 0)
  rw [show evalB2 (fun _ => false) (budgetOf (OCode.zero, 0))
      (fuelOf (OCode.zero, 0)) OCode.zero 0 = some (0, 0, 1) from by decide]

/-- TOY consumed-clock base slot singling the fixed gap point
`G_n`: machine-computed `costFun`, stipulated `Qb`/`algCost`. -/
def consToyBase (n : Nat) : ConsumedSlot where
  oracleCost := costFun
  algCost := algCostCons n
  Qb := consQb n
  f := (0, 1)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    show consQb n (costFun (fun _ => false) p) = true
    apply consQb_true_of_ne
    · intro hcon
      have hf : (costFun (fun _ => false) p).1 = 0 := congrArg Prod.fst hcon
      change clockFun p = 0 at hf
      have hpos := clockFun_pos p
      omega
    · exact gapPoint_empty_unattainable n p
  hf_notQ := by simp [consQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨loopPadPair n, (OCode.zero, 0), by
    simp [loopPadPair, loopPadCode]⟩
  cost_nonconstant_subU := by
    refine ⟨loopPadPair n, (OCode.zero, 0), ?_⟩
    show costFun (fun _ => false) (loopPadPair n)
      ≠ costFun (fun _ => false) (OCode.zero, 0)
    rw [costFun_loopPad_empty, costFun_zero_pair]
    intro hcon
    have hf := congrArg Prod.fst hcon
    simp at hf
  costA_bool := by
    intro O p
    show algCostCons n (fun a => if O a then (1 : Int) else 0) p
      = costFun (fun k => O (OCode.query, k)) p
    unfold algCostCons
    have hcond : ((fun a => if O a then (1 : Int) else 0) (loopPadPair n) == 2)
        = false := by
      cases hO : O (loopPadPair n) <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) (loopPadPair n) == 2) = true)]
    congr 1
    funext k
    cases hO : O (OCode.query, k) <;> simp [hO]

/-- TOY consumed-clock barrier at each fixed gap point `G_n`
(machine-computed costs; stipulated Qb singling and value-2
alg override). Bounded violators `N = 4n + 14` works for each
fixed `n`; the uniform predicate rejecting every `G_n` is
obstructed by `qAttCons_not_bounded` above. -/
def consToyBarrier (n : Nat) : ConsumedBarrierSlot where
  toConsumedSlot := consToyBase n
  breakRel := by
    refine ⟨fun k => decide (k < 2 * n + 6), loopPadPair n, ?_⟩
    show consQb n (costFun (fun k => decide (k < 2 * n + 6))
      (loopPadPair n)) = false
    rw [costFun_loopPad_oracle]
    simp [consQb, gapPoint]
  breakAlg := by
    refine ⟨fun _ => 2, loopPadPair n, ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show consQb n (algCostCons n (fun _ => 2) (loopPadPair n)) = false
      simp [algCostCons, consQb, gapPoint]
  boundedViolators := by
    refine ⟨4 * n + 14, ?_⟩
    intro c hc
    apply consQb_true_of_ne
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp [gapPoint, bits, actions] at hc
      omega

#print axioms evalB2_loop_iter
#print axioms evalB2_padTree
#print axioms clockFun_loopPadPair
#print axioms costFun_loopPad_oracle
#print axioms costFun_loop_oracle
#print axioms gapPoint_empty_unattainable
#print axioms qAttCons_not_bounded
#print axioms consToyBarrier

/-! ## Task 2: C3 numerals at the V1 natural clock (clock 5)

C3 (self-reference/diagonal, fuel-5 origin) collapses, for the
slot, to a numeral `q*`: `Qb` sees only the cost pair `(5, q*)`.
Verdicts below are at the V1 natural clock `size + input + 1`
with the point clock fixed at 5, over ALL codes (completeness
via `mem_codesUpTo_of_size_le`, the clock-5 analogue of
`clock3_complete` in CandidateAttainShadow). The V3 subclass
clause (PASS iff `q* <= 2` at size `<= 2`) is item1_05's,
cited not reproved. -/

def clockNat (p : OCode × Nat) : Nat := codeSize p.1 + p.2 + 1

/-- Clock-5 empty spectrum table (generated codes, `costB` =
`tmCost` by `costB_eq_tmCost`). -/
def spectrum5 (O : Nat → Bool) : List Cost :=
  (codesUpTo 4).flatMap fun c =>
    if codeSize c ≤ 4 then [costB O 5 c (4 - codeSize c)] else []

theorem clock5_complete {c : OCode} {x : Nat}
    (h : codeSize c + x + 1 = 5) :
    tmCost (fun _ => false) 5 c x ∈ spectrum5 (fun _ => false) := by
  have hsize : codeSize c ≤ 4 := by omega
  have hx : 4 - codeSize c = x := by omega
  rw [← costB_eq_tmCost]
  unfold spectrum5
  apply List.mem_flatMap.mpr
  refine ⟨c, mem_codesUpTo_of_size_le hsize, ?_⟩
  simp only [hsize, if_true, hx]
  exact List.mem_singleton_self _

/-- Empty-oracle clock-5 spectrum excludes `(5,4)`.
DISCLOSED `native_decide` (compiled evaluation, axiom
`Lean.ofReduceBool`): kernel `decide` over the generated
table fails to reduce (item1_08 PROOF NOTE in
CandidateAttainShadow). -/
theorem clock5_empty_no4 : (5, 4) ∉ spectrum5 (fun _ => false) := by
  native_decide

/-- Empty witnesses at clock 5: `q* = 0, 1` by leaves,
`q* = 2` by `prec(query,zero)`, `q* = 3` by the prec pump
`prec(query,query)` (item1_03 `spec_clock5_prec_pump`). All
four numerals are empty-attainable, hence KILL at V1 for any
`Qb` false at `(5, q*)`. Kernel `decide` via `costB`. -/
theorem clock5_empty_q0 : tmCost (fun _ => false) 5 .zero 3 = (5, 0) := by
  rw [← costB_eq_tmCost]; decide

theorem clock5_empty_q1 : tmCost (fun _ => false) 5 .query 3 = (5, 1) := by
  rw [← costB_eq_tmCost]; decide

theorem clock5_empty_q2 :
    tmCost (fun _ => false) 5 (.prec .query .zero) 1 = (5, 2) := by
  rw [← costB_eq_tmCost]; decide

theorem clock5_empty_q3 :
    tmCost (fun _ => false) 5 (.prec .query .query) 1 = (5, 3) := by
  rw [← costB_eq_tmCost]; decide

/-- Oracle witness for `q* = 4`: `rfind'(pair(query,query))`
at input 0 under `testBit 1` (true exactly at 0): two
iterations, two queries each. Kernel `decide` via `costB`. -/
theorem clock5_oracle_q4 :
    tmCost (fun n => Nat.testBit 1 n) 5
      (.rfind' (.pair .query .query)) 0 = (5, 4) := by
  rw [← costB_eq_tmCost]; decide

/-- `q* = 4` is empty-unattainable over ALL codes at clock 5
(completeness + table exclusion). -/
theorem c3_q4_empty_unattainable {c : OCode} {x : Nat}
    (h : codeSize c + x + 1 = 5) :
    tmCost (fun _ => false) 5 c x ≠ (5, 4) := by
  intro hh
  have hmem := clock5_complete h
  rw [hh] at hmem
  exact clock5_empty_no4 hmem

/-! ### Oracle invariance on bounded query inputs, and the
finite-mask exclusion of `q* = 5`

Along any `evalB` path the invariant `F + codeSize c` does not
increase (subcalls at `F + 1` have strictly smaller codes;
prec/rfind recursion keeps the code and drops `F`). A
successful query leaf therefore has input `< F + codeSize c`
at its node, bounded by the top-level `5 + size - 1 <= 7` for
clock-5 codes. Hence `evalB` at clock 5 depends only on oracle
values at inputs `< 8`, and the `2^8` masks over those inputs
decide oracle attainability of `(5,5)`. -/

theorem evalB_congr {O O' : Nat → Bool} :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      (∀ n, n < F + codeSize c - 1 → O n = O' n) →
      evalB O B F c x = evalB O' B F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x _
    simp [evalB]
  | succ B ih =>
    intro F c x h
    cases F with
    | zero => simp [evalB]
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB, hx]
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB, hx]
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB, hx]
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB, hx]
      | query =>
        by_cases hx : x ≤ F
        · have hOx : O x = O' x := h x (by simp only [codeSize]; omega)
          simp [evalB, hx, hOx]
        · simp [evalB, hx]
      | pair cf cg =>
        have h1 := ih (F + 1) cf x (fun n hn => h n (by
          simp only [codeSize] at hn ⊢; omega))
        have h2 := ih (F + 1) cg x (fun n hn => h n (by
          simp only [codeSize] at hn ⊢; omega))
        simp [evalB, h1, h2]
      | comp cf cg =>
        have h1 : ∀ y, evalB O B (F + 1) cg y = evalB O' B (F + 1) cg y :=
          fun y => ih (F + 1) cg y (fun n hn => h n (by
            simp only [codeSize] at hn ⊢; omega))
        have h2 : ∀ y, evalB O B (F + 1) cf y = evalB O' B (F + 1) cf y :=
          fun y => ih (F + 1) cf y (fun n hn => h n (by
            simp only [codeSize] at hn ⊢; omega))
        simp [evalB, h1, h2]
      | prec cf cg =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = evalB O' B (F + 1) cf y :=
          fun y => ih (F + 1) cf y (fun n hn => h n (by
            simp only [codeSize] at hn ⊢; omega))
        have hcg : ∀ y, evalB O B (F + 1) cg y = evalB O' B (F + 1) cg y :=
          fun y => ih (F + 1) cg y (fun n hn => h n (by
            simp only [codeSize] at hn ⊢; omega))
        have hrec : ∀ y, evalB O B F (.prec cf cg) y
            = evalB O' B F (.prec cf cg) y :=
          fun y => ih F (.prec cf cg) y (fun n hn => h n (by omega))
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases m with
        | zero => simp [evalB, hcf]
        | succ m => simp [evalB, hcf, hcg, hrec]
      | rfind' cf =>
        have hcf : ∀ y, evalB O B (F + 1) cf y = evalB O' B (F + 1) cf y :=
          fun y => ih (F + 1) cf y (fun n hn => h n (by
            simp only [codeSize] at hn ⊢; omega))
        have hrec : ∀ y, evalB O B F (.rfind' cf) y
            = evalB O' B F (.rfind' cf) y :=
          fun y => ih F (.rfind' cf) y (fun n hn => h n (by omega))
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases hcfv : evalB O B (F + 1) cf (Nat.pair a m) with
        | none =>
          have e1 : evalB O' B (F + 1) cf (Nat.pair a m) = none := by
            rw [← hcf (Nat.pair a m)]; exact hcfv
          simp [evalB, hcfv, e1]
        | some p =>
          obtain ⟨y0, qx⟩ := p
          have e1 : evalB O' B (F + 1) cf (Nat.pair a m) = some (y0, qx) := by
            rw [← hcf (Nat.pair a m)]; exact hcfv
          by_cases hy : y0 = 0
          · simp [evalB, hcfv, e1, hy]
          · simp [evalB, hcfv, e1, hrec, hy]

/-- All Boolean lists of length `n` (the `2^8` masks). -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

theorem mem_boolLists {n : Nat} {l : List Bool} (h : l.length = n) :
    l ∈ boolLists n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [boolLists]
    | cons b l => simp at h
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons b l =>
      have hl : l.length = n := by simpa using h
      simp only [boolLists]
      apply List.mem_flatMap.mpr
      refine ⟨l, ih hl, ?_⟩
      cases b <;> simp

theorem exists_boolList_agree (O : Nat → Bool) :
    ∃ l ∈ boolLists 8, ∀ n, n < 8 → l.getD n false = O n := by
  refine ⟨[O 0, O 1, O 2, O 3, O 4, O 5, O 6, O 7],
    mem_boolLists (by rfl), ?_⟩
  intro n hn
  interval_cases n <;> rfl

/-- Finite-mask exclusion of `(5,5)`: no mask on inputs
`< 8`, no generated clock-5 code attains `(5,5)`.
DISCLOSED `native_decide` (compiled evaluation, axiom
`Lean.ofReduceBool`); 256 masks × table. -/
theorem clock5_mask_no5 :
    ((boolLists 8).all fun l => (codesUpTo 4).all fun c =>
      !(costB (fun n => l.getD n false) 5 c (4 - codeSize c) == (5, 5)))
      = true := by
  native_decide

/-- `q* = 5` is oracle-unattainable at clock 5 over ALL codes
and ALL oracles: invariance (`evalB_congr`, bound
`5 + size - 1 <= 7 < 8`) reduces any oracle to its mask on
inputs `< 8`, and the mask table excludes `(5,5)`. Hence no
`breakRel` exists for the `q* = 5` numeral at V1: KILL. -/
theorem c3_q5_oracle_unattainable {c : OCode} {x : Nat} {O : Nat → Bool}
    (h : codeSize c + x + 1 = 5) :
    tmCost O 5 c x ≠ (5, 5) := by
  obtain ⟨l, hlmem, hagree⟩ := exists_boolList_agree O
  have hsize : codeSize c ≤ 4 := by omega
  have hx : 4 - codeSize c = x := by omega
  have hmem : c ∈ codesUpTo 4 := mem_codesUpTo_of_size_le hsize
  have htab := List.all_eq_true.mp clock5_mask_no5 l hlmem
  have htab' := List.all_eq_true.mp htab c hmem
  have hne : costB (fun n => l.getD n false) 5 c (4 - codeSize c) ≠ (5, 5) := by
    simp at htab'
    exact htab'
  rw [hx] at hne
  intro hh
  have hcostB : costB O 5 c x = (5, 5) := by
    rw [costB_eq_tmCost]
    exact hh
  have hcong : costB O 5 c x
      = costB (fun n => l.getD n false) 5 c x := by
    unfold costB
    congr 1
    exact evalB_congr (5 + codeSize c + 1) 5 c x (fun n hn => by
      have hn8 : n < 8 := by omega
      exact (hagree n hn8).symm)
  exact hne (hcong.symm.trans hcostB)

/-! ### V1 slot replay (CandidatePhaseShadow, attribution) and
the `q* = 4` toy barrier -/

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

def c3Qb (q : Nat) : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (5, q) then false else true

theorem c3Qb_true_of_ne {q : Nat} {c : Cost}
    (h1 : c ≠ (1, 0)) (h5 : c ≠ (5, q)) : c3Qb q c = true := by
  simp [c3Qb, h1, h5]

def c3WitnessPair : OCode × Nat := (.rfind' (.pair .query .query), 0)

def algCostC3 : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At c3WitnessPair == 2 then (5, 4)
    else tmCost (fun n => At (OCode.query, n) = 1) (clockNat p) p.1 p.2

/-- TOY V1 barrier at the natural clock, numeral `q* = 4`:
machine-computed costs, stipulated Qb singling the numeral
and stipulated value-2 alg override (item1_07 pattern).
This is a PASS-TOY, not a filler: the diagonal content of C3
contributes nothing beyond the numeral `4`. -/
def c3ToyBase : ClockSlotV1 where
  clock := clockNat
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockNat p) p.1 p.2
  algCost := algCostC3
  Qb := c3Qb 4
  f := (1, 0)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockNat p) p.1 p.2
    show c3Qb 4 (tmCost (fun _ => false) (clockNat p) p.1 p.2) = true
    rw [hq]
    apply c3Qb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [clockNat] at h1
      have hpos := codeSize_pos p.1
      omega
    · intro hcon
      have hclock : clockNat p = 5 := congrArg Prod.fst hcon
      have hq4 : q = 4 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 5 p.1 p.2 = (5, 4) := by
        have htmp := hq
        rw [hclock, hq4] at htmp
        exact htmp
      exact c3_q4_empty_unattainable hclock hcost
  hf_notQ := by simp [c3Qb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨c3WitnessPair, (OCode.zero, 1), by simp [c3WitnessPair]⟩
  cost_nonconstant := by
    refine ⟨(OCode.zero, 1), (OCode.query, 1), ?_⟩
    show tmCost (fun _ => false) (clockNat (OCode.zero, 1)) OCode.zero 1
      ≠ tmCost (fun _ => false) (clockNat (OCode.query, 1)) OCode.query 1
    have h1 : clockNat (OCode.zero, 1) = 3 := rfl
    have h2 : clockNat (OCode.query, 1) = 3 := rfl
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostC3 (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostC3
    have hcond : ((fun a => if O a then (1 : Int) else 0) c3WitnessPair == 2)
        = false := by
      cases hO : O c3WitnessPair <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) c3WitnessPair == 2) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]

def c3ToyBarrier : ClockBarrierV1 where
  toClockSlotV1 := c3ToyBase
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, c3WitnessPair, ?_⟩
    show c3Qb 4 (tmCost (fun n => Nat.testBit 1 n) (clockNat c3WitnessPair)
      (.rfind' (.pair .query .query)) 0) = false
    have h1 : clockNat c3WitnessPair = 5 := rfl
    rw [h1, clock5_oracle_q4]
    simp [c3Qb]
  breakAlg := by
    refine ⟨fun _ => 2, c3WitnessPair, ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show c3Qb 4 (algCostC3 (fun _ => 2) c3WitnessPair) = false
      simp [algCostC3, c3Qb]
  boundedViolators := by
    refine ⟨11, ?_⟩
    intro c hc
    apply c3Qb_true_of_ne
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega

#print axioms clock5_empty_q3
#print axioms clock5_oracle_q4
#print axioms c3_q4_empty_unattainable
#print axioms c3_q5_oracle_unattainable
#print axioms c3ToyBarrier

/-! ## Task 2 (loop consumedcand_02): per-point consumed cells

Strict bound: at any oracle, `queries <= consumed`, and
equality forces `consumed = 1` (every executed internal node
charges one consumed step with no query of its own; prec
double-counting still pays the root charge). Hence diagonal
points `(C, C)` with `C >= 2` are empty-unattainable. -/

theorem evalB2_queries_strict :
    ∀ (B F : Nat) (c : OCode) (x : Nat) (O : Nat → Bool)
      (y q cons : Nat),
      evalB2 O B F c x = some (y, q, cons) →
        q ≤ cons ∧ (q = cons → cons = 1) := by
  intro B
  induction B with
  | zero =>
    intro F c x O y q cons h
    simp [evalB2] at h
  | succ B ih =>
    intro F c x O y q cons h
    cases F with
    | zero => simp [evalB2] at h
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | query =>
        by_cases hx : x ≤ F <;> simp [evalB2, hx] at h <;> omega
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cf x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cg x with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              have i1 := (ih (F + 1) cf x O y1 q1 c1 h1).1
              have i2 := (ih (F + 1) cg x O y2 q2 c2 h2).1
              refine ⟨by omega, fun hh => by omega⟩
        · simp [evalB2, hx] at h
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2 O B (F + 1) cg x with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            cases h2 : evalB2 O B (F + 1) cf y1 with
            | none => simp [evalB2, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              simp [evalB2, hx, h1, h2] at h
              have i1 := (ih (F + 1) cf y1 O y2 q2 c2 h2).1
              have i2 := (ih (F + 1) cg x O y1 q1 c1 h1).1
              refine ⟨by omega, fun hh => by omega⟩
        · simp [evalB2, hx] at h
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2, hx, guard_true, Nat.unpaired, Nat.unpair_pair] at h
            exact ih (F + 1) cf a O y q cons h
          | succ n =>
            cases h1 : evalB2 O B (F + 1) cf a with
            | none => simp [evalB2, hx, h1] at h
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              cases h2 : evalB2 O B F (.prec cf cg) (Nat.pair a n) with
              | none => simp [evalB2, hx, h1, h2] at h
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                cases h3 : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none => simp [evalB2, hx, h1, h2, h3] at h
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  simp [evalB2, hx, h1, h2, h3] at h
                  have i1 := (ih (F + 1) cf a O _ qb cb h1).1
                  have i2 := (ih F (.prec cf cg) (Nat.pair a n) O i qi ci h2).1
                  have i3 := (ih (F + 1) cg (Nat.pair a (Nat.pair n i)) O z qz cz h3).1
                  refine ⟨by omega, fun hh => by omega⟩
        · simp [evalB2, hx] at h
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2 O B (F + 1) cf (Nat.pair a m) with
          | none => simp [evalB2, hx, h1] at h
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            have icf := (ih (F + 1) cf (Nat.pair a m) O y0 qx cx h1).1
            by_cases hy : y0 = 0
            · simp [evalB2, hx, h1, hy] at h
              refine ⟨by omega, fun hh => by omega⟩
            · cases h2 : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalB2, hx, h1, h2, hy] at h
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                simp [evalB2, hx, h1, h2, hy] at h
                have irec := (ih F (.rfind' cf) (Nat.pair a (m + 1)) O res qr cr h2).1
                refine ⟨by omega, fun hh => by omega⟩
        · simp [evalB2, hx] at h

/-- Diagonal points `(C, C)`, `C >= 2`, are empty-unattainable
at the consumed clock (strict bound; the `none` case has
actions 0). -/
theorem costFun_empty_ne_diag {C : Nat} (hC : 2 ≤ C) (p : OCode × Nat) :
    costFun (fun _ => false) p ≠ (C, C) := by
  intro hh
  unfold costFun clockFun at hh
  cases hev : evalB2 (fun _ => false) (budgetOf p) (fuelOf p) p.1 p.2 with
  | none =>
    rw [hev] at hh
    have hs := congrArg Prod.snd hh
    dsimp only at hs
    omega
  | some r =>
    obtain ⟨y, q, cons⟩ := r
    have hb := evalB2_queries_strict (budgetOf p) (fuelOf p) p.1 p.2
      (fun _ => false) y q cons hev
    rw [hev] at hh
    have h1 : cons = C := congrArg Prod.fst hh
    have h2 : q = C := congrArg Prod.snd hh
    have h3 := hb.2 (by omega)
    omega

/-- General pair step for `evalB2`. -/
theorem evalB2_pair_step {O : Nat → Bool} {B F x : Nat} {cf cg : OCode}
    {y1 y2 q1 q2 c1 c2 : Nat} (hx : x ≤ F)
    (h1 : evalB2 O B (F + 1) cf x = some (y1, q1, c1))
    (h2 : evalB2 O B (F + 1) cg x = some (y2, q2, c2)) :
    evalB2 O (B + 1) (F + 1) (.pair cf cg) x
      = some (Nat.pair y1 y2, q1 + q2, 1 + c1 + c2) := by
  simp [evalB2, hx, h1, h2]

/-- Prec at second component 0 evaluates the base code only;
the step code is dead (its size still inflates `fuelOf`). -/
theorem evalB2_prec_zero_step {O : Nat → Bool} {B F a : Nat} {cf cg : OCode}
    (hx : Nat.pair a 0 ≤ F) :
    evalB2 O (B + 1) (F + 1) (.prec cf cg) (Nat.pair a 0)
      = evalB2 O B (F + 1) cf a := by
  simp only [evalB2, hx, guard_true, Nat.unpaired, Nat.unpair_pair]
  rfl

/-- Iteration formula for `rfind'(query)` at input `pair 0 m`:
the guard queries the oracle at `m^2`, so a threshold oracle
on values below `(m+d)^2` iterates `d + 1` times. -/
theorem evalB2_rfind'_query_iter :
    ∀ (d m B F : Nat),
      d + 2 ≤ B → (m + d) * (m + d) + d + 1 ≤ F →
      evalB2 (fun v => decide (v < (m + d) * (m + d))) B F
          (.rfind' .query) (Nat.pair 0 m)
        = some (m + d, d + 1, 2 * (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro m B F hB hF
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 2 := ⟨B - 2, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [Nat.add_zero] at hF
    have hpair := pair_zero_eq m
    have hguard : Nat.pair 0 m ≤ F := by
      rw [hpair]; omega
    have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
    have hmle : m * m ≤ F := by rw [← hpair]; exact hguard
    have hcf : evalB2 (fun v => decide (v < m * m)) (B + 1) (F + 1)
        .query (Nat.pair 0 m) = some (0, 1, 1) := by
      simp [evalB2, hpair, hmle]
    simp only [Nat.add_zero] at hcf ⊢
    have hnot : ¬ Nat.pair 0 m < m * m := by
      rw [hpair]; exact lt_irrefl _
    simp [evalB2, hguard, hcf, hmle, hnot, Nat.unpair_pair]
  | succ d ih =>
    intro m B F hB hF
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 3 := ⟨B - 3, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hpair := pair_zero_eq m
    have hguard : Nat.pair 0 m ≤ F := by
      rw [hpair]
      have hle : m * m ≤ (m + (d + 1)) * (m + (d + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
    have hlt : m * m < (m + (d + 1)) * (m + (d + 1)) := by
      nlinarith [Nat.zero_le m, Nat.zero_le d]
    have hmle : m * m ≤ F := by rw [← hpair]; exact hguard
    have hOdec : decide (m * m < (m + (d + 1)) * (m + (d + 1))) = true := by
      rw [decide_eq_true_eq]; exact hlt
    have hcf : evalB2 (fun v => decide (v < (m + (d + 1)) * (m + (d + 1))))
        (B + 2) (F + 1) .query (Nat.pair 0 m) = some (1, 1, 1) := by
      simp [evalB2, hpair, hmle, hOdec]
    have hrec := ih (m + 1) (B + 2) F (by omega) (by
      have e : (m + 1) + d = m + (d + 1) := by omega
      rw [e]
      omega)
    have hthr : (m + 1) + d = m + (d + 1) := by omega
    rw [hthr] at hrec
    rw [show (d + 1) + 1 = 1 + (d + 1) from by omega,
      show 2 * (1 + (d + 1)) = 1 + 1 + 2 * (d + 1) from by ring]
    have hlt' : Nat.pair 0 m < (m + (d + 1)) * (m + (d + 1)) := by
      rw [hpair]; exact hlt
    simp [evalB2, hguard, hg1, hcf, hrec, hlt', Nat.unpair_pair]

/-- Exponential bound for the prec-wrapped `rfind'(query)`
allotment `2^(2t+8)`. -/
theorem pow8_bound : ∀ t, t * t + t + 1 ≤ 2 ^ (2 * t + 8) := by
  intro t
  induction t with
  | zero => norm_num
  | succ t ih =>
    have hpow : (2 : Nat) ^ (2 * (t + 1) + 8) = 4 * 2 ^ (2 * t + 8) := by
      rw [show 2 * (t + 1) + 8 = (2 * t + 8) + 2 by omega, pow_add]
      ring
    nlinarith [ih, Nat.zero_le (t * t), Nat.zero_le t]

/-- Dead-branch padding at bits 2: `prec(rfind'(query), padTree s)`
at input 0. Empty consumed is 2 for every `s` (the step code
is dead at second component 0); oracle actions `t + 1` are
attained for every `t` (allotment grows with `s`). -/
def precWrapCode (s : Nat) : OCode := .prec (.rfind' .query) (padTree s)

theorem codeSize_precWrapCode (s : Nat) :
    codeSize (precWrapCode s) = 2 * s + 4 := by
  simp [precWrapCode, codeSize, codeSize_padTree]
  omega

theorem fuelOf_precWrapCode (s : Nat) :
    fuelOf (precWrapCode s, 0) = 2 ^ (2 * s + 8) := by
  have h : fuelOf (precWrapCode s, 0)
      = 2 ^ (codeSize (precWrapCode s) + 0 + 4) := rfl
  rw [h, codeSize_precWrapCode]

theorem evalB2_precWrap_at {O : Nat → Bool} {s v q c : Nat}
    (hcf : evalB2 O (fuelOf (precWrapCode s, 0) + codeSize (precWrapCode s))
        (fuelOf (precWrapCode s, 0)) (.rfind' .query) 0 = some (v, q, c)) :
    evalB2 O (budgetOf (precWrapCode s, 0)) (fuelOf (precWrapCode s, 0))
        (precWrapCode s) 0 = some (v, q, c) := by
  obtain ⟨F, hF⟩ : ∃ F', fuelOf (precWrapCode s, 0) = F' + 1 :=
    ⟨fuelOf (precWrapCode s, 0) - 1, by
      rw [fuelOf_precWrapCode]
      have hpos : 0 < 2 ^ (2 * s + 8) := Nat.pow_pos (by norm_num)
      omega⟩
  have hbud : budgetOf (precWrapCode s, 0)
      = (fuelOf (precWrapCode s, 0) + codeSize (precWrapCode s)) + 1 := rfl
  rw [hF] at hcf
  rw [hbud, hF]
  show evalB2 O ((F + 1 + codeSize (precWrapCode s)) + 1) (F + 1)
      (.prec (.rfind' .query) (padTree s)) (Nat.pair 0 0) = _
  rw [evalB2_prec_zero_step (show Nat.pair 0 0 ≤ F by
    rw [pair_zero_eq]; simp)]
  exact hcf

theorem clockFun_precWrapCode (s : Nat) :
    clockFun (precWrapCode s, 0) = 2 := by
  have h := evalB2_rfind'_query_iter 0 0
    (fuelOf (precWrapCode s, 0) + codeSize (precWrapCode s))
    (fuelOf (precWrapCode s, 0)) (by
      rw [fuelOf_precWrapCode, codeSize_precWrapCode]
      have hpos : 0 < 2 ^ (2 * s + 8) := Nat.pow_pos (by norm_num)
      omega) (by
      rw [fuelOf_precWrapCode]
      have hpos : 0 < 2 ^ (2 * s + 8) := Nat.pow_pos (by norm_num)
      omega)
  have hcf : evalB2 (fun _ => false)
      (fuelOf (precWrapCode s, 0) + codeSize (precWrapCode s))
      (fuelOf (precWrapCode s, 0)) (.rfind' .query) 0 = some (0, 1, 2) := by
    simpa [pair_zero_eq] using h
  unfold clockFun
  show (match evalB2 (fun _ => false) (budgetOf (precWrapCode s, 0))
    (fuelOf (precWrapCode s, 0)) (precWrapCode s) 0 with
    | some (_, _, c) => c | none => budgetOf (precWrapCode s, 0)) = 2
  rw [evalB2_precWrap_at hcf]

/-- Oracle actions at bits 2 are unbounded: `(2, t+1)` is
oracle-attained for every `t` (take `s = t`). -/
theorem costFun_precWrap_oracle (t : Nat) :
    costFun (fun v => decide (v < t * t)) (precWrapCode t, 0)
      = (2, t + 1) := by
  have h := evalB2_rfind'_query_iter t 0
    (fuelOf (precWrapCode t, 0) + codeSize (precWrapCode t))
    (fuelOf (precWrapCode t, 0)) (by
      rw [fuelOf_precWrapCode, codeSize_precWrapCode]
      have hb := pow8_bound t
      omega) (by
      rw [fuelOf_precWrapCode]
      have hb := pow8_bound t
      simp only [zero_add]
      exact hb)
  have hcf : evalB2 (fun v => decide (v < t * t))
      (fuelOf (precWrapCode t, 0) + codeSize (precWrapCode t))
      (fuelOf (precWrapCode t, 0)) (.rfind' .query) 0
      = some (t, t + 1, 2 * (t + 1)) := by
    simpa [pair_zero_eq] using h
  unfold costFun
  rw [clockFun_precWrapCode]
  show (2, match evalB2 (fun v => decide (v < t * t))
    (budgetOf (precWrapCode t, 0)) (fuelOf (precWrapCode t, 0))
    (precWrapCode t) 0 with
    | some (_, q, _) => q | none => 0) = (2, t + 1)
  rw [evalB2_precWrap_at hcf]

/-- Dead-branch padding at bits 4: `prec(loopCode, padTree s)`
at input 0. Empty consumed is 4 for every `s`; oracle actions
`t + 1` attained for every `t`. -/
def precWrapLoopCode (s : Nat) : OCode := .prec loopCode (padTree s)

theorem codeSize_precWrapLoopCode (s : Nat) :
    codeSize (precWrapLoopCode s) = 2 * s + 6 := by
  simp [precWrapLoopCode, codeSize, codeSize_loopCode, codeSize_padTree]
  omega

theorem fuelOf_precWrapLoopCode (s : Nat) :
    fuelOf (precWrapLoopCode s, 0) = 2 ^ (2 * s + 10) := by
  have h : fuelOf (precWrapLoopCode s, 0)
      = 2 ^ (codeSize (precWrapLoopCode s) + 0 + 4) := rfl
  rw [h, codeSize_precWrapLoopCode]

theorem evalB2_precWrapLoop_at {O : Nat → Bool} {s v q c : Nat}
    (hcf : evalB2 O
        (fuelOf (precWrapLoopCode s, 0) + codeSize (precWrapLoopCode s))
        (fuelOf (precWrapLoopCode s, 0)) loopCode 0 = some (v, q, c)) :
    evalB2 O (budgetOf (precWrapLoopCode s, 0))
        (fuelOf (precWrapLoopCode s, 0)) (precWrapLoopCode s) 0
      = some (v, q, c) := by
  obtain ⟨F, hF⟩ : ∃ F', fuelOf (precWrapLoopCode s, 0) = F' + 1 :=
    ⟨fuelOf (precWrapLoopCode s, 0) - 1, by
      rw [fuelOf_precWrapLoopCode]
      have hpos : 0 < 2 ^ (2 * s + 10) := Nat.pow_pos (by norm_num)
      omega⟩
  have hbud : budgetOf (precWrapLoopCode s, 0)
      = (fuelOf (precWrapLoopCode s, 0) + codeSize (precWrapLoopCode s)) + 1 := rfl
  rw [hF] at hcf
  rw [hbud, hF]
  show evalB2 O ((F + 1 + codeSize (precWrapLoopCode s)) + 1) (F + 1)
      (.prec loopCode (padTree s)) (Nat.pair 0 0) = _
  rw [evalB2_prec_zero_step (show Nat.pair 0 0 ≤ F by
    rw [pair_zero_eq]; simp)]
  exact hcf

theorem clockFun_precWrapLoopCode (s : Nat) :
    clockFun (precWrapLoopCode s, 0) = 4 := by
  have hcf : evalB2 (fun _ => false)
      (fuelOf (precWrapLoopCode s, 0) + codeSize (precWrapLoopCode s))
      (fuelOf (precWrapLoopCode s, 0)) loopCode 0 = some (0, 1, 4) := by
    have h := evalB2_loop_iter 0 0
      (fuelOf (precWrapLoopCode s, 0) + codeSize (precWrapLoopCode s))
      (fuelOf (precWrapLoopCode s, 0)) (by
      rw [fuelOf_precWrapLoopCode, codeSize_precWrapLoopCode]
      have hpos : 0 < 2 ^ (2 * s + 10) := Nat.pow_pos (by norm_num)
      omega) (by
      rw [fuelOf_precWrapLoopCode]
      have hpos : 0 < 2 ^ (2 * s + 10) := Nat.pow_pos (by norm_num)
      omega)
    simpa [pair_zero_eq] using h
  unfold clockFun
  show (match evalB2 (fun _ => false) (budgetOf (precWrapLoopCode s, 0))
    (fuelOf (precWrapLoopCode s, 0)) (precWrapLoopCode s) 0 with
    | some (_, _, c) => c | none => budgetOf (precWrapLoopCode s, 0)) = 4
  rw [evalB2_precWrapLoop_at hcf]

theorem costFun_precWrapLoop_oracle (t : Nat) :
    costFun (fun k => decide (k < t)) (precWrapLoopCode t, 0)
      = (4, t + 1) := by
  have hcf : evalB2 (fun k => decide (k < t))
      (fuelOf (precWrapLoopCode t, 0) + codeSize (precWrapLoopCode t))
      (fuelOf (precWrapLoopCode t, 0)) loopCode 0
      = some (t, t + 1, 4 * (t + 1)) := by
    have h := evalB2_loop_iter t 0
      (fuelOf (precWrapLoopCode t, 0) + codeSize (precWrapLoopCode t))
      (fuelOf (precWrapLoopCode t, 0)) (by
      rw [fuelOf_precWrapLoopCode, codeSize_precWrapLoopCode]
      have hb := pow_bound t
      have hle : t * t ≤ (2 * t + 6) * (2 * t + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega) (by
      rw [fuelOf_precWrapLoopCode]
      have hb := pow_bound t
      have hle : t * t ≤ (2 * t + 6) * (2 * t + 6) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [zero_add]
      omega)
    simpa [pair_zero_eq] using h
  unfold costFun
  rw [clockFun_precWrapLoopCode]
  show (4, match evalB2 (fun k => decide (k < t))
    (budgetOf (precWrapLoopCode t, 0)) (fuelOf (precWrapLoopCode t, 0))
    (precWrapLoopCode t) 0 with
    | some (_, q, _) => q | none => 0) = (4, t + 1)
  rw [evalB2_precWrapLoop_at hcf]

/-! ## Per-point empty witnesses at small consumed clocks
(kernel `decide` on the closed `costFun` terms). -/

theorem consumed_empty_3_2 :
    costFun (fun _ => false) (.pair .query .query, 0) = (3, 2) := by
  decide

theorem consumed_empty_4_2 :
    costFun (fun _ => false) (.pair .query (.rfind' .query), 0) = (4, 2) := by
  decide

theorem consumed_empty_4_3 :
    costFun (fun _ => false) (.prec .query .query, 1) = (4, 3) := by
  decide

theorem consumed_empty_5_3 :
    costFun (fun _ => false) (.prec .query (.rfind' .query), 1) = (5, 3) := by
  decide

theorem consumed_empty_2_0 :
    costFun (fun _ => false) (.rfind' .zero, 0) = (2, 0) := by
  decide

theorem consumed_empty_2_1 :
    costFun (fun _ => false) (.rfind' .query, 0) = (2, 1) := by
  decide

/-- Exhaustion points: for every `C >= 1` some code has empty
consumed cost `(C, 0)`. Strong induction stepping by 2 via
`pair c .zero`; the invariant is stated at arbitrary
budget/fuel so the pair step reuses it. -/
theorem exists_code_cons_zero :
    ∀ C, 1 ≤ C → ∃ c, codeSize c = C ∧
      ∀ (B F : Nat), C + 1 ≤ B → 1 ≤ F →
        ∃ v, evalB2 (fun _ => false) B F c 0 = some (v, 0, C) := by
  intro C
  induction C using Nat.strong_induction_on with
  | _ C ih =>
    intro hC
    rcases (show C = 1 ∨ C = 2 ∨ 3 ≤ C by omega) with rfl | rfl | hC3
    · refine ⟨.zero, rfl, ?_⟩
      intro B F hB hF
      obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
      obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      exact ⟨0, by simp [evalB2]⟩
    · refine ⟨.rfind' .zero, rfl, ?_⟩
      intro B F hB hF
      obtain ⟨B, rfl⟩ : ∃ B', B = B' + 3 := ⟨B - 3, by omega⟩
      obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      refine ⟨0, ?_⟩
      simp [evalB2, pair_zero_eq, Nat.unpair_pair]
    · obtain ⟨c, hsize, ihc⟩ := ih (C - 2) (by omega) (by omega)
      refine ⟨.pair c .zero, by simp [codeSize, hsize]; omega, ?_⟩
      intro B F hB hF
      obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
      obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
      obtain ⟨v, hv⟩ := ihc B (F + 1) (by omega) (by omega)
      have hz : evalB2 (fun _ => false) B (F + 1) .zero 0
          = some (0, 0, 1) := by
        obtain ⟨B1, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
        simp [evalB2]
      refine ⟨Nat.pair v 0, ?_⟩
      rw [show C = 1 + (C - 2) + 1 from by omega]
      exact evalB2_pair_step (Nat.zero_le F) hv hz

theorem exists_costFun_empty_zero (C : Nat) (hC : 1 ≤ C) :
    ∃ c, costFun (fun _ => false) (c, 0) = (C, 0) := by
  obtain ⟨c, hsize, hc⟩ := exists_code_cons_zero C hC
  refine ⟨c, ?_⟩
  have hpos : 1 ≤ fuelOf (c, 0) := by
    show 1 ≤ 2 ^ (codeSize c + 0 + 4)
    exact Nat.pow_pos (by norm_num)
  have hB : C + 1 ≤ budgetOf (c, 0) := by
    show C + 1 ≤ fuelOf (c, 0) + codeSize c + 1
    rw [hsize]
    omega
  obtain ⟨v, hv⟩ := hc (budgetOf (c, 0)) (fuelOf (c, 0)) hB hpos
  unfold costFun clockFun
  show (match evalB2 (fun _ => false) (budgetOf (c, 0)) (fuelOf (c, 0)) c 0 with
      | some (_, _, cc) => cc | none => budgetOf (c, 0),
    match evalB2 (fun _ => false) (budgetOf (c, 0)) (fuelOf (c, 0)) c 0 with
      | some (_, q, _) => q | none => 0) = (C, 0)
  rw [hv]

/-! ## Per-point verdict theorems -/

/-- C2 point `(4,4)`: GAP. Empty-unattainable by the strict
bound; oracle-attained by the loop at threshold 4. -/
theorem consumed_4_4_gap :
    (∀ p, costFun (fun _ => false) p ≠ (4, 4))
      ∧ costFun (fun k => decide (k < 3)) loopPair = (4, 4) :=
  ⟨fun p => costFun_empty_ne_diag (by norm_num) p,
   costFun_loop_oracle (by norm_num)⟩

/-- C5 point `(2,9)`: GAP. Empty-unattainable by the bound
`q > bits`; oracle-attained by the prec-wrapped loop search
at bits 2 with threshold `8^2`. -/
theorem consumed_2_9_gap :
    (∀ p, costFun (fun _ => false) p ≠ (2, 9))
      ∧ costFun (fun v => decide (v < 8 * 8)) (precWrapCode 8, 0)
        = (2, 9) :=
  ⟨fun p => costFun_empty_ne_of_gt (by norm_num),
   costFun_precWrap_oracle 8⟩

/-- T3 form: at bits 4, actions `t + 1` are oracle-attained
for every `t` while empty actions are `< 4` or `= 1` at
consumed 1; in particular `(4, 100)` is a GAP point. -/
theorem consumed_T3_gap :
    costFun (fun k => decide (k < 99)) (precWrapLoopCode 99, 0)
      = (4, 100)
  ∧ (∀ p, costFun (fun _ => false) p ≠ (4, 100)) :=
  ⟨costFun_precWrapLoop_oracle 99,
   fun p => costFun_empty_ne_of_gt (by norm_num)⟩

/-! ## Finite assembly: a complete toy candidate at the
consumed clock singling several surviving gap points.
`Qb` is false exactly at `(0,1)`, `(2,9)`, `(4,4)`, `(4,16)`.
This assembles at TOY grade only: `algCost` is the stipulated
value-2 override (no consumed-grade algebraic evaluator is
built here; `evalB2`'s Bool oracle cannot see value-2 answers,
so `breakAlg` is not machine-grounded at this grade). The
infinite/uniform version is obstructed by
`qAttCons_not_bounded` above. -/

def consQbMulti : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (2, 9) ∨ c = (4, 4) ∨ c = (4, 16)
    then false else true

theorem consQbMulti_true_of_ne {c : Cost}
    (h1 : c ≠ (0, 1)) (h2 : c ≠ (2, 9)) (h3 : c ≠ (4, 4))
    (h4 : c ≠ (4, 16)) : consQbMulti c = true := by
  simp [consQbMulti, h1, h2, h3, h4]

/-- TOY algebraic cost for the multi-point assembly:
stipulated value-2 override at the loop pair. -/
def algCostConsMulti : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At loopPair == 2 then (4, 16)
    else costFun (fun k => At (OCode.query, k) = 1) p

def consToyBaseMulti : ConsumedSlot where
  oracleCost := costFun
  algCost := algCostConsMulti
  Qb := consQbMulti
  f := (0, 1)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    show consQbMulti (costFun (fun _ => false) p) = true
    apply consQbMulti_true_of_ne
    · intro hcon
      have hf : (costFun (fun _ => false) p).1 = 0 :=
        congrArg Prod.fst hcon
      change clockFun p = 0 at hf
      have hpos := clockFun_pos p
      omega
    · exact fun h => consumed_2_9_gap.1 p h
    · exact fun h => consumed_4_4_gap.1 p h
    · exact fun h => costFun_empty_ne_of_gt (p := p) (by norm_num) h
  hf_notQ := by simp [consQbMulti]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨loopPair, (OCode.zero, 0), by simp [loopPair, loopCode]⟩
  cost_nonconstant_subU := by
    refine ⟨loopPadPair 0, (OCode.zero, 0), ?_⟩
    show costFun (fun _ => false) (loopPadPair 0)
      ≠ costFun (fun _ => false) (OCode.zero, 0)
    rw [costFun_loopPad_empty, costFun_zero_pair]
    intro hcon
    have hf := congrArg Prod.fst hcon
    simp at hf
  costA_bool := by
    intro O p
    show algCostConsMulti (fun a => if O a then (1 : Int) else 0) p
      = costFun (fun k => O (OCode.query, k)) p
    unfold algCostConsMulti
    have hcond : ((fun a => if O a then (1 : Int) else 0) loopPair == 2)
        = false := by
      cases hO : O loopPair <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) loopPair == 2) = true)]
    congr 1
    funext k
    cases hO : O (OCode.query, k) <;> simp [hO]

/-- TOY complete consumed-clock candidate singling the finite
false-set `{(0,1), (2,9), (4,4), (4,16)}`: machine-computed
`costFun`, stipulated Qb singling and value-2 alg override.
Bounded violators `N = 21`. This is a toy assembly, not a
filler: the alg field is stipulated (see the section note). -/
def consToyBarrierMulti : ConsumedBarrierSlot where
  toConsumedSlot := consToyBaseMulti
  breakRel := by
    refine ⟨fun k => decide (k < 15), loopPair, ?_⟩
    show consQbMulti (costFun (fun k => decide (k < 15)) loopPair) = false
    rw [costFun_loop_oracle (by norm_num : 15 ≤ 15)]
    simp [consQbMulti]
  breakAlg := by
    refine ⟨fun _ => 2, loopPair, ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show consQbMulti (algCostConsMulti (fun _ => 2) loopPair) = false
      simp [algCostConsMulti, consQbMulti]
  boundedViolators := by
    refine ⟨21, ?_⟩
    intro c hc
    apply consQbMulti_true_of_ne
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega

#print axioms evalB2_queries_strict
#print axioms costFun_empty_ne_diag
#print axioms consumed_empty_3_2
#print axioms consumed_empty_4_3
#print axioms consumed_empty_5_3
#print axioms exists_costFun_empty_zero
#print axioms consumed_4_4_gap
#print axioms consumed_2_9_gap
#print axioms consToyBarrierMulti

/-! ## Loop consumedcand_03: consumed algebraic evaluator

`evalB2A` mirrors `evalB2` clause by clause with an
Int-valued oracle `At` (the consumed analogue of
`AEvalnQ` in CandidateAttainShadow, READ ONLY pattern):
the query clause returns the Int answer clamped to
`{0, 1, 2}` (1 if `= 1`, 2 if `= 2`, else 0), so value-2
answers are visible downstream as nonzero values. Consumed
steps are counted exactly as in `evalB2`. -/

def evalB2A (At : Nat → Int) : Nat → Nat → OCode → Nat → Option (Nat × Nat × Nat)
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
    return ((if At x = 1 then 1 else if At x = 2 then 2 else 0), 1, 1)
  | B + 1, F + 1, .pair cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2A At B (F + 1) cf x
    let (z, qz, cz) ← evalB2A At B (F + 1) cg x
    return (Nat.pair y z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .comp cf cg, x => do
    guard (x ≤ F)
    let (y, qy, cy) ← evalB2A At B (F + 1) cg x
    let (z, qz, cz) ← evalB2A At B (F + 1) cf y
    return (z, qy + qz, 1 + cy + cz)
  | B + 1, F + 1, .prec cf cg, x => do
    guard (x ≤ F)
    x.unpaired fun a m =>
      m.casesOn (evalB2A At B (F + 1) cf a) fun y => do
        let (_b, qb, cb) ← evalB2A At B (F + 1) cf a
        let (i, qi, ci) ← evalB2A At B F (.prec cf cg) (Nat.pair a y)
        let (z, qz, cz) ← evalB2A At B (F + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz, 1 + cb + ci + cz)
  | B + 1, F + 1, .rfind' cf, x => do
    guard (x ≤ F)
    x.unpaired fun a m => do
      let (y, qx, cx) ← evalB2A At B (F + 1) cf (Nat.pair a m)
      if y = 0 then
        return (m, qx, 1 + cx)
      else do
        let (res, qr, cr) ← evalB2A At B F (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr, 1 + cx + cr)

/-- Bool-embedded algebraic access reproduces consumed
Boolean evaluation exactly (budget induction, mirroring
`evalB2_queries_strict`; the `AEvalnQ_bool_embed` pattern
of CandidateAttainShadow at fuel grade). -/
theorem evalB2A_bool_embed (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      evalB2A (fun n => if O n then (1 : Int) else 0) B F c x
        = evalB2 O B F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x
    simp [evalB2A, evalB2]
  | succ B ih =>
    intro F c x
    cases F with
    | zero => simp [evalB2A, evalB2]
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | query =>
        by_cases hx : x ≤ F
        · cases hO : O x <;> simp [evalB2A, evalB2, hx, hO]
        · simp [evalB2A, evalB2, hx]
      | pair cf cg =>
        have h1 := ih (F + 1) cf x
        have h2 := ih (F + 1) cg x
        simp [evalB2A, evalB2, h1, h2]
      | comp cf cg =>
        have h1 : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B (F + 1) cg y = evalB2 O B (F + 1) cg y :=
          fun y => ih (F + 1) cg y
        have h2 : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B (F + 1) cf y = evalB2 O B (F + 1) cf y :=
          fun y => ih (F + 1) cf y
        simp [evalB2A, evalB2, h1, h2]
      | prec cf cg =>
        have hcf : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B (F + 1) cf y = evalB2 O B (F + 1) cf y :=
          fun y => ih (F + 1) cf y
        have hcg : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B (F + 1) cg y = evalB2 O B (F + 1) cg y :=
          fun y => ih (F + 1) cg y
        have hrec : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B F (.prec cf cg) y = evalB2 O B F (.prec cf cg) y :=
          fun y => ih F (.prec cf cg) y
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases m with
        | zero => simp [evalB2A, evalB2, hcf]
        | succ m => simp [evalB2A, evalB2, hcf, hcg, hrec]
      | rfind' cf =>
        have hcf : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B (F + 1) cf y = evalB2 O B (F + 1) cf y :=
          fun y => ih (F + 1) cf y
        have hrec : ∀ y, evalB2A (fun n => if O n then (1 : Int) else 0)
            B F (.rfind' cf) y = evalB2 O B F (.rfind' cf) y :=
          fun y => ih F (.rfind' cf) y
        obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
          ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
        cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0)
            B (F + 1) cf (Nat.pair a m) with
        | none =>
          have e1 : evalB2 O B (F + 1) cf (Nat.pair a m) = none := by
            rw [← hcf (Nat.pair a m)]; exact h1
          simp [evalB2A, evalB2, h1, e1]
        | some p =>
          obtain ⟨y0, qx, cx⟩ := p
          have e1 : evalB2 O B (F + 1) cf (Nat.pair a m)
              = some (y0, qx, cx) := by
            rw [← hcf (Nat.pair a m)]; exact h1
          by_cases hy : y0 = 0
          · simp [evalB2A, evalB2, h1, e1, hy]
          · simp [evalB2A, evalB2, h1, e1, hrec, hy]

/-- Algebraic consumed cost (precise): bits is the SAME
empty-oracle Bool consumed clock `clockFun p` as in
`costFun`; actions is the query count of `evalB2A` under
`At` at the same allotment/budget (0 on exhaustion). Total
on all codes/inputs. -/
def algConsumedCost (At : Nat → Int) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2A At (budgetOf p) (fuelOf p) p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

/-- `costA_bool` at consumed grade: bool-embedded algebraic
actions equal oracle actions, bits equal by construction. -/
theorem algConsumedCost_bool (O : Nat → Bool) (p : OCode × Nat) :
    algConsumedCost (fun n => if O n then (1 : Int) else 0) p
      = costFun O p := by
  unfold algConsumedCost costFun
  congr 1
  rw [evalB2A_bool_embed]

/-- Algebraic iteration formula for the loop guard under a
value-2 threshold pattern `At k = 2 if k < m + d else 0`:
the guard value is 2 (nonzero, so iteration continues
exactly as under the Bool threshold), queries and
consumed counts are identical to `evalB2_loop_iter`. -/
theorem evalB2A_loop_iter :
    ∀ (d m B F : Nat),
      d + 3 ≤ B → (m + d) * (m + d) + d + 1 ≤ F →
      evalB2A (fun k => if k < m + d then (2 : Int) else 0)
        B F loopCode (Nat.pair 0 m)
        = some (m + d, d + 1, 4 * (d + 1)) := by
  intro d
  induction d with
  | zero =>
    intro m B F hB hF
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 3 := ⟨B - 3, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    simp only [Nat.add_zero] at hF
    have hpair := pair_zero_eq m
    have hguard : Nat.pair 0 m ≤ F := by
      rw [hpair]
      have hle : m * m ≤ F := by omega
      exact hle
    have hmF : m ≤ F + 1 := by
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        have h2 : (m + 1) * (m + 1) ≤ F := by omega
        omega
    have hcomp : evalB2A (fun k => if k < m + 0 then (2 : Int) else 0)
        (B + 2) (F + 1 + 1)
        (.comp .query .right) (Nat.pair 0 m) = some (0, 1, 3) := by
      have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
      have hnot : ¬ m < m + 0 := by simp
      simp [evalB2A, hg1, hmF, hnot, Nat.unpair_pair]
    simp only [Nat.add_zero] at hcomp ⊢
    have hmF0 : m ≤ F := by
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        omega
    simp [loopCode, evalB2A, hguard, hcomp, hmF, hmF0, Nat.unpair_pair]
  | succ d ih =>
    intro m B F hB hF
    obtain ⟨B, rfl⟩ : ∃ B', B = B' + 4 := ⟨B - 4, by omega⟩
    obtain ⟨F, rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    have hpair := pair_zero_eq m
    have hguard : Nat.pair 0 m ≤ F := by
      rw [hpair]
      have hle : m * m ≤ (m + (d + 1)) * (m + (d + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmF : m ≤ F + 1 := by
      have hle : m * m ≤ (m + (d + 1)) * (m + (d + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        have hle2 : (m + 1) * (m + 1)
            ≤ (m + 1 + (d + 1)) * (m + 1 + (d + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    have hO : m < m + (d + 1) := by omega
    have hcomp : evalB2A
        (fun k => if k < m + (d + 1) then (2 : Int) else 0)
        (B + 3) (F + 1 + 1)
        (.comp .query .right) (Nat.pair 0 m) = some (2, 1, 3) := by
      have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
      simp [evalB2A, hg1, hmF, hO, Nat.unpair_pair]
    have hrec := ih (m + 1) (B + 3) F (by omega) (by
      have e : (m + 1) + d = m + (d + 1) := by omega
      rw [e]
      omega)
    have hthr : (m + 1) + d = m + (d + 1) := by omega
    rw [hthr] at hrec
    rw [show (d + 1) + 1 = 1 + (d + 1) from by omega,
      show 4 * (1 + (d + 1)) = 1 + 3 + 4 * (d + 1) from by ring]
    have hg1 : Nat.pair 0 m ≤ F + 1 := by omega
    have hmF0 : m ≤ F := by
      cases m with
      | zero => omega
      | succ m =>
        have h1 : m + 1 ≤ (m + 1) * (m + 1) := Nat.le_mul_self _
        have hle2 : (m + 1) * (m + 1)
            ≤ (m + 1 + (d + 1)) * (m + 1 + (d + 1)) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
    simp [loopCode, evalB2A, hguard, hg1, hmF, hmF0, hO, hcomp, hrec, Nat.unpair_pair]
    rw [show OCode.rfind' (OCode.comp OCode.query OCode.right) = loopCode from rfl, hrec]
    rfl

/-- The value-2 threshold pattern attains the false-set
point `(4,16)` at the loop pair under `evalB2A`. -/
theorem algConsumedCost_loop15 :
    algConsumedCost (fun k => if k < 15 then (2 : Int) else 0)
      loopPair = (4, 16) := by
  have h := evalB2A_loop_iter 15 0 (budgetOf loopPair) (fuelOf loopPair)
    (by norm_num [budgetOf, fuelOf, loopPair, codeSize_loopCode])
    (by norm_num [fuelOf, loopPair, codeSize_loopCode])
  have hev : evalB2A (fun k => if k < 15 then (2 : Int) else 0)
      (budgetOf loopPair) (fuelOf loopPair) loopCode 0
      = some (15, 16, 64) := by
    simpa [pair_zero_eq] using h
  unfold algConsumedCost
  rw [clockFun_loopPair]
  show (4, match evalB2A
      (fun k => if k < 15 then (2 : Int) else 0)
      (budgetOf loopPair) (fuelOf loopPair) loopCode 0 with
    | some (_, q, _) => q | none => 0) = (4, 16)
  rw [hev]

theorem evalB2A_comp_query_right_const2 {B F m : Nat} (hB : 1 ≤ B)
    (hg : Nat.pair 0 m ≤ F) (hm : m ≤ F) :
    evalB2A (fun _ => (2 : Int)) (B + 1) (F + 1)
      (.comp .query .right) (Nat.pair 0 m) = some (2, 1, 3) := by
  obtain ⟨B, rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
  simp [evalB2A, hg, hm, Nat.unpair_pair]

/-- Constant-2 access never stops the loop: every guard
returns 2, so evaluation recurses until budget/fuel
exhaustion and values `none` (budget induction). -/
theorem evalB2A_const2_loop_none :
    ∀ (B F m : Nat),
      evalB2A (fun _ => (2 : Int)) B F loopCode (Nat.pair 0 m) = none := by
  intro B
  induction B with
  | zero =>
    intro F m
    simp [evalB2A]
  | succ B ih =>
    intro F m
    cases F with
    | zero => simp [evalB2A]
    | succ F =>
      by_cases hg : Nat.pair 0 m ≤ F
      · have hm : m ≤ F := by
          rcases Nat.eq_zero_or_pos m with rfl | hmpos
          · exact Nat.zero_le F
          · have hle : m * m ≤ F := by
              rw [← pair_zero_eq]; exact hg
            have h1 : m ≤ m * m := Nat.le_mul_self m
            omega
        cases B with
        | zero => simp [loopCode, evalB2A, hg, Nat.unpair_pair]
        | succ B =>
          cases B with
          | zero => simp [loopCode, evalB2A, hg, Nat.unpair_pair]
          | succ B =>
            have hcf := evalB2A_comp_query_right_const2 (B := B + 1) (F := F)
              (m := m) (by omega) hg hm
            simp [loopCode, evalB2A, hg, hcf, ih, Nat.unpair_pair]
            intro a a1 b hab
            simp [evalB2A, hg, Nat.unpair_pair] at hcf
            rw [hcf] at hab
            simp at hab
            obtain ⟨rfl, rfl, rfl⟩ := hab
            rw [show OCode.rfind' (OCode.comp OCode.query OCode.right)
                = loopCode from rfl, ih]
            simp
      · simp [loopCode, evalB2A, hg, Nat.unpair_pair]

/-- Constant-2 algebraic access collapses the loop to
exhaustion, actions 0 (the `none` charge). -/
theorem algConsumedCost_const2_loop :
    algConsumedCost (fun _ => (2 : Int)) loopPair = (4, 0) := by
  unfold algConsumedCost
  rw [clockFun_loopPair]
  show (4, match evalB2A (fun _ => (2 : Int)) (budgetOf loopPair)
      (fuelOf loopPair) loopCode (Nat.pair 0 0) with
    | some (_, q, _) => q | none => 0) = (4, 0)
  simp [evalB2A_const2_loop_none]

/-- The breakAlg pattern: value 2 below threshold 15 on the
second component, 0 above. Values are only ever 0 or 2. -/
def atildBreak : (OCode × Nat) → Int :=
  fun a => if a.2 < 15 then 2 else 0

theorem atildBreak_side (a : OCode × Nat) :
    atildBreak a = 0 ∨ atildBreak a = 1 → atildBreak a = 0 := by
  intro ha
  by_cases h : a.2 < 15 <;> simp [atildBreak, h] at ha ⊢

/-- Machine algebraic cost at the consumed clock, in slot
form: `algCost At p = algConsumedCost (At on query inputs) p`. -/
def algCostMachine : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p => algConsumedCost (fun n => At (OCode.query, n)) p

theorem algCostMachine_atildBreak_loopPair :
    algCostMachine atildBreak loopPair = (4, 16) := by
  unfold algCostMachine atildBreak
  exact algConsumedCost_loop15

/-- Machine base slot: same finite false-set design as
`consToyBaseMulti`, but `algCost` is now the machine
evaluator `evalB2A` (not a stipulated override). -/
def consToyBaseMachine : ConsumedSlot where
  oracleCost := costFun
  algCost := algCostMachine
  Qb := consQbMulti
  f := (0, 1)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    show consQbMulti (costFun (fun _ => false) p) = true
    apply consQbMulti_true_of_ne
    · intro hcon
      have hf : (costFun (fun _ => false) p).1 = 0 :=
        congrArg Prod.fst hcon
      change clockFun p = 0 at hf
      have hpos := clockFun_pos p
      omega
    · exact fun h => consumed_2_9_gap.1 p h
    · exact fun h => consumed_4_4_gap.1 p h
    · exact fun h => costFun_empty_ne_of_gt (p := p) (by norm_num) h
  hf_notQ := by simp [consQbMulti]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨loopPair, (OCode.zero, 0), by simp [loopPair, loopCode]⟩
  cost_nonconstant_subU := by
    refine ⟨loopPadPair 0, (OCode.zero, 0), ?_⟩
    show costFun (fun _ => false) (loopPadPair 0)
      ≠ costFun (fun _ => false) (OCode.zero, 0)
    rw [costFun_loopPad_empty, costFun_zero_pair]
    intro hcon
    have hf := congrArg Prod.fst hcon
    simp at hf
  costA_bool := by
    intro O p
    show algCostMachine (fun a => if O a then (1 : Int) else 0) p
      = costFun (fun k => O (OCode.query, k)) p
    unfold algCostMachine
    exact algConsumedCost_bool (fun n => O (OCode.query, n)) p

/-- Machine assembly at the consumed clock: finite false-set
`{(0,1), (2,9), (4,4), (4,16)}`, both currencies
machine-computed (`costFun` and `evalB2A` via
`algConsumedCost`), `breakAlg` witnessed by the value-2
threshold pattern at the loop pair. Labelled
consumed-variant complete for the cost parts (the finite
false-set Qb is the candidate design, as in N2); no
slot(ii) filler claim is made. -/
def consBarrierMultiMachine : ConsumedBarrierSlot where
  toConsumedSlot := consToyBaseMachine
  breakRel := by
    refine ⟨fun k => decide (k < 15), loopPair, ?_⟩
    show consQbMulti (costFun (fun k => decide (k < 15)) loopPair) = false
    rw [costFun_loop_oracle (by norm_num : 15 ≤ 15)]
    simp [consQbMulti]
  breakAlg := by
    refine ⟨atildBreak, loopPair, atildBreak_side, ?_⟩
    show consQbMulti (algCostMachine atildBreak loopPair) = false
    rw [algCostMachine_atildBreak_loopPair]
    simp [consQbMulti]
  boundedViolators := by
    refine ⟨21, ?_⟩
    intro c hc
    apply consQbMulti_true_of_ne
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega
    · intro hcon
      subst hcon
      simp only [bits, actions] at hc
      omega

#print axioms evalB2A_bool_embed
#print axioms algConsumedCost_bool
#print axioms evalB2A_loop_iter
#print axioms algConsumedCost_loop15
#print axioms algConsumedCost_const2_loop
#print axioms consBarrierMultiMachine

end ConsumedCandidateShadow
