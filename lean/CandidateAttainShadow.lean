import SlotIIAtom

/-!
# Item 1 attainability shadow (classes 1-4, design/shadow only)

Question: does attainability (A4 of item1_06/07) follow from real
clock/cost classes, or is it independent there too? No filler
existence is claimed, no P vs NP claim, no circuit lower bound.
Reusable machinery (pumpCode, codeSize, codeEqB, evalB replica,
costB, codesUpTo) is copied from CandidateShadow /
CandidatePhaseShadow / CandidateCoverageShadow with attribution;
this file must stand alone against SlotIIAtom.
-/

namespace CandidateAttainShadow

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

theorem tmCost_mem (O : Nat → Bool) (fuel : Nat) (c : OCode) (x : Nat) :
    ∃ q, tmCost O fuel c x = (fuel, q) := by
  unfold tmCost
  cases OEvalnQ O fuel c x with
  | none => exact ⟨0, by simp⟩
  | some p => exact ⟨p.2, by simp⟩

/-- Top-level fuel guard: input above the guard bound exhausts. -/
theorem tmCost_guard {k : Nat} {c : OCode} {x : Nat} (hx : k < x)
    (O : Nat → Bool) :
    tmCost O (k + 1) c x = (k + 1, 0) := by
  have h : ¬ x ≤ k := by omega
  cases c <;> simp [tmCost, OEvalnQ, h]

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

set_option maxRecDepth 100000 in
/-- Kernel spectrum fact at size 4, clock = size: no size-4 code
at input < 4 attains (4,4) at the empty oracle.

PROOF NOTE (updated loop item1_20): plain `decide` over the
generated table fails to reduce (stuck on beta-redex code terms
from generation), but `decide +kernel` at raised maxRecDepth
succeeds kernel-side; standard trio only (see #print axioms). -/
theorem size4_all_ok :
    (exactList 4).all (fun c =>
      [0, 1, 2, 3].all (fun x => costB (fun _ => false) 4 c x != (4, 4)))
      = true := by
  decide +kernel

theorem size4_empty_ne {c : OCode} {x : Nat}
    (hc : codeSize c = 4) (hx : x < 4) :
    costB (fun _ => false) 4 c x ≠ (4, 4) := by
  have hmem : c ∈ exactList 4 := by
    have h := mem_exactList c
    rwa [hc] at h
  have hxmem : x ∈ ([0, 1, 2, 3] : List Nat) := by
    interval_cases x <;> simp
  have hall := List.all_eq_true.mp size4_all_ok c hmem
  have hallx := List.all_eq_true.mp hall x hxmem
  simpa using hallx


/-! ## Schema copy (from CandidateCoverageShadow, attribution) and
the size-clock evasion instance. -/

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

def sizeClock (p : OCode × Nat) : Nat := codeSize p.1

def witnessCode : OCode := .rfind' (.prec .query .query)

def witnessPair : OCode × Nat := (witnessCode, 0)

theorem witnessCode_size : codeSize witnessCode = 4 := rfl

theorem witness_oracle_cost :
    tmCost (fun n => Nat.testBit 1 n) 4 witnessCode 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

def sizeQb : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 4) then false else true

theorem sizeQb_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 4)) :
    sizeQb c = true := by
  simp [sizeQb, h1, h4]

def algCostSize : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At witnessPair == 2 then (4, 4)
    else tmCost (fun n => At (OCode.query, n) = 1) (sizeClock p) p.1 p.2

/-- TOY size-clock evasion base: clock = syntactic size, ONE Qb
false at (0,1) and (4,4), machine-computed costs. -/
def sizeEvasionBase : SchemaSlot where
  clockU := sizeClock
  clockB := sizeClock
  predU := fun _ => True
  predB := fun _ => True
  oracleCostU := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (sizeClock p) p.1 p.2
  oracleCostB := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (sizeClock p) p.1 p.2
  algCost := algCostSize
  Qb := sizeQb
  f := (0, 1)
  tmU := fun _ _ => rfl
  tmB := fun _ _ => rfl
  universal := by
    intro p _
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (sizeClock p) p.1 p.2
    show sizeQb (tmCost (fun _ => false) (sizeClock p) p.1 p.2) = true
    rw [hq]
    apply sizeQb_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [sizeClock] at h1
      have := codeSize_pos p.1
      omega
    · intro hcon
      have hsize : sizeClock p = 4 := congrArg Prod.fst hcon
      have hq4 : q = 4 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) (sizeClock p) p.1 p.2 = (4, 4) := by
        rw [hq, hsize, hq4]
      rw [hsize] at hcost
      have hsize' : codeSize p.1 = 4 := hsize
      by_cases hx : p.2 < 4
      · have hne := size4_empty_ne hsize' hx
        rw [costB_eq_tmCost] at hne
        exact hne hcost
      · have hg := tmCost_guard (O := fun _ => false) (k := 3)
          (c := p.1) (x := p.2) (by omega)
        rw [hg] at hcost
        simp at hcost
  hf_notQ := by simp [sizeQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨witnessPair, (.zero, 0), trivial, trivial,
    by simp [witnessPair, witnessCode]⟩
  cost_nonconstant_subU := by
    refine ⟨witnessPair, (.zero, 0), trivial, trivial, ?_⟩
    have h1 : sizeClock witnessPair = 4 := witnessCode_size
    have h2 : sizeClock (OCode.zero, 0) = 1 := rfl
    show tmCost (fun _ => false) (sizeClock witnessPair) witnessCode 0
      ≠ tmCost (fun _ => false) (sizeClock (OCode.zero, 0)) OCode.zero 0
    rw [h1, h2]
    intro hcon
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) 4 witnessCode 0
    have hz : tmCost (fun _ => false) 1 OCode.zero 0 = (1, 0) := by
      simp [tmCost, OEvalnQ]
    rw [hq, hz] at hcon
    simp at hcon
  costA_bool := by
    intro O p
    show algCostSize (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostSize
    have hcond : ((fun a => if O a then (1 : Int) else 0) witnessPair == 2)
        = false := by
      cases hO : O witnessPair <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) witnessPair == 2) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]

/-- TOY size-clock evasion barrier. -/
def sizeEvasionBarrier : SchemaBarrier where
  toSchemaSlot := sizeEvasionBase
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, witnessPair, trivial, ?_⟩
    show sizeQb (tmCost (fun n => Nat.testBit 1 n) (sizeClock witnessPair)
      witnessCode 0) = false
    have h1 : sizeClock witnessPair = 4 := witnessCode_size
    rw [h1, witness_oracle_cost]
    simp [sizeQb]
  breakAlg := by
    refine ⟨fun _ => 2, witnessPair, trivial, ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show sizeQb (algCostSize (fun _ => 2) witnessPair) = false
      simp [algCostSize, sizeQb]
  boundedViolators := by
    refine ⟨9, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (4, 4)
      · subst h4; simp [bits, actions] at hc
      · exact sizeQb_true_of_ne h1 h4

/-- A4 is independent in the size-clock class (clock = size):
the evasion instance is simultaneous and not attainable. -/
theorem sizeEvasion_not_attainable : ¬ Attainable sizeEvasionBase := by
  intro hA
  obtain ⟨p', _hp', hcost⟩ := hA witnessPair 4 trivial
  have huniv := sizeEvasionBase.universal p' trivial
  have hclock : sizeEvasionBase.clockB witnessPair = 4 := witnessCode_size
  rw [hclock] at hcost
  rw [hcost] at huniv
  have huniv' : sizeQb (4, 4) = true := huniv
  simp [sizeQb] at huniv'

theorem sizeEvasion_simultaneous :
    (∀ p, sizeEvasionBase.clockU p = sizeEvasionBase.clockB p)
    ∧ (∀ p, sizeEvasionBase.predU p ↔ sizeEvasionBase.predB p) :=
  ⟨fun _ => rfl, fun _ => Iff.rfl⟩

/-! ## Class 2: input clocks. Attainability derived. -/

/-- Weakened attainability A4': only query counts actually attained
by a B-side (breaking) evaluation need an empty-oracle witness.
`schema_pump_imp` only ever uses this form. -/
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

/-- Input clocks with a sub-clock witness input carrying admissible
pump codes: attainability (full A4) DERIVES. Pump richness is the
`pumpCode` family at suitable inputs; no same-input restriction. -/
theorem attainable_of_input_clock_witness (S : SchemaSlot) (B : Nat → Nat)
    (hU : ∀ p, S.clockU p = B p.2) (hB : ∀ p, S.clockB p = B p.2)
    (hwit : ∀ (p : OCode × Nat) (q' : Nat), ∃ x',
      B x' = B p.2 ∧ x' < B x' ∧ S.predU (pumpCode q', x')) :
    Attainable S := by
  intro p q' hpred
  obtain ⟨x', hx1, hx2, hx3⟩ := hwit p q'
  refine ⟨(pumpCode q', x'), hx3, ?_⟩
  have hclk : S.clockU (pumpCode q', x') = S.clockB p := by
    rw [hU, hx1, ← hB p]
  rw [S.tmU, hclk]
  have hlt : x' < S.clockB p := by
    rw [hB p]; exact hx1 ▸ hx2
  obtain ⟨k, hk⟩ : ∃ k, S.clockB p = k + 1 := ⟨S.clockB p - 1, by omega⟩
  rw [hk]
  exact pump_tmCost_any (fun _ => false) k q' x' (by omega)

/-- Corollary: polynomial-style input clock `x + 2` (witness = the
same input), pump codes admissible everywhere (e.g. predU = True). -/
theorem attainable_input_clock_poly2 (S : SchemaSlot)
    (hU : ∀ p, S.clockU p = p.2 + 2) (hB : ∀ p, S.clockB p = p.2 + 2)
    (hpump : ∀ (q x : Nat), S.predU (pumpCode q, x)) :
    Attainable S := by
  apply attainable_of_input_clock_witness S (fun x => x + 2) hU hB
  intro p q'
  exact ⟨p.2, rfl, by omega, hpump q' p.2⟩

/-- Corollary: constant clock >= 1 seen as an input clock
(witness input 0), recovering the single-fuel regime with the
pump-closure hypothesis at input 0 only. -/
theorem attainable_input_clock_const (S : SchemaSlot) (c : Nat) (hc : 1 ≤ c)
    (hU : ∀ p, S.clockU p = c) (hB : ∀ p, S.clockB p = c)
    (hpump0 : ∀ q, S.predU (pumpCode q, 0)) :
    Attainable S := by
  apply attainable_of_input_clock_witness S (fun _ => c) hU hB
  intro p q'
  exact ⟨0, rfl, by omega, hpump0 q'⟩

/-! ## Class 3: TM2-grade costs (steps to halt, queries).

Cost model defined here (scoped): `runQ` iterates `tmStepQ`
(instrumented TM2 steps from SlotIIAtom) counting queries and
steps-to-halt. Attainability = every oracle-attained halting
pair (t,q) is attained at the empty oracle by some machine/input
in exactly t steps. -/

def runQ (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool) :
    Nat → tm.Cfg → tm.Cfg × Nat × Nat
  | 0, cfg => (cfg, 0, 0)
  | fuel + 1, cfg =>
    match cfg with
    | ⟨none, _, _⟩ => (cfg, 0, 0)
    | ⟨some l, v, S⟩ =>
      let r := stepAuxQ O tm.queryAlpha (tm.m l) v S
      let rest := runQ tm O fuel r.1
      (rest.1, r.2 + rest.2.1, rest.2.2 + 1)

/-- Query chain: `q'` query nodes then halt, all in one TM2 step. -/
def chainStmt : Nat → Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2)
    (Fin 2) (Fin 2) 0
  | 0 => .halt
  | n + 1 => .query (fun v _ => v) (chainStmt n)

theorem stepAuxQ_chain (O : List Bool → Bool) :
    ∀ (q' : Nat) (v : Fin 2) (S : ∀ k : Fin 2, List (Fin 2)),
      stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
          (σ := Fin 2) (kq := 0) O fin2EquivBool (chainStmt q') v S
        = (⟨none, v, S⟩, q') := by
  intro q'
  induction q' with
  | zero =>
    intro v S
    simp [chainStmt, stepAuxQ]
  | succ q' ih =>
    intro v S
    simp [chainStmt, stepAuxQ, ih]

/-- Pop-loop statement at label 0: pop one symbol per step, else
goto the chain label 1. -/
def popStmt : Turing.OracleTM2.Stmt (fun _ : Fin 2 => Fin 2)
    (Fin 2) (Fin 2) 0 :=
  .peek 0 (fun _ o => if o.isSome then 1 else 0)
    (.branch (fun s => s = 1)
      (.pop 0 (fun _ _ => 0) (.goto (fun _ => 0)))
      (.goto (fun _ => 1)))

/-- Padding machine family: label 0 pops input symbols one per
step (0 queries), label 1 is the query chain. `main` selects the
entry label (0 for >=2 steps via input pops, 1 for 1 step). -/
def popChainTM (main : Fin 2) (q' : Nat) : Turing.BoolOracleFinTM2 where
  K := Fin 2
  KDecidableEq := inferInstance
  KFin := inferInstance
  k₀ := 0
  k₁ := 1
  kq := 0
  Γ := fun _ => Fin 2
  Γk₀Fin := inferInstance
  queryAlpha := fin2EquivBool
  Λ := Fin 2
  ΛFin := inferInstance
  main := main
  σ := Fin 2
  σFin := inferInstance
  initialState := 0
  m := fun l => if l = 0 then popStmt else chainStmt q'

def popCfg (q' n : Nat) : (popChainTM 0 q').Cfg :=
  ⟨some (0 : Fin 2), (0 : Fin 2),
    fun k : Fin 2 => if k = 0 then List.replicate n (1 : Fin 2) else []⟩

theorem popChain_init (q' a : Nat) :
    (popChainTM 0 q').initList (List.replicate a (1 : Fin 2))
      = popCfg q' a := by
  simp [popChainTM, Turing.BoolOracleFinTM2.initList_def, popCfg]

theorem runQ_none_fuel (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
    (fuel : Nat) (v : tm.σ) (S : ∀ k, List (tm.Γ k)) :
    runQ tm O fuel ⟨none, v, S⟩ = (⟨none, v, S⟩, 0, 0) := by
  cases fuel <;> rfl

theorem stepAuxQ_pop_empty (O : List Bool → Bool)
    (S : ∀ k : Fin 2, List (Fin 2)) (hS : S 0 = []) :
    stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
        (σ := Fin 2) (kq := 0) O fin2EquivBool popStmt 0 S
      = (⟨some (1 : Fin 2), (0 : Fin 2), S⟩, 0) := by
  simp [popStmt, stepAuxQ, hS]

theorem stepAuxQ_pop_cons (O : List Bool → Bool) (x : Fin 2)
    (rest : List (Fin 2)) (S : ∀ k : Fin 2, List (Fin 2))
    (hS : S 0 = x :: rest) :
    stepAuxQ (K := Fin 2) (Γ := fun _ : Fin 2 => Fin 2) (Λ := Fin 2)
        (σ := Fin 2) (kq := 0) O fin2EquivBool popStmt 0 S
      = (⟨some (0 : Fin 2), (0 : Fin 2), Function.update S 0 rest⟩, 0) := by
  simp [popStmt, stepAuxQ, hS]

theorem update_popCfg_stacks (a : Nat) :
    Function.update
        (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
          else [])
        (0 : Fin 2) (List.replicate a (1 : Fin 2))
      = fun k : Fin 2 => if k = 0 then List.replicate a (1 : Fin 2)
          else [] := by
  funext k
  by_cases hk : k = 0
  · subst hk; simp [Function.update]
  · simp [Function.update, hk]

theorem runQ_pop_empty_step (q' : Nat) (O : List Bool → Bool) (fuel : Nat) :
    runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' 0)
      = ((runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).1,
         (runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).2.1,
         (runQ (popChainTM 0 q') O fuel
            ⟨some (1 : Fin 2), (0 : Fin 2),
              fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else []⟩).2.2 + 1) := by
  have hm0 : (popChainTM 0 q').m (0 : Fin 2) = popStmt := by
    simp [popChainTM]
  have hqA : (popChainTM 0 q').queryAlpha = fin2EquivBool := rfl
  have hstep : stepAuxQ O (popChainTM 0 q').queryAlpha
        ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
        (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])
      = (⟨some (1 : Fin 2), (0 : Fin 2),
          fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
          else []⟩, 0) := by
    rw [hm0, hqA]
    exact stepAuxQ_pop_empty O
      (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])
      (by decide)
  calc runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' 0)
      = ((runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                else [])).1).1,
         (stepAuxQ O (popChainTM 0 q').queryAlpha
            ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else [])).2
          + (runQ (popChainTM 0 q') O fuel
              (stepAuxQ O (popChainTM 0 q').queryAlpha
                ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
                (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                  else [])).1).2.1,
         (runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
                else [])).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep]; simp

theorem runQ_pop_cons_step (q' : Nat) (O : List Bool → Bool)
    (fuel a : Nat) :
    runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' (a + 1))
      = ((runQ (popChainTM 0 q') O fuel (popCfg q' a)).1,
         (runQ (popChainTM 0 q') O fuel (popCfg q' a)).2.1,
         (runQ (popChainTM 0 q') O fuel (popCfg q' a)).2.2 + 1) := by
  have hm0 : (popChainTM 0 q').m (0 : Fin 2) = popStmt := by
    simp [popChainTM]
  have hqA : (popChainTM 0 q').queryAlpha = fin2EquivBool := rfl
  have hcfg : (⟨some (0 : Fin 2), (0 : Fin 2),
        Function.update
          (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
            else [])
          (0 : Fin 2) (List.replicate a (1 : Fin 2))⟩ :
      (popChainTM 0 q').Cfg) = popCfg q' a :=
    congrArg (fun S => (⟨some (0 : Fin 2), (0 : Fin 2), S⟩ :
      (popChainTM 0 q').Cfg)) (update_popCfg_stacks a)
  have hstep : stepAuxQ O (popChainTM 0 q').queryAlpha
        ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
        (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
          else [])
      = (⟨some (0 : Fin 2), (0 : Fin 2),
          Function.update
            (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
              else [])
            (0 : Fin 2) (List.replicate a (1 : Fin 2))⟩, 0) := by
    rw [hm0, hqA]
    exact stepAuxQ_pop_cons O 1 _ _ (by exact List.replicate_succ)
  calc runQ (popChainTM 0 q') O (fuel + 1) (popCfg q' (a + 1))
      = ((runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                else [])).1).1,
         (stepAuxQ O (popChainTM 0 q').queryAlpha
            ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
              else [])).2
          + (runQ (popChainTM 0 q') O fuel
              (stepAuxQ O (popChainTM 0 q').queryAlpha
                ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
                (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                  else [])).1).2.1,
         (runQ (popChainTM 0 q') O fuel
            (stepAuxQ O (popChainTM 0 q').queryAlpha
              ((popChainTM 0 q').m (0 : Fin 2)) (0 : Fin 2)
              (fun k : Fin 2 => if k = 0 then List.replicate (a + 1) (1 : Fin 2)
                else [])).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep, hcfg]; simp

theorem runQ_chain_step (main : Fin 2) (q' : Nat) (O : List Bool → Bool)
    (fuel : Nat) (S : ∀ k : Fin 2, List (Fin 2)) :
    runQ (popChainTM main q') O (fuel + 1)
        ⟨some (1 : Fin 2), (0 : Fin 2), S⟩
      = ((runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).1,
         q' + (runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).2.1,
         (runQ (popChainTM main q') O fuel ⟨none, (0 : Fin 2), S⟩).2.2 + 1) := by
  have hm1 : (popChainTM main q').m (1 : Fin 2) = chainStmt q' := by
    simp [popChainTM]
  have hqA : (popChainTM main q').queryAlpha = fin2EquivBool := rfl
  have hstep : stepAuxQ O (popChainTM main q').queryAlpha
        ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S
      = (⟨none, (0 : Fin 2), S⟩, q') := by
    rw [hm1, hqA]
    exact stepAuxQ_chain O q' (0 : Fin 2) S
  calc runQ (popChainTM main q') O (fuel + 1)
        ⟨some (1 : Fin 2), (0 : Fin 2), S⟩
      = ((runQ (popChainTM main q') O fuel
            (stepAuxQ O (popChainTM main q').queryAlpha
              ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).1,
         (stepAuxQ O (popChainTM main q').queryAlpha
            ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).2
          + (runQ (popChainTM main q') O fuel
              (stepAuxQ O (popChainTM main q').queryAlpha
                ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).2.1,
         (runQ (popChainTM main q') O fuel
            (stepAuxQ O (popChainTM main q').queryAlpha
              ((popChainTM main q').m (1 : Fin 2)) (0 : Fin 2) S).1).2.2 + 1) := rfl
    _ = _ := by rw [hstep]

/-- One-step-at-a-time pop phase, by induction on input length:
`a` pops + 1 goto step + 1 chain step = a+2 steps, q' queries. -/
theorem popChain_run (O : List Bool → Bool) :
    ∀ (q' a : Nat),
      runQ (popChainTM 0 q') O (a + 2) (popCfg q' a)
        = (⟨none, (0 : Fin 2),
            fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
            else []⟩, q', a + 2) := by
  intro q' a
  induction a with
  | zero =>
    show runQ (popChainTM 0 q') O (1 + 1) (popCfg q' 0) = _
    have h1 := runQ_pop_empty_step q' O 1
    have h2 : runQ (popChainTM 0 q') O 1
          ⟨some (1 : Fin 2), (0 : Fin 2),
            fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
            else []⟩
        = (⟨none, (0 : Fin 2),
            fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
            else []⟩, q', 1) :=
      (runQ_chain_step 0 q' O 0
        (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2) else [])).trans
        (congrArg (fun r => (r.1, q' + r.2.1, r.2.2 + 1))
          (runQ_none_fuel (popChainTM 0 q') O 0 (0 : Fin 2)
            (fun k : Fin 2 => if k = 0 then List.replicate 0 (1 : Fin 2)
              else [])))
    exact h1.trans (congrArg (fun r => (r.1, r.2.1, r.2.2 + 1)) h2)
  | succ a ih =>
    show runQ (popChainTM 0 q') O ((a + 2) + 1) (popCfg q' (a + 1)) = _
    rw [runQ_pop_cons_step, ih]

/-- Chain-entry machine (main = chain label): q' queries in
exactly 1 step at any oracle. -/
theorem chain_run (O : List Bool → Bool) (q' : Nat) :
    ∃ cfg', runQ (popChainTM 1 q') O 1
        ((popChainTM 1 q').initList []) = (cfg', q', 1) ∧ cfg'.1 = none := by
  refine ⟨⟨none, (0 : Fin 2), fun k : Fin 2 => []⟩, ?_, rfl⟩
  have hinit : (popChainTM 1 q').initList []
      = ⟨some (1 : Fin 2), (0 : Fin 2), fun k : Fin 2 => []⟩ := by
    simp [popChainTM, Turing.BoolOracleFinTM2.initList_def]
  rw [hinit]
  exact (runQ_chain_step 1 q' O 0 (fun k : Fin 2 => [])).trans
    (congrArg (fun r => (r.1, q' + r.2.1, r.2.2 + 1))
      (runQ_none_fuel (popChainTM 1 q') O 0 (0 : Fin 2)
        (fun k : Fin 2 => [])))

/-- TM2 attainability for breaking pairs (A4' at TM2 grade):
every oracle-attained halting (steps, queries) pair is attained
at the empty oracle, by the pop/chain padding machines. -/
theorem tm2_attainable_breaking :
    ∀ (tm : Turing.BoolOracleFinTM2) (O : List Bool → Bool)
      (L : List (tm.Γ tm.k₀)) (t q' : Nat) (cfg : tm.Cfg),
      runQ tm O t (tm.initList L) = (cfg, q', t) → cfg.1 = none →
      ∃ (tm' : Turing.BoolOracleFinTM2) (L' : List (tm'.Γ tm'.k₀))
        (cfg' : tm'.Cfg),
        runQ tm' (fun _ => false) t (tm'.initList L') = (cfg', q', t)
        ∧ cfg'.1 = none := by
  intro tm O L t q' cfg hrun hhalt
  cases t with
  | zero =>
    simp only [runQ, Prod.mk.injEq] at hrun
    obtain ⟨h1, -, -⟩ := hrun
    rw [← h1] at hhalt
    simp [Turing.BoolOracleFinTM2.initList_def] at hhalt
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨cfg', h1, h2⟩ := chain_run (fun _ => false) q'
      exact ⟨popChainTM 1 q', [], cfg', h1, h2⟩
    | succ a =>
      refine ⟨popChainTM 0 q', List.replicate a (1 : Fin 2),
        ⟨none, (0 : Fin 2),
          fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
          else []⟩, ?_, rfl⟩
      rw [popChain_init]
      exact popChain_run (fun _ => false) q' a

/-- Full TM2 attainability for t >= 1 (every query count). -/
theorem tm2_attainable_pos :
    ∀ (t q' : Nat), 1 ≤ t →
      ∃ (tm' : Turing.BoolOracleFinTM2) (L' : List (tm'.Γ tm'.k₀))
        (cfg' : tm'.Cfg),
        runQ tm' (fun _ => false) t (tm'.initList L') = (cfg', q', t)
        ∧ cfg'.1 = none := by
  intro t q' ht
  cases t with
  | zero => omega
  | succ t =>
    cases t with
    | zero =>
      obtain ⟨cfg', h1, h2⟩ := chain_run (fun _ => false) q'
      exact ⟨popChainTM 1 q', [], cfg', h1, h2⟩
    | succ a =>
      refine ⟨popChainTM 0 q', List.replicate a (1 : Fin 2),
        ⟨none, (0 : Fin 2),
          fun k : Fin 2 => if k = (0 : Fin 2) then ([] : List (Fin 2))
          else []⟩, ?_, rfl⟩
      rw [popChain_init]
      exact popChain_run (fun _ => false) q' a

/-! ## Class 4: evaluator-computed (consumed) clocks.

Evaluator `evalB2` mirrors `evalB` clause by clause and additionally
counts consumed steps (one per executed node, accumulated over
subcalls; the prec base code is counted once in the succ branch).
Allotment fuel for code/input `p` is `2^(size+x+4)` (budget =
fuel+size+1). Clock = steps CONSUMED at the empty oracle;
cost actions = queries under the actual oracle. Allotted != consumed. -/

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

/-- Queries never exceed consumed steps, for any oracle. -/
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

/-- The rfind loop code: empty oracle stops after 1 iteration
(consumed 4); oracle true below 15 iterates 16 times. -/
def loopCode : OCode := .rfind' (.comp .query .right)

def loopPair : OCode × Nat := (loopCode, 0)

set_option maxRecDepth 100000 in
theorem loopClock : clockFun loopPair = 4 := by
  simp [clockFun, loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

set_option maxRecDepth 100000 in
theorem loop_oracle_cost :
    costFun (fun n => decide (n < 15)) loopPair = (4, 16) := by
  unfold costFun
  rw [loopClock]
  congr 1
  simp [loopPair, loopCode, fuelOf, budgetOf, codeSize, evalB2]
  decide

/-- Empty-oracle consumed costs never attain the loop pair (4,16)
nor the cheap point (0,1): the universal side of the evasion. -/
theorem costFun_empty_ne {p : OCode × Nat} :
    costFun (fun _ => false) p ≠ (4, 16)
    ∧ costFun (fun _ => false) p ≠ (0, 1) := by
  constructor
  · intro h
    have hle := costFun_empty_queries_le_clock (p := p)
    have h4 : clockFun p = 4 := congrArg Prod.fst h
    rw [h] at hle
    simp [h4] at hle
  · intro h
    have hpos := clockFun_pos p
    have h0 : clockFun p = 0 := congrArg Prod.fst h
    omega

/-- Attainability predicate for the consumed-clock cost model. -/
def AttainableConsumed : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat),
    ∃ p', costFun (fun _ => false) p' = (clockFun p, q')

/-- A4 is independent in class 4: the loop pair's (4,16) is
oracle-attained but empty-unattainable, since empty queries are
bounded by the empty-consumed clock itself. -/
theorem consumed_not_attainable : ¬ AttainableConsumed := by
  intro hA
  obtain ⟨p', hp'⟩ := hA loopPair 16
  rw [loopClock] at hp'
  exact costFun_empty_ne.1 hp'

#print axioms mem_codesUpTo_self
#print axioms size4_all_ok
#print axioms size4_empty_ne
#print axioms sizeEvasionBarrier
#print axioms sizeEvasion_not_attainable
#print axioms witness_oracle_cost
#print axioms schema_pump_imp'
#print axioms attainable_of_input_clock_witness
#print axioms attainable_input_clock_poly2
#print axioms attainable_input_clock_const
#print axioms stepAuxQ_chain
#print axioms popChain_run
#print axioms tm2_attainable_breaking
#print axioms tm2_attainable_pos
#print axioms evalB2_queries_le_consumed
#print axioms evalB2_consumed_pos
#print axioms loopClock
#print axioms loop_oracle_cost
#print axioms costFun_empty_ne
#print axioms consumed_not_attainable

/-! ## Symbolic pair sets (loop item1_21): exact possible
(output, queries) pairs of `evalB` over ALL oracles, by budget
recursion. Soundness by induction on budget; subset tables by
kernel decide+kernel. -/

def pset : Nat → Nat → OCode → Nat → List (Nat × Nat)
  | 0, _, _, _ => []
  | _ + 1, 0, _, _ => []
  | B + 1, F + 1, .zero, x => if x ≤ F then [(0, 0)] else []
  | B + 1, F + 1, .succ, x => if x ≤ F then [(x + 1, 0)] else []
  | B + 1, F + 1, .left, x => if x ≤ F then [(x.unpair.1, 0)] else []
  | B + 1, F + 1, .right, x => if x ≤ F then [(x.unpair.2, 0)] else []
  | B + 1, F + 1, .query, x => if x ≤ F then [(0, 1), (1, 1)] else []
  | B + 1, F + 1, .pair cf cg, x =>
    if x ≤ F then
      (pset B (F + 1) cf x).flatMap fun p1 =>
        (pset B (F + 1) cg x).map fun p2 => (Nat.pair p1.1 p2.1, p1.2 + p2.2)
    else []
  | B + 1, F + 1, .comp cf cg, x =>
    if x ≤ F then
      (pset B (F + 1) cg x).flatMap fun p1 =>
        (pset B (F + 1) cf p1.1).map fun p2 => (p2.1, p1.2 + p2.2)
    else []
  | B + 1, F + 1, .prec cf cg, x =>
    if x ≤ F then
      x.unpaired fun a m =>
        match m with
        | 0 => pset B (F + 1) cf a
        | n + 1 =>
          (pset B (F + 1) cf a).flatMap fun p1 =>
            (pset B F (.prec cf cg) (Nat.pair a n)).flatMap fun p2 =>
              (pset B (F + 1) cg (Nat.pair a (Nat.pair n p2.1))).map
                fun p3 => (p3.1, p1.2 + p2.2 + p3.2)
    else []
  | B + 1, F + 1, .rfind' cf, x =>
    if x ≤ F then
      x.unpaired fun a m =>
        (pset B (F + 1) cf (Nat.pair a m)).flatMap fun p1 =>
          if p1.1 = 0 then [(m, p1.2)]
          else (pset B F (.rfind' cf) (Nat.pair a (m + 1))).map
            fun p2 => (p2.1, p1.2 + p2.2)
    else []

theorem pset_sound :
    ∀ (B F : Nat) (c : OCode) (x : Nat) (O : Nat → Bool) (y q : Nat),
      evalB O B F c x = some (y, q) → (y, q) ∈ pset B F c x := by
  intro B
  induction B with
  | zero =>
    intro F c x O y q h
    simp [evalB] at h
  | succ B ih =>
    intro F c x O y q h
    cases F with
    | zero => simp [evalB] at h
    | succ F =>
      cases c with
      | zero =>
        by_cases hx : x ≤ F <;> simp [evalB, pset, hx] at h ⊢ <;> omega
      | succ =>
        by_cases hx : x ≤ F <;> simp [evalB, pset, hx] at h ⊢ <;> omega
      | left =>
        by_cases hx : x ≤ F <;> simp [evalB, pset, hx] at h ⊢ <;> omega
      | right =>
        by_cases hx : x ≤ F <;> simp [evalB, pset, hx] at h ⊢ <;> omega
      | query =>
        by_cases hx : x ≤ F
        · simp [evalB, pset, hx] at h ⊢
          cases hO : O x <;> simp [hO] at h ⊢ <;> tauto
        · simp [evalB, pset, hx] at h
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB O B (F + 1) cf x with
          | none => simp [evalB, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1⟩ := r1
            cases h2 : evalB O B (F + 1) cg x with
            | none => simp [evalB, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2⟩ := r2
              simp [evalB, hx, h1, h2] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [pset, hx, if_true]
              exact List.mem_flatMap.mpr ⟨(y1, q1), ih (F + 1) cf x O y1 q1 h1,
                List.mem_map.mpr ⟨(y2, q2), ih (F + 1) cg x O y2 q2 h2, rfl⟩⟩
        · simp [evalB, pset, hx] at h
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB O B (F + 1) cg x with
          | none => simp [evalB, hx, h1] at h
          | some r1 =>
            obtain ⟨y1, q1⟩ := r1
            cases h2 : evalB O B (F + 1) cf y1 with
            | none => simp [evalB, hx, h1, h2] at h
            | some r2 =>
              obtain ⟨y2, q2⟩ := r2
              simp [evalB, hx, h1, h2] at h
              obtain ⟨rfl, rfl⟩ := h
              simp only [pset, hx, if_true]
              exact List.mem_flatMap.mpr ⟨(y1, q1), ih (F + 1) cg x O y1 q1 h1,
                List.mem_map.mpr ⟨(y2, q2), ih (F + 1) cf y1 O y2 q2 h2, rfl⟩⟩
        · simp [evalB, pset, hx] at h
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB, pset, hx, guard_true, Nat.unpaired,
              Nat.unpair_pair] at h ⊢
            exact ih (F + 1) cf a O y q h
          | succ n =>
            cases h1 : evalB O B (F + 1) cf a with
            | none => simp [evalB, hx, h1] at h
            | some r1 =>
              obtain ⟨_b, qb⟩ := r1
              cases h2 : evalB O B F (.prec cf cg) (Nat.pair a n) with
              | none => simp [evalB, hx, h1, h2] at h
              | some r2 =>
                obtain ⟨i, qi⟩ := r2
                cases h3 : evalB O B (F + 1) cg (Nat.pair a (Nat.pair n i)) with
                | none => simp [evalB, hx, h1, h2, h3] at h
                | some r3 =>
                  obtain ⟨z, qz⟩ := r3
                  simp [evalB, hx, h1, h2, h3] at h
                  obtain ⟨rfl, rfl⟩ := h
                  simp only [pset, hx, if_true, Nat.unpaired, Nat.unpair_pair]
                  exact List.mem_flatMap.mpr ⟨(_b, qb), ih (F + 1) cf a O _ qb h1,
                    List.mem_flatMap.mpr ⟨(i, qi),
                      ih F (.prec cf cg) (Nat.pair a n) O i qi h2,
                      List.mem_map.mpr ⟨(z, qz),
                        ih (F + 1) cg (Nat.pair a (Nat.pair n i)) O z qz h3, rfl⟩⟩⟩
        · simp [evalB, pset, hx] at h
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB O B (F + 1) cf (Nat.pair a m) with
          | none => simp [evalB, hx, h1] at h
          | some r1 =>
            obtain ⟨y0, qx⟩ := r1
            by_cases hy : y0 = 0
            · simp [evalB, hx, h1, hy] at h
              obtain ⟨rfl, rfl⟩ := h
              subst hy
              simp only [pset, hx, if_true, Nat.unpaired, Nat.unpair_pair]
              refine List.mem_flatMap.mpr ⟨(0, qx),
                ih (F + 1) cf (Nat.pair a m) O 0 qx h1, ?_⟩
              simp
            · cases h2 : evalB O B F (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [evalB, hx, h1, h2, hy] at h
              | some r2 =>
                obtain ⟨res, qr⟩ := r2
                simp [evalB, hx, h1, h2, hy] at h
                obtain ⟨rfl, rfl⟩ := h
                simp only [pset, hx, if_true, Nat.unpaired, Nat.unpair_pair]
                refine List.mem_flatMap.mpr ⟨(y0, qx),
                  ih (F + 1) cf (Nat.pair a m) O y0 qx h1, ?_⟩
                rw [if_neg hy]
                exact List.mem_map.mpr ⟨(res, qr),
                  ih F (.rfind' cf) (Nat.pair a (m + 1)) O res qr h2, rfl⟩
        · simp [evalB, pset, hx] at h

theorem costB_fst (O : Nat → Bool) (F : Nat) (c : OCode) (x : Nat) :
    (costB O F c x).1 = F := by
  unfold costB
  cases evalB O (F + codeSize c + 1) F c x <;> rfl

set_option maxRecDepth 100000 in
theorem pset_subset_F8 :
    (exactList 3).all (fun c => (List.range 8).all (fun x =>
      (pset (8 + codeSize c + 1) 8 c x).all
        (fun r => r.2 == 0 || r.2 == 1 || r.2 == 2 || r.2 == 3
          || r.2 == 5))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem pset_subset_F9 :
    (exactList 3).all (fun c => (List.range 9).all (fun x =>
      (pset (9 + codeSize c + 1) 9 c x).all
        (fun r => r.2 == 0 || r.2 == 1 || r.2 == 2 || r.2 == 3
          || r.2 == 5))) = true := by
  decide +kernel

/-- Symbolic oracle spectrum at size 3, fuels 8/9: every oracle
query count lies in {0,1,2,3,5} (via pset soundness, no mask
enumeration in the proof). -/
theorem oracle_spec3_mem (F : Nat) (hF : F = 8 ∨ F = 9)
    (O : Nat → Bool) (c : OCode) (x : Nat)
    (hc : c ∈ exactList 3) (hx : x < F) :
    (costB O F c x).2 = 0 ∨ (costB O F c x).2 = 1
    ∨ (costB O F c x).2 = 2 ∨ (costB O F c x).2 = 3
    ∨ (costB O F c x).2 = 5 := by
  have hsub : (pset (F + codeSize c + 1) F c x).all
      (fun r => r.2 == 0 || r.2 == 1 || r.2 == 2 || r.2 == 3
        || r.2 == 5) = true := by
    rcases hF with rfl | rfl
    · exact List.all_eq_true.mp
        (List.all_eq_true.mp pset_subset_F8 c hc) x (List.mem_range.mpr hx)
    · exact List.all_eq_true.mp
        (List.all_eq_true.mp pset_subset_F9 c hc) x (List.mem_range.mpr hx)
  cases hEval : evalB O (F + codeSize c + 1) F c x with
  | none => simp [costB, hEval]
  | some r =>
    obtain ⟨y, q⟩ := r
    have hmem := pset_sound (F + codeSize c + 1) F c x O y q hEval
    have hq := List.all_eq_true.mp hsub (y, q) hmem
    simp only [costB, hEval]
    have hq2 := hq
    simp only [beq_iff_eq, Bool.or_eq_true] at hq2
    tauto

theorem size3_F8_oracle_all_kernel :
    (List.range 256).all (fun m => (exactList 3).all (fun c =>
      (List.range 8).all (fun x =>
        let v := costB (fun n => Nat.testBit m n) 8 c x
        v == (8, 0) || v == (8, 1) || v == (8, 2) || v == (8, 3)
          || v == (8, 5)))) = true := by
  apply List.all_eq_true.mpr
  intro m _
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro x hx
  have hx8 : x < 8 := List.mem_range.mp hx
  have hq := oracle_spec3_mem 8 (Or.inl rfl)
    (fun n => Nat.testBit m n) c x hc hx8
  have hcost : costB (fun n => Nat.testBit m n) 8 c x
      = (8, (costB (fun n => Nat.testBit m n) 8 c x).2) :=
    Prod.ext (costB_fst _ _ _ _) rfl
  rw [hcost]
  rcases hq with h | h | h | h | h <;> rw [h] <;> decide

theorem size3_F9_oracle_all_kernel :
    (List.range 512).all (fun m => (exactList 3).all (fun c =>
      (List.range 9).all (fun x =>
        let v := costB (fun n => Nat.testBit m n) 9 c x
        v == (9, 0) || v == (9, 1) || v == (9, 2) || v == (9, 3)
          || v == (9, 5)))) = true := by
  apply List.all_eq_true.mpr
  intro m _
  apply List.all_eq_true.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro x hx
  have hx9 : x < 9 := List.mem_range.mp hx
  have hq := oracle_spec3_mem 9 (Or.inr rfl)
    (fun n => Nat.testBit m n) c x hc hx9
  have hcost : costB (fun n => Nat.testBit m n) 9 c x
      = (9, (costB (fun n => Nat.testBit m n) 9 c x).2) :=
    Prod.ext (costB_fst _ _ _ _) rfl
  rw [hcost]
  rcases hq with h | h | h | h | h <;> rw [h] <;> decide


/-! ## Task 1 (loop item1_13): class 1b spectra at s=3,4.

Kernel `decide` over generated tables at these sizes failed to
reduce in item1_08 (beta-redex code terms); the spectrum checks
below were originally compiled-evaluation chunks (item1_13,
disclosed there). Updates: item1_20 moved the empty chunks and
the item1_08 size4 chunk to kernel `decide +kernel`; item1_21
replaces the two oracle-mask chunks by the symbolic pset route
above (`oracle_spec3_mem`). No compiled-evaluation proofs remain
in this file. -/

set_option maxRecDepth 100000 in
theorem size3_F8_empty_all :
    (exactList 3).all (fun c => (List.range 8).all (fun x =>
      let v := costB (fun _ => false) 8 c x
      v == (8, 0) || v == (8, 1) || v == (8, 2) || v == (8, 3)
        || v == (8, 5))) = true := by
  decide +kernel

theorem size3_F8_oracle_all :
    (List.range 256).all (fun m => (exactList 3).all (fun c =>
      (List.range 8).all (fun x =>
        let v := costB (fun n => Nat.testBit m n) 8 c x
        v == (8, 0) || v == (8, 1) || v == (8, 2) || v == (8, 3)
          || v == (8, 5)))) = true := by
  exact size3_F8_oracle_all_kernel

set_option maxRecDepth 100000 in
theorem size3_F9_empty_all :
    (exactList 3).all (fun c => (List.range 9).all (fun x =>
      let v := costB (fun _ => false) 9 c x
      v == (9, 0) || v == (9, 1) || v == (9, 2) || v == (9, 3)
        || v == (9, 5))) = true := by
  decide +kernel

theorem size3_F9_oracle_all :
    (List.range 512).all (fun m => (exactList 3).all (fun c =>
      (List.range 9).all (fun x =>
        let v := costB (fun n => Nat.testBit m n) 9 c x
        v == (9, 0) || v == (9, 1) || v == (9, 2) || v == (9, 3)
          || v == (9, 5)))) = true := by
  exact size3_F9_oracle_all_kernel

set_option maxRecDepth 100000 in
theorem size4_F16_empty_all :
    (exactList 4).all (fun c => (List.range 16).all (fun x =>
      let v := costB (fun _ => false) 16 c x
      v == (16, 0) || v == (16, 1) || v == (16, 2) || v == (16, 3)
        || v == (16, 4) || v == (16, 5) || v == (16, 6) || v == (16, 8)
        || v == (16, 9))) = true := by
  decide +kernel

/-- Pairing with zero preserves tmCost exactly (queries and
exhaustion), at every fuel/input/oracle. -/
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

/-- Junk padding: pair with zero `k` times; size grows by 2k,
tmCost unchanged. -/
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

/-- Partial attainability for size clocks (kernel): query counts
`q'` with `2q'+1 <= s`, same parity, are empty-attainable at
exact size `s` and any clock value >= 1, by pump + pair padding.
The remaining regime (large q' at small size, via prec pumps)
is the named open experiment in loop item1_13. -/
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

#print axioms size3_F8_empty_all
#print axioms size3_F8_oracle_all
#print axioms size3_F9_empty_all
#print axioms size3_F9_oracle_all
#print axioms size4_F16_empty_all
#print axioms tmCost_pair_zero
#print axioms padPair_tmCost
#print axioms attainable_sizeClock_small

/-! ## Task 2 (loop item1_14): clock-3 natural-spectrum completeness. -/

theorem mem_codesUpTo2_of_size_le {c : OCode} (h : codeSize c ≤ 2) :
    c ∈ codesUpTo 2 := by
  have hpos := codeSize_pos c
  have hmem := mem_codesUpTo_self c
  have hcases : codeSize c = 1 ∨ codeSize c = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1] at hmem
    have hsucc : codesBySize 2
        = codesBySize 1 ++ [codesExactSucc (codesBySize 1) 0] :=
      codesBySize_succ_eq (by norm_num)
    unfold codesUpTo at hmem ⊢
    rw [hsucc]
    simp only [List.flatten_append, List.mem_append]
    exact Or.inl hmem
  · rwa [h2] at hmem

/-- Clock-3 spectrum table: codes of size <= 2 at their determined
input `2 - size` (natural clock size+input+1 = 3). -/
def clock3Costs (O : Nat → Bool) : List Cost :=
  (codesUpTo 2).flatMap fun c =>
    if codeSize c ≤ 2 then [costB O 3 c (2 - codeSize c)] else []

/-- Completeness: every clock-3 cost is in the generated table
(via `mem_codesUpTo_self` completeness from item1_08). -/
theorem clock3_complete {c : OCode} {x : Nat}
    (h : codeSize c + x + 1 = 3) :
    tmCost (fun _ => false) 3 c x ∈ clock3Costs (fun _ => false) := by
  have hsize : codeSize c ≤ 2 := by omega
  have hx : 2 - codeSize c = x := by omega
  rw [← costB_eq_tmCost]
  unfold clock3Costs
  apply List.mem_flatMap.mpr
  refine ⟨c, mem_codesUpTo2_of_size_le hsize, ?_⟩
  simp only [hsize, if_true, hx]
  exact List.mem_singleton_self _

/-- The clock-3 gap is genuine over ALL codes (completeness above),
not only over the generated table. -/
theorem clock3_gap : (3, 2) ∉ clock3Costs (fun _ => false) := by
  decide

theorem clock3_witness_oracle :
    tmCost (fun n => Nat.testBit 1 n) 3 (.rfind' .query) 0 = (3, 2) := by
  rw [← costB_eq_tmCost]
  decide

def clockNat3 (p : OCode × Nat) : Nat := codeSize p.1 + p.2 + 1

def witness3Pair : OCode × Nat := (.rfind' .query, 0)

def qB3 : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (3, 2) then false else true

theorem qB3_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h3 : c ≠ (3, 2)) :
    qB3 c = true := by
  simp [qB3, h1, h3]

def algCostClock3 : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    if At witness3Pair == 2 then (3, 2)
    else tmCost (fun n => At (OCode.query, n) = 1) (clockNat3 p) p.1 p.2

/-- TOY evasion base at the NATURAL clock `size+input+1`, point
(3,2): the C1 gap made complete. Machine-computed costs. -/
def clock3EvasionBase : SchemaSlot where
  clockU := clockNat3
  clockB := clockNat3
  predU := fun _ => True
  predB := fun _ => True
  oracleCostU := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2
  oracleCostB := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2
  algCost := algCostClock3
  Qb := qB3
  f := (1, 0)
  tmU := fun _ _ => rfl
  tmB := fun _ _ => rfl
  universal := by
    intro p _
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockNat3 p) p.1 p.2
    show qB3 (tmCost (fun _ => false) (clockNat3 p) p.1 p.2) = true
    rw [hq]
    apply qB3_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [clockNat3] at h1
      have := codeSize_pos p.1
      omega
    · intro hcon
      have hclock : clockNat3 p = 3 := congrArg Prod.fst hcon
      have hq3 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 3 p.1 p.2 = (3, 2) := by
        have htmp := hq
        rw [hclock, hq3] at htmp
        exact htmp
      have hmem := clock3_complete (c := p.1) (x := p.2) hclock
      rw [hcost] at hmem
      exact clock3_gap hmem
  hf_notQ := by simp [qB3]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := ⟨witness3Pair, (.zero, 1), trivial, trivial,
    by simp [witness3Pair]⟩
  cost_nonconstant_subU := by
    refine ⟨(.zero, 1), (.query, 1), trivial, trivial, ?_⟩
    have h1 : clockNat3 (OCode.zero, 1) = 3 := rfl
    have h2 : clockNat3 (OCode.query, 1) = 3 := rfl
    show tmCost (fun _ => false) (clockNat3 (OCode.zero, 1)) OCode.zero 1
      ≠ tmCost (fun _ => false) (clockNat3 (OCode.query, 1)) OCode.query 1
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostClock3 (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostClock3
    have hcond : ((fun a => if O a then (1 : Int) else 0) witness3Pair == 2)
        = false := by
      cases hO : O witness3Pair <;> simp [hO]
    rw [if_neg (by simp [hcond] :
      ¬ ((fun a => if O a then (1 : Int) else 0) witness3Pair == 2) = true)]
    congr 2
    funext n
    cases hO : O (OCode.query, n) <;> simp [hO]

/-- TOY clock-3 evasion barrier at the natural clock. -/
def clock3EvasionBarrier : SchemaBarrier where
  toSchemaSlot := clock3EvasionBase
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, witness3Pair, trivial, ?_⟩
    show qB3 (tmCost (fun n => Nat.testBit 1 n) (clockNat3 witness3Pair)
      (.rfind' .query) 0) = false
    have h1 : clockNat3 witness3Pair = 3 := rfl
    rw [h1, clock3_witness_oracle]
    simp [qB3]
  breakAlg := by
    refine ⟨fun _ => 2, witness3Pair, trivial, ?_, ?_⟩
    · intro a ha
      rcases ha with h | h <;> norm_num at h
    · show qB3 (algCostClock3 (fun _ => 2) witness3Pair) = false
      simp [algCostClock3, qB3]
  boundedViolators := by
    refine ⟨6, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h3 : c = (3, 2)
      · subst h3; simp [bits, actions] at hc
      · exact qB3_true_of_ne h1 h3

theorem clock3_not_attainable : ¬ Attainable clock3EvasionBase := by
  intro hA
  obtain ⟨p', _hp', hcost⟩ := hA witness3Pair 2 trivial
  have huniv := clock3EvasionBase.universal p' trivial
  have hclock : clock3EvasionBase.clockB witness3Pair = 3 := rfl
  rw [hclock] at hcost
  rw [hcost] at huniv
  have huniv' : qB3 (3, 2) = true := huniv
  simp [qB3] at huniv'

#print axioms mem_codesUpTo2_of_size_le
#print axioms clock3_complete
#print axioms clock3_gap
#print axioms clock3_witness_oracle
#print axioms clock3EvasionBarrier
#print axioms clock3_not_attainable

/-! ## Loop item1_16: AEvalnQ (algebraic evaluator) and candidate N1.

`AEvalnQ` mirrors `OEvalnQ` (SlotIIAtom section 11) clause by
clause with an Int-valued oracle: the query clause returns the
Int answer clamped to {0,1,2} (1 if =1, 2 if =2, else 0), so
value-2 answers are visible downstream. Queries counted as in
OEvalnQ. -/

def AEvalnQ (At : Nat → Int) : Nat → OCode → Nat → Option (Nat × Nat)
  | 0, _ => fun _ => none
  | k + 1, .zero => fun n => do
    guard (n ≤ k)
    return (0, 0)
  | k + 1, .succ => fun n => do
    guard (n ≤ k)
    return (Nat.succ n, 0)
  | k + 1, .left => fun n => do
    guard (n ≤ k)
    return (n.unpair.1, 0)
  | k + 1, .right => fun n => do
    guard (n ≤ k)
    return (n.unpair.2, 0)
  | k + 1, .query => fun n => do
    guard (n ≤ k)
    return ((if At n = 1 then 1 else if At n = 2 then 2 else 0), 1)
  | k + 1, .pair cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx) ← AEvalnQ At (k + 1) cf n
    let (y, qy) ← AEvalnQ At (k + 1) cg n
    return (Nat.pair x y, qx + qy)
  | k + 1, .comp cf cg => fun n => do
    guard (n ≤ k)
    let (x, qx) ← AEvalnQ At (k + 1) cg n
    let (y, qy) ← AEvalnQ At (k + 1) cf x
    return (y, qx + qy)
  | k + 1, .prec cf cg => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m =>
      m.casesOn (AEvalnQ At (k + 1) cf a) fun y => do
        let (_base, qb) ← AEvalnQ At (k + 1) cf a
        let (i, qi) ← AEvalnQ At k (.prec cf cg) (Nat.pair a y)
        let (z, qz) ← AEvalnQ At (k + 1) cg (Nat.pair a (Nat.pair y i))
        return (z, qb + qi + qz)
  | k + 1, .rfind' cf => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m => do
      let (x, qx) ← AEvalnQ At (k + 1) cf (Nat.pair a m)
      if x = 0 then
        return (m, qx)
      else do
        let (res, qr) ← AEvalnQ At k (.rfind' cf) (Nat.pair a (m + 1))
        return (res, qx + qr)

/-- Bool-embedded algebraic access reproduces Boolean evaluation
(costA_bool at evaluator grade, by induction on fuel/code). -/
theorem AEvalnQ_bool_embed (O : Nat → Bool) :
    ∀ (k : Nat) (c : OCode) (x : Nat),
      AEvalnQ (fun n => if O n then (1 : Int) else 0) k c x
        = OEvalnQ O k c x := by
  intro k
  induction k with
  | zero => intro c x; simp [AEvalnQ, OEvalnQ]
  | succ k ihk =>
    intro c
    induction c with
    | zero => intro x; simp [AEvalnQ, OEvalnQ]
    | succ => intro x; simp [AEvalnQ, OEvalnQ]
    | left => intro x; simp [AEvalnQ, OEvalnQ]
    | right => intro x; simp [AEvalnQ, OEvalnQ]
    | query =>
      intro x
      cases hO : O x <;> simp [AEvalnQ, OEvalnQ, hO]
    | pair cf cg ihf ihg =>
      intro x
      simp only [AEvalnQ, OEvalnQ, ihf, ihg]
    | comp cf cg ihf ihg =>
      intro x
      simp only [AEvalnQ, OEvalnQ, ihf, ihg]
    | prec cf cg ihf ihg =>
      intro x
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      have hrec : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
            (.prec cf cg) (Nat.pair a m)
          = OEvalnQ O k (.prec cf cg) (Nat.pair a m) := ihk _ _
      cases hg : (guard (Nat.pair a m ≤ k) : Option Unit) with
      | none => simp [AEvalnQ, OEvalnQ, hg]
      | some _ =>
        cases hcf : AEvalnQ (fun n => if O n then (1 : Int) else 0)
            (k + 1) cf a with
        | none =>
          have h1 : OEvalnQ O (k + 1) cf a = none := by
            rw [← ihf a]; exact hcf
          simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
        | some p =>
          obtain ⟨base, qb⟩ := p
          have h1 : OEvalnQ O (k + 1) cf a = some (base, qb) := by
            rw [← ihf a]; exact hcf
          cases m with
          | zero => simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
          | succ m =>
            have hrec' : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                  (.prec cf cg) (Nat.pair a m)
                = OEvalnQ O k (.prec cf cg) (Nat.pair a m) := ihk _ _
            cases hprec : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                (.prec cf cg) (Nat.pair a m) with
            | none =>
              have h2 : OEvalnQ O k (.prec cf cg) (Nat.pair a m) = none := by
                rw [← hrec']; exact hprec
              simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hprec, h2]
            | some pp =>
              obtain ⟨i, qi⟩ := pp
              have h2 : OEvalnQ O k (.prec cf cg) (Nat.pair a m)
                  = some (i, qi) := by
                rw [← hrec']; exact hprec
              cases hcg : AEvalnQ (fun n => if O n then (1 : Int) else 0)
                  (k + 1) cg (Nat.pair a (Nat.pair m i)) with
              | none =>
                have h3 : OEvalnQ O (k + 1) cg (Nat.pair a (Nat.pair m i))
                    = none := by
                  rw [← ihg]; exact hcg
                simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hprec, h2, hcg, h3]
              | some p3 =>
                obtain ⟨z, qz⟩ := p3
                have h3 : OEvalnQ O (k + 1) cg (Nat.pair a (Nat.pair m i))
                    = some (z, qz) := by
                  rw [← ihg]; exact hcg
                simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hprec, h2, hcg, h3]
    | rfind' cf ihf =>
      intro x
      obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
        ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
      cases hg : (guard (Nat.pair a m ≤ k) : Option Unit) with
      | none => simp [AEvalnQ, OEvalnQ, hg]
      | some _ =>
        cases hcf : AEvalnQ (fun n => if O n then (1 : Int) else 0)
            (k + 1) cf (Nat.pair a m) with
        | none =>
          have h1 : OEvalnQ O (k + 1) cf (Nat.pair a m) = none := by
            rw [← ihf]; exact hcf
          simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
        | some p =>
          obtain ⟨y0, qx⟩ := p
          have h1 : OEvalnQ O (k + 1) cf (Nat.pair a m) = some (y0, qx) := by
            rw [← ihf]; exact hcf
          cases y0 with
          | zero => simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1]
          | succ y0 =>
            have hrec : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                  (.rfind' cf) (Nat.pair a (m + 1))
                = OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1)) := ihk _ _
            cases hrec' : AEvalnQ (fun n => if O n then (1 : Int) else 0) k
                (.rfind' cf) (Nat.pair a (m + 1)) with
            | none =>
              have h2 : OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1)) = none := by
                rw [← hrec]; exact hrec'
              simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hrec', h2]
            | some pp =>
              obtain ⟨res, qr⟩ := pp
              have h2 : OEvalnQ O k (.rfind' cf) (Nat.pair a (m + 1))
                  = some (res, qr) := by
                rw [← hrec]; exact hrec'
              simp [AEvalnQ, OEvalnQ, Nat.unpaired, Nat.unpair_pair, hg, hcf, h1, hrec', h2]

/-- Algebraic cost at natural clock, via AEvalnQ (tmCost shape). -/
def algCostNat (At : (OCode × Nat) → Int) (p : OCode × Nat) : Cost :=
  match AEvalnQ (fun n => At (OCode.query, n)) (clockNat3 p) p.1 p.2 with
  | some (_y, q) => (clockNat3 p, q)
  | none => (clockNat3 p, 0)

theorem algCostNat_bool (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostNat (fun a => if O a then (1 : Int) else 0) p
      = tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2 := by
  unfold algCostNat tmCost
  rw [AEvalnQ_bool_embed]
  rfl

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

/-- Empty-oracle spectrum at clock `b` (generated table). -/
def emptySpectrumAt (b : Nat) (O : Nat → Bool) : List Cost :=
  (codesUpTo (b - 1)).flatMap fun c =>
    if codeSize c ≤ b - 1 then [costB O b c (b - 1 - codeSize c)] else []

theorem emptySpectrumAt3_eq : emptySpectrumAt 3 (fun _ => false)
    = clock3Costs (fun _ => false) := rfl

/-- Every empty-oracle natural-clock cost lies in its spectrum
table (completeness at general clock, via mono). -/
theorem empty_mem_spectrum (p : OCode × Nat) :
    tmCost (fun _ => false) (clockNat3 p) p.1 p.2
      ∈ emptySpectrumAt (clockNat3 p) (fun _ => false) := by
  rw [← costB_eq_tmCost]
  unfold emptySpectrumAt
  apply List.mem_flatMap.mpr
  refine ⟨p.1, ?_, ?_⟩
  · apply mem_codesUpTo_mono (m := codeSize p.1)
      (n := clockNat3 p - 1) (by simp [clockNat3])
    exact mem_codesUpTo_self p.1
  · have hle : codeSize p.1 ≤ clockNat3 p - 1 := by
      simp [clockNat3]
    simp only [hle, if_true]
    have hx : clockNat3 p - 1 - codeSize p.1 = p.2 := by
      simp [clockNat3]
    rw [hx]
    exact List.mem_singleton_self _

/-- Candidate N1 property: empty-oracle attainability at the
cost's own clock (decidable finite-table predicate). -/
def qBAtt (c : Cost) : Bool :=
  decide (c ∈ emptySpectrumAt c.1 (fun _ => false))

theorem qBAtt_universal (p : OCode × Nat) :
    qBAtt (tmCost (fun _ => false) (clockNat3 p) p.1 p.2) = true := by
  unfold qBAtt
  rw [decide_eq_true_eq]
  obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockNat3 p) p.1 p.2
  have hf : (tmCost (fun _ => false) (clockNat3 p) p.1 p.2).1
      = clockNat3 p := by rw [hq]
  rw [hf]
  exact empty_mem_spectrum p

theorem qBAtt_clock3_notQ : qBAtt (3, 2) = false := by
  unfold qBAtt
  rw [decide_eq_false_iff_not]
  rw [emptySpectrumAt3_eq]
  exact clock3_gap

theorem qBAtt_one_zero : qBAtt (1, 0) = false := by
  decide

/-- N1 obstruction (kernel): attainability-Qb has infinitely many
violators (2,N) for every N, so boundedViolators FAILS. Clock-2
table contains only leaf costs with q<=1. -/
theorem qBAtt_not_bounded :
    ¬ ∃ N : Nat, ∀ c : Cost, N ≤ bits c + actions c → qBAtt c = true := by
  rintro ⟨N, hN⟩
  have h := hN (2, N + 2) (by simp [bits, actions]; omega)
  unfold qBAtt at h
  rw [decide_eq_true_eq] at h
  unfold emptySpectrumAt at h
  simp only [show (3 : Nat) - 1 = 2 from rfl] at h
  obtain ⟨c, hc, hcost⟩ := List.mem_flatMap.mp h
  by_cases hle : codeSize c ≤ 2 - 1
  · simp only [hle, if_true, List.mem_singleton] at hcost
    have hc1 : codeSize c = 1 := by
      have := codeSize_pos c; omega
    cases c with
    | zero =>
      simp [costB, evalB] at hcost
    | succ =>
      simp [costB, evalB] at hcost
    | left =>
      simp [costB, evalB] at hcost
    | right =>
      simp [costB, evalB] at hcost
    | query =>
      simp [costB, evalB] at hcost
    | pair cf cg =>
      simp [codeSize] at hc1
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | comp cf cg =>
      simp [codeSize] at hc1
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | prec cf cg =>
      simp [codeSize] at hc1
      have h1 := codeSize_pos cf
      have h2 := codeSize_pos cg
      omega
    | rfind' cf =>
      simp [codeSize] at hc1
      have h1 := codeSize_pos cf
      omega
  · simp [hle] at hcost

#print axioms AEvalnQ_bool_embed
#print axioms algCostNat_bool
#print axioms empty_mem_spectrum
#print axioms qBAtt_universal
#print axioms qBAtt_clock3_notQ
#print axioms qBAtt_not_bounded

/-! ## Loop item1_17: candidate N2 (finite false set, natural clock,
AEvalnQ algCost). All TM-mirrored fields in one instance. -/

def qBFin : Cost → Bool :=
  fun c => if c = (1, 0) ∨ c = (3, 2) then false else true

theorem qBFin_true_of_ne {c : Cost} (h1 : c ≠ (1, 0)) (h3 : c ≠ (3, 2)) :
    qBFin c = true := by
  simp [qBFin, h1, h3]

structure NatClockSlot17 where
  oracleCost : ((OCode × Nat) → Bool) → (OCode × Nat) → Cost
  algCost : ((OCode × Nat) → Int) → (OCode × Nat) → Cost
  Qb : Cost → Bool
  f : Cost
  tm_consistent : ∀ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    oracleCost O p
      = tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2
  universal : ∀ p, Qb (oracleCost (fun _ => false) p) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p = oracleCost O p

structure NatClockBarrier17 extends NatClockSlot17 where
  breakRel : ∃ (O : (OCode × Nat) → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- Algebraic oracle pattern for the breakAlg witness: value 2
exactly at the first query point (query,0), else 0. -/
def AtStar : (OCode × Nat) → Int :=
  fun a => if a = (OCode.query, 0) then 2 else 0

theorem AEvalnQ_atStar_witness :
    AEvalnQ (fun n => AtStar (OCode.query, n)) 3 (.rfind' .query) 0
      = some (1, 2) := by
  simp [AEvalnQ, AtStar]
  decide

theorem algCostNat_atStar_witness :
    algCostNat AtStar witness3Pair = (3, 2) := by
  unfold algCostNat
  have hclock : clockNat3 witness3Pair = 3 := rfl
  rw [hclock]
  simp [witness3Pair, AEvalnQ_atStar_witness]

/-- CANDIDATE-COMPLETE (variant): every TM-mirrored field
kernel-green in one instance at the natural clock.
SPEC-CHANGE vs simultaneous single-fuel (RUN 1617 caveat);
not a slot-(ii) filler claim. -/
def candidateN2 : NatClockBarrier17 where
  oracleCost := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (clockNat3 p) p.1 p.2
  algCost := algCostNat
  Qb := qBFin
  f := (1, 0)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    obtain ⟨q, hq⟩ := tmCost_mem (fun _ => false) (clockNat3 p) p.1 p.2
    show qBFin (tmCost (fun _ => false) (clockNat3 p) p.1 p.2) = true
    rw [hq]
    apply qBFin_true_of_ne
    · intro hcon
      have h1 := congrArg Prod.fst hcon
      simp [clockNat3] at h1
      have := codeSize_pos p.1
      omega
    · intro hcon
      have hclock : clockNat3 p = 3 := congrArg Prod.fst hcon
      have hq3 : q = 2 := congrArg Prod.snd hcon
      have hcost : tmCost (fun _ => false) 3 p.1 p.2 = (3, 2) := by
        have htmp := hq
        rw [hclock, hq3] at htmp
        exact htmp
      have hmem := clock3_complete (c := p.1) (x := p.2) hclock
      rw [hcost] at hmem
      exact clock3_gap hmem
  hf_notQ := by simp [qBFin]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨witness3Pair, (.zero, 1), by simp [witness3Pair]⟩
  cost_nonconstant := by
    refine ⟨(.zero, 1), (.query, 1), ?_⟩
    have h1 : clockNat3 (OCode.zero, 1) = 3 := rfl
    have h2 : clockNat3 (OCode.query, 1) = 3 := rfl
    show tmCost (fun _ => false) (clockNat3 (OCode.zero, 1)) OCode.zero 1
      ≠ tmCost (fun _ => false) (clockNat3 (OCode.query, 1)) OCode.query 1
    rw [h1, h2]
    simp [tmCost, OEvalnQ]
  costA_bool := by
    intro O p
    show algCostNat (fun a => if O a then (1 : Int) else 0) p = _
    exact algCostNat_bool O p
  breakRel := by
    refine ⟨fun a => Nat.testBit 1 a.2, witness3Pair, ?_⟩
    show qBFin (tmCost (fun n => Nat.testBit 1 n) (clockNat3 witness3Pair)
      (.rfind' .query) 0) = false
    have h1 : clockNat3 witness3Pair = 3 := rfl
    rw [h1, clock3_witness_oracle]
    simp [qBFin]
  breakAlg := by
    refine ⟨AtStar, witness3Pair, ?_, ?_⟩
    · intro a ha
      by_cases h : a = (OCode.query, 0)
      · subst h
        simp [AtStar] at ha
      · simp [AtStar, h]
    · show qBFin (algCostNat AtStar witness3Pair) = false
      rw [algCostNat_atStar_witness]
      simp [qBFin]
  boundedViolators := by
    refine ⟨6, ?_⟩
    intro c hc
    by_cases h1 : c = (1, 0)
    · subst h1; simp [bits, actions] at hc
    · by_cases h3 : c = (3, 2)
      · subst h3; simp [bits, actions] at hc
      · exact qBFin_true_of_ne h1 h3

#print axioms AEvalnQ_atStar_witness
#print axioms algCostNat_atStar_witness
#print axioms candidateN2

/-! ## Loop item1_18: secondary classes with evaluator algCost.
N3 size clock (AEvalnQ algCost, gap (4,4)); N4 consumed clock
(evalB2A Int-oracle evaluator, gap (4,16)). -/

def sizeWitnessPair : OCode × Nat := (.rfind' (.pair .query .query), 0)

theorem AEvalnQ_atStar_size4 :
    AEvalnQ (fun n => AtStar (OCode.query, n)) 4
        (.rfind' (.pair .query .query)) 0
      = some (1, 4) := by
  simp [AEvalnQ, AtStar]
  decide

def algCostSizeEv : ((OCode × Nat) → Int) → (OCode × Nat) → Cost :=
  fun At p =>
    match AEvalnQ (fun n => At (OCode.query, n)) (sizeClock p) p.1 p.2 with
    | some (_y, q) => (sizeClock p, q)
    | none => (sizeClock p, 0)

theorem algCostSizeEv_atStar :
    algCostSizeEv AtStar sizeWitnessPair = (4, 4) := by
  unfold algCostSizeEv
  have hclock : sizeClock sizeWitnessPair = 4 := rfl
  rw [hclock]
  simp [sizeWitnessPair, AEvalnQ_atStar_size4]

/-- CANDIDATE-COMPLETE (size-clock variant): sizeEvasionBarrier
fields with AEvalnQ evaluator algCost replacing the override. -/
def candidateN3 : SchemaBarrier where
  clockU := sizeClock
  clockB := sizeClock
  predU := fun _ => True
  predB := fun _ => True
  oracleCostU := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (sizeClock p) p.1 p.2
  oracleCostB := fun O p =>
    tmCost (fun n => O (OCode.query, n)) (sizeClock p) p.1 p.2
  algCost := algCostSizeEv
  Qb := sizeQb
  f := (0, 1)
  tmU := fun _ _ => rfl
  tmB := fun _ _ => rfl
  universal := sizeEvasionBase.universal
  hf_notQ := by simp [sizeQb]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_subU := sizeEvasionBase.two_subU
  cost_nonconstant_subU := sizeEvasionBase.cost_nonconstant_subU
  costA_bool := by
    intro O p
    show algCostSizeEv (fun a => if O a then (1 : Int) else 0) p = _
    unfold algCostSizeEv tmCost
    rw [AEvalnQ_bool_embed]
    rfl
  breakRel := sizeEvasionBarrier.breakRel
  breakAlg := by
    refine ⟨AtStar, sizeWitnessPair, trivial, ?_, ?_⟩
    · intro a ha
      by_cases h : a = (OCode.query, 0)
      · subst h
        simp [AtStar] at ha
      · simp [AtStar, h]
    · show sizeQb (algCostSizeEv AtStar sizeWitnessPair) = false
      rw [algCostSizeEv_atStar]
      simp [sizeQb]
  boundedViolators := sizeEvasionBarrier.boundedViolators

/-! ### evalB2A: Int-oracle consumed evaluator (loop item1_18). -/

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

theorem evalB2A_bool_embed (O : Nat → Bool) :
    ∀ (B F : Nat) (c : OCode) (x : Nat),
      evalB2A (fun n => if O n then (1 : Int) else 0) B F c x
        = evalB2 O B F c x := by
  intro B
  induction B with
  | zero => intro F c x; simp [evalB2A, evalB2]
  | succ B ih =>
    intro F c x
    cases F with
    | zero => simp [evalB2A, evalB2]
    | succ F =>
      cases c with
      | zero => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | succ => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | left => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | right => by_cases hx : x ≤ F <;> simp [evalB2A, evalB2, hx]
      | query =>
        by_cases hx : x ≤ F
        · cases hO : O x <;> simp [evalB2A, evalB2, hx, hO]
        · simp [evalB2A, evalB2, hx]
      | pair cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cf x with
          | none =>
            have h1' : evalB2 O B (F + 1) cf x = none := by
              rw [← ih (F + 1) cf x]; exact h1
            simp [evalB2A, evalB2, hx, h1, h1']
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            have h1' : evalB2 O B (F + 1) cf x = some (y1, q1, c1) := by
              rw [← ih (F + 1) cf x]; exact h1
            cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cg x with
            | none =>
              have h2' : evalB2 O B (F + 1) cg x = none := by
                rw [← ih (F + 1) cg x]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              have h2' : evalB2 O B (F + 1) cg x = some (y2, q2, c2) := by
                rw [← ih (F + 1) cg x]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
        · simp [evalB2A, evalB2, hx]
      | comp cf cg =>
        by_cases hx : x ≤ F
        · cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cg x with
          | none =>
            have h1' : evalB2 O B (F + 1) cg x = none := by
              rw [← ih (F + 1) cg x]; exact h1
            simp [evalB2A, evalB2, hx, h1, h1']
          | some r1 =>
            obtain ⟨y1, q1, c1⟩ := r1
            have h1' : evalB2 O B (F + 1) cg x = some (y1, q1, c1) := by
              rw [← ih (F + 1) cg x]; exact h1
            cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cf y1 with
            | none =>
              have h2' : evalB2 O B (F + 1) cf y1 = none := by
                rw [← ih (F + 1) cf y1]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
            | some r2 =>
              obtain ⟨y2, q2, c2⟩ := r2
              have h2' : evalB2 O B (F + 1) cf y1 = some (y2, q2, c2) := by
                rw [← ih (F + 1) cf y1]; exact h2
              simp [evalB2A, evalB2, hx, h1, h1', h2, h2']
        · simp [evalB2A, evalB2, hx]
      | prec cf cg =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases m with
          | zero =>
            simp only [evalB2A, evalB2, hx, guard_true, Nat.unpaired,
              Nat.unpair_pair]
            exact ih (F + 1) cf a
          | succ n =>
            cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1) cf a with
            | none =>
              have h1' : evalB2 O B (F + 1) cf a = none := by
                rw [← ih (F + 1) cf a]; exact h1
              simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1']
            | some r1 =>
              obtain ⟨_b, qb, cb⟩ := r1
              have h1' : evalB2 O B (F + 1) cf a = some (_b, qb, cb) := by
                rw [← ih (F + 1) cf a]; exact h1
              cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B F
                  (.prec cf cg) (Nat.pair a n) with
              | none =>
                have h2' : evalB2 O B F (.prec cf cg) (Nat.pair a n) = none := by
                  rw [← ih F (.prec cf cg) (Nat.pair a n)]; exact h2
                simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2']
              | some r2 =>
                obtain ⟨i, qi, ci⟩ := r2
                have h2' : evalB2 O B F (.prec cf cg) (Nat.pair a n)
                    = some (i, qi, ci) := by
                  rw [← ih F (.prec cf cg) (Nat.pair a n)]; exact h2
                cases h3 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1)
                    cg (Nat.pair a (Nat.pair n i)) with
                | none =>
                  have h3' : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i))
                      = none := by
                    rw [← ih (F + 1) cg (Nat.pair a (Nat.pair n i))]; exact h3
                  simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', h3, h3']
                | some r3 =>
                  obtain ⟨z, qz, cz⟩ := r3
                  have h3' : evalB2 O B (F + 1) cg (Nat.pair a (Nat.pair n i))
                      = some (z, qz, cz) := by
                    rw [← ih (F + 1) cg (Nat.pair a (Nat.pair n i))]; exact h3
                  simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', h3, h3']
        · simp [evalB2A, evalB2, hx]
      | rfind' cf =>
        by_cases hx : x ≤ F
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          cases h1 : evalB2A (fun n => if O n then (1 : Int) else 0) B (F + 1)
              cf (Nat.pair a m) with
          | none =>
            have h1' : evalB2 O B (F + 1) cf (Nat.pair a m) = none := by
              rw [← ih (F + 1) cf (Nat.pair a m)]; exact h1
            simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1']
          | some r1 =>
            obtain ⟨y0, qx, cx⟩ := r1
            have h1' : evalB2 O B (F + 1) cf (Nat.pair a m) = some (y0, qx, cx) := by
              rw [← ih (F + 1) cf (Nat.pair a m)]; exact h1
            by_cases hy : y0 = 0
            · simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', hy]
            · cases h2 : evalB2A (fun n => if O n then (1 : Int) else 0) B F
                  (.rfind' cf) (Nat.pair a (m + 1)) with
              | none =>
                have h2' : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
                    = none := by
                  rw [← ih F (.rfind' cf) (Nat.pair a (m + 1))]; exact h2
                simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', hy]
              | some r2 =>
                obtain ⟨res, qr, cr⟩ := r2
                have h2' : evalB2 O B F (.rfind' cf) (Nat.pair a (m + 1))
                    = some (res, qr, cr) := by
                  rw [← ih F (.rfind' cf) (Nat.pair a (m + 1))]; exact h2
                simp [evalB2A, evalB2, Nat.unpaired, Nat.unpair_pair, hx, h1, h1', h2, h2', hy]
        · simp [evalB2A, evalB2, hx]

/-- Consumed-clock algebraic cost via evalB2A. -/
def algCostCons (At : (OCode × Nat) → Int) (p : OCode × Nat) : Cost :=
  (clockFun p,
    match evalB2A (fun n => At (OCode.query, n)) (budgetOf p) (fuelOf p)
        p.1 p.2 with
    | some (_, q, _) => q
    | none => 0)

theorem algCostCons_bool (O : (OCode × Nat) → Bool) (p : OCode × Nat) :
    algCostCons (fun a => if O a then (1 : Int) else 0) p
      = costFun (fun n => O (OCode.query, n)) p := by
  unfold algCostCons costFun clockFun
  rw [evalB2A_bool_embed]

def qBCons : Cost → Bool :=
  fun c => if c = (0, 1) ∨ c = (4, 16) then false else true

theorem qBCons_true_of_ne {c : Cost} (h1 : c ≠ (0, 1)) (h4 : c ≠ (4, 16)) :
    qBCons c = true := by
  simp [qBCons, h1, h4]

/-- Algebraic pattern attaining 16 loop queries: value 2 below 15. -/
def AtLoop : (OCode × Nat) → Int :=
  fun a => if a.2 < 15 then 2 else 0

set_option maxRecDepth 100000 in
theorem evalB2A_atLoop :
    ∃ cz, evalB2A (fun n => AtLoop (OCode.query, n)) (budgetOf loopPair)
        (fuelOf loopPair) loopCode 0 = some (15, 16, cz) := by
  simp only [evalB2A, AtLoop, loopPair, loopCode, fuelOf, budgetOf, codeSize]
  refine ⟨64, ?_⟩
  simp [evalB2A, AtLoop, loopPair, loopCode, fuelOf, budgetOf, codeSize]
  decide

theorem algCostCons_atLoop : algCostCons AtLoop loopPair = (4, 16) := by
  unfold algCostCons
  rw [loopClock]
  obtain ⟨cz, hcz⟩ := evalB2A_atLoop
  simp [loopPair] at hcz ⊢
  rw [hcz]

structure ConsumedSlot18 where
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
  two_codes : ∃ p q : OCode × Nat, p ≠ q
  cost_nonconstant : ∃ p q : OCode × Nat,
    oracleCost (fun _ => false) p ≠ oracleCost (fun _ => false) q
  costA_bool : ∀ (O : (OCode × Nat) → Bool) p,
    algCost (fun a => if O a then (1 : Int) else 0) p
      = oracleCost (fun n => O (OCode.query, n)) p

structure ConsumedBarrier18 extends ConsumedSlot18 where
  breakRel : ∃ (O : Nat → Bool) (p : OCode × Nat),
    Qb (oracleCost O p) = false
  breakAlg : ∃ (Atild : (OCode × Nat) → Int) (p : OCode × Nat),
    (∀ a, Atild a = 0 ∨ Atild a = 1 → Atild a = 0)
      ∧ Qb (algCost Atild p) = false
  boundedViolators : ∃ N : Nat, ∀ c : Cost,
    N ≤ bits c + actions c → Qb c = true

/-- CANDIDATE-COMPLETE (consumed-clock variant): loop11 gap with
evaluator-defined algCost (evalB2A), all fields kernel-green. -/
def candidateN4 : ConsumedBarrier18 where
  oracleCost := costFun
  algCost := algCostCons
  Qb := qBCons
  f := (0, 1)
  tm_consistent := fun _ _ => rfl
  universal := by
    intro p
    show qBCons (costFun (fun _ => false) p) = true
    exact qBCons_true_of_ne costFun_empty_ne.2 costFun_empty_ne.1
  hf_notQ := by simp [qBCons]
  hf_cheap := by simp [bits, actions]
  hf_nonzero := by simp
  two_codes := ⟨loopPair, (.zero, 0), by simp [loopPair, loopCode]⟩
  cost_nonconstant := by
    refine ⟨loopPair, (.zero, 0), ?_⟩
    have h1 : clockFun loopPair = 4 := loopClock
    have h2 : clockFun (OCode.zero, 0) = 1 := by
      simp [clockFun, budgetOf, fuelOf, codeSize, evalB2]
    show costFun (fun _ => false) loopPair
      ≠ costFun (fun _ => false) (OCode.zero, 0)
    intro hcon
    have hf := congrArg Prod.fst hcon
    simp [costFun, h1, h2] at hf
  costA_bool := by
    intro O p
    show algCostCons (fun a => if O a then (1 : Int) else 0) p = _
    exact algCostCons_bool O p
  breakRel := by
    refine ⟨fun n => decide (n < 15), loopPair, ?_⟩
    show qBCons (costFun (fun n => decide (n < 15)) loopPair) = false
    rw [loop_oracle_cost]
    simp [qBCons]
  breakAlg := by
    refine ⟨AtLoop, loopPair, ?_, ?_⟩
    · intro a ha
      by_cases h : a.2 < 15
      · simp [AtLoop, h] at ha
      · simp [AtLoop, h]
    · show qBCons (algCostCons AtLoop loopPair) = false
      rw [algCostCons_atLoop]
      simp [qBCons]
  boundedViolators := by
    refine ⟨21, ?_⟩
    intro c hc
    by_cases h1 : c = (0, 1)
    · subst h1; simp [bits, actions] at hc
    · by_cases h4 : c = (4, 16)
      · subst h4; simp [bits, actions] at hc
      · exact qBCons_true_of_ne h1 h4

#print axioms AEvalnQ_atStar_size4
#print axioms candidateN3
#print axioms evalB2A_bool_embed
#print axioms algCostCons_bool
#print axioms evalB2A_atLoop
#print axioms candidateN4

#print axioms pset_sound
#print axioms pset_subset_F8
#print axioms oracle_spec3_mem
#print axioms size3_F8_oracle_all_kernel
#print axioms size3_F9_oracle_all_kernel

end CandidateAttainShadow
