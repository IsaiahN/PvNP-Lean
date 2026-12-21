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

/-- Kernel spectrum fact at size 4, clock = size: no size-4 code
at input < 4 attains (4,4) at the empty oracle.

PROOF NOTE: kernel `decide` over the generated table fails to
reduce (stuck on beta-redex code terms from generation; observed
for whole-list and per-component chunk statements in this loop).
The check is therefore done by `native_decide` (compiled
evaluation): this theorem, and everything depending on it,
carries the `Lean.ofReduceBool` axiom, disclosed in the loop
record item1_08 and visible in `#print axioms` below. It is NOT
kernel decide. -/
theorem size4_all_ok :
    (exactList 4).all (fun c =>
      [0, 1, 2, 3].all (fun x => costB (fun _ => false) 4 c x != (4, 4)))
      = true := by
  native_decide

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

end CandidateAttainShadow
