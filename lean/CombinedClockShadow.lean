import SlotIIAtom

/-!
# Combined clocks shadow: spectra and padding derivations for
kappa(code, input) clocks (design/shadow only)

Question: for combined clocks depending on both code size and
input (squared / product / asymmetric linear), do empty-oracle
and oracle spectra coincide above an explicit bound (pump
padding saturates), or do gap points persist at arbitrarily
large clock values (obstruction to bounded-violator Qb)?

Machinery (codeSize, pumpCode, evalB/costB, generated code table
with completeness, pair-with-zero padding) is replayed from
CandidateAttainShadow.lean (item1_08/13/14) with attribution;
monotonicity of `codesUpTo` follows the SaturationShadow proof.
This file must stand alone against SlotIIAtom. No filler
existence is claimed, no P vs NP claim, no circuit lower bound.

DISCLOSED native chunks: the spectrum tables `sq1K9_table`
(fuel 9 over sizes ≤ 2; kernel decide stuck on an `rfind'` term),
`sq1K16_table`, `sq1K25_table`, `sq1K36_table`, `sq1K49_table`,
`prodK4_table`,
`prodK5_table`, `lins2xK4_table`, `lin2sxK4_table`, and the
oracle witness `sq1K49_oracle` are
`native_decide` (compiled evaluation, axiom
`Lean.ofReduceBool`); kernel `decide` over generated tables at
these sizes failed to reduce (item1_08 record). Every other
theorem in this file is kernel standard trio (propext,
Classical.choice, Quot.sound). See `#print axioms` at the end
of the file.
-/

namespace CombinedClockShadow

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

/-! ## Combined clocks on (code, input): definitions and pump derivations

Clock vocabulary (pattern from SaturationShadow, copied here):
`EmptyAttainsAt` / `OracleAttainsAt` at a clock value `K`, and
breaking-grade attainability for the clock. The five combined
clocks tested this loop (all five; `size+input+1` itself is the
item1_14 basepoint, replayed only as the K=9 comparison point):

- `clockSq1`: `(size + input + 1)^2` (basepoint clock squared)
- `clockSq0`: `(size + input)^2` (shifted square)
- `clockProd`: `size * (input + 1)` (multiplicative)
- `clockLinS2X`: `size + 2 * input` (input-expensive linear)
- `clockLin2SX`: `2 * size + input` (code-expensive linear)

Pump derivations below are kernel (standard trio): `pumpCode q'`
at a suitable input, with size `2q'+1`, attains `q'` at EVERY fuel
above the input (`pump_tmCost_any`), so for each combined clock the
only question is solving `kappa(2q'+1, x) = K` with `x < K`. -/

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

/-- `size*(input+1)` pump range: if `2q'+1` divides `K` (and
`K ≥ 1`), the pump at that exact size and input `K/(2q'+1) - 1`
empty-attains `q'` at clock value `K`. -/
theorem prod_pump_range (K q' : Nat) (hK : 1 ≤ K) (hd : (2 * q' + 1) ∣ K) :
    EmptyAttainsAt clockProd K q' := by
  obtain ⟨t, ht⟩ := hd
  have ht1 : 1 ≤ t := by
    by_contra hcon
    push_neg at hcon
    interval_cases t
    simp at ht
    omega
  refine ⟨pumpCode q', t - 1, ?_, ?_⟩
  · show codeSize (pumpCode q') * ((t - 1) + 1) = K
    rw [codeSize_pumpCode, Nat.sub_add_cancel ht1]
    exact ht.symm
  · refine empty_pump_at _ _ _ hK ?_
    rw [ht]
    have hle : t ≤ (2 * q' + 1) * t :=
      Nat.le_mul_of_pos_left t (by omega)
    omega

/-- `size*(input+1)` pump range at odd `K` (in particular prime
`K`): pad the pump to size exactly `K` at input `0`; every `q'`
with `2q'+1 ≤ K` is empty-attained. -/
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

/-- `size + 2*input` pump range: every `q'` at every clock value
`K = 2q'+1+2t` (parity of `2q'+1`). -/
theorem lins2x_pump_range (q' t : Nat) :
    EmptyAttainsAt clockLinS2X (2 * q' + 1 + 2 * t) q' := by
  refine ⟨pumpCode q', t, ?_, ?_⟩
  · show codeSize (pumpCode q') + 2 * t = 2 * q' + 1 + 2 * t
    rw [codeSize_pumpCode]
  · exact empty_pump_at _ _ _ (by omega) (by omega)

/-- `2*size + input` pump range: every `q'` at every clock value
`K = 4q'+2+t` (no parity constraint; input absorbs slack). -/
theorem lin2sx_pump_range (q' t : Nat) :
    EmptyAttainsAt clockLin2SX (4 * q' + 2 + t) q' := by
  refine ⟨pumpCode q', t, ?_, ?_⟩
  · show 2 * codeSize (pumpCode q') + t = 4 * q' + 2 + t
    rw [codeSize_pumpCode]
    ring
  · exact empty_pump_at _ _ _ (by omega) (by omega)

/-- Pair-of-queries attains `2` at any fuel above the input, any
oracle (kernel). Padded by `padPair` it attains `2` at every odd
size `≥ 3`. -/
theorem tmCost_pair_query_query (O : Nat → Bool) (k x : Nat) (hx : x ≤ k) :
    tmCost O (k + 1) (.pair .query .query) x = (k + 1, 2) := by
  simp [tmCost, OEvalnQ, hx]



/-! ## Small-clock spectra: gap points per combined clock

Completeness pattern (item1_14): a clock value `K` bounds
`codeSize c`, so `c ∈ codesUpTo (bound)` by `mem_codesUpTo_self`
plus monotonicity `mem_codesUpTo_mono`, and the input is determined
by the clock equation. Empty-spectrum tables over `codesUpTo n`
are checked by kernel `decide` where it reduces (`sq0K4_table`,
10 codes, as in item1_14) and by DISCLOSED `native_decide`
elsewhere (kernel decide over generated tables at these sizes /
fuels failed to reduce in item1_08/13 and this loop; the native
theorems carry the `Lean.ofReduceBool` axiom, visible in
`#print axioms` at the end of this file).
Oracle witnesses are kernel `decide` on single small codes.
Masks are `Nat.testBit m`: mask `1` is the delta-at-0 oracle
(true exactly at `0`); mask `18` is true exactly at `{1, 4}`. -/

/-- Generic `clockSq1` completeness lift from a generated table. -/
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

/-! ### `clockSq1` gaps at K = 9, 16, 25, 36 (q = 2, 3, 4, 7) -/

/-- DISCLOSED native chunk: kernel `decide` at fuel 9 over the
size≤2 table stuck on an `rfind'` code term (observed this loop);
compiled evaluation excludes `(9,2)`. -/
theorem sq1K9_table :
    (codesUpTo 2).all (fun c =>
      costB (fun _ => false) 9 c (2 - codeSize c) != (9, 2)) = true := by
  native_decide

theorem sq1K9_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 9) :
    tmCost (fun _ => false) 9 c x ≠ (9, 2) :=
  sq1_empty_ne_of_table (k := 3) (by norm_num) sq1K9_table h

theorem sq1K9_oracle :
    tmCost (fun n => Nat.testBit 1 n) 9 (.rfind' .query) 0 = (9, 2) := by
  rw [← costB_eq_tmCost]
  decide

theorem sq1K9_oracleAttains : OracleAttainsAt clockSq1 9 2 :=
  ⟨.rfind' .query, 0, fun n => Nat.testBit 1 n, by decide, sq1K9_oracle⟩

/-- DISCLOSED native chunk: empty spectrum at `clockSq1` K=16
(representations sizes ≤ 3) excludes `(16,3)`. -/
theorem sq1K16_table :
    (codesUpTo 3).all (fun c =>
      costB (fun _ => false) 16 c (3 - codeSize c) != (16, 3)) = true := by
  native_decide

theorem sq1K16_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 16) :
    tmCost (fun _ => false) 16 c x ≠ (16, 3) :=
  sq1_empty_ne_of_table (k := 4) (by norm_num) sq1K16_table h

/-- Mask 18 (true at `{1,4}`): `rfind' query` at input `1` queries
`pair(0,1)=1`, `pair(0,2)=4` (true, continue), `pair(0,3)=9`
(false, stop): 3 queries. Kernel decide. -/
theorem sq1K16_oracle :
    tmCost (fun n => Nat.testBit 18 n) 16 (.rfind' .query) 1 = (16, 3) := by
  rw [← costB_eq_tmCost]
  decide +kernel

theorem sq1K16_oracleAttains : OracleAttainsAt clockSq1 16 3 :=
  ⟨.rfind' .query, 1, fun n => Nat.testBit 18 n, by decide, sq1K16_oracle⟩

/-- DISCLOSED native chunk: empty spectrum at `clockSq1` K=25
(sizes ≤ 4) excludes `(25,4)`. -/
theorem sq1K25_table :
    (codesUpTo 4).all (fun c =>
      costB (fun _ => false) 25 c (4 - codeSize c) != (25, 4)) = true := by
  native_decide

theorem sq1K25_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 25) :
    tmCost (fun _ => false) 25 c x ≠ (25, 4) :=
  sq1_empty_ne_of_table (k := 5) (by norm_num) sq1K25_table h

/-- Delta-at-0 oracle: `rfind' (prec query query)` (size 4) at
input `0`, fuel 25: first `prec` round answers 1 (continue),
second answers 0 (stop): 4 queries. Kernel decide. -/
theorem sq1K25_oracle :
    tmCost (fun n => Nat.testBit 1 n) 25
      (.rfind' (.prec .query .query)) 0 = (25, 4) := by
  rw [← costB_eq_tmCost]
  decide

theorem sq1K25_oracleAttains : OracleAttainsAt clockSq1 25 4 :=
  ⟨.rfind' (.prec .query .query), 0, fun n => Nat.testBit 1 n,
    by decide, sq1K25_oracle⟩

/-- DISCLOSED native chunk: empty spectrum at `clockSq1` K=36
(sizes ≤ 5) excludes `(36,7)`. -/
theorem sq1K36_table :
    (codesUpTo 5).all (fun c =>
      costB (fun _ => false) 36 c (5 - codeSize c) != (36, 7)) = true := by
  native_decide

theorem sq1K36_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 36) :
    tmCost (fun _ => false) 36 c x ≠ (36, 7) :=
  sq1_empty_ne_of_table (k := 6) (by norm_num) sq1K36_table h

/-- Delta-at-0 oracle: `rfind' (prec (rfind' query) query)`
(size 5) at input `0`, fuel 36: 7 queries (kernel decide). -/
theorem sq1K36_oracle :
    tmCost (fun n => Nat.testBit 1 n) 36
      (.rfind' (.prec (.rfind' .query) .query)) 0 = (36, 7) := by
  rw [← costB_eq_tmCost]
  decide

theorem sq1K36_oracleAttains : OracleAttainsAt clockSq1 36 7 :=
  ⟨.rfind' (.prec (.rfind' .query) .query), 0,
    fun n => Nat.testBit 1 n, by decide, sq1K36_oracle⟩

/-- DISCLOSED native chunk: empty spectrum at `clockSq1` K=49
(sizes ≤ 6) excludes `(49,7)`. -/
theorem sq1K49_table :
    (codesUpTo 6).all (fun c =>
      costB (fun _ => false) 49 c (6 - codeSize c) != (49, 7)) = true := by
  native_decide

theorem sq1K49_empty_ne {c : OCode} {x : Nat} (h : clockSq1 (c, x) = 49) :
    tmCost (fun _ => false) 49 c x ≠ (49, 7) :=
  sq1_empty_ne_of_table (k := 7) (by norm_num) sq1K49_table h

/-- Delta-at-4 oracle (mask 16, true exactly at `4`):
`rfind' (comp right (rfind' query))` (size 5) at input `1`,
fuel 49: 7 queries. Witness found by subset-mask search over
square query values this loop (python replica); DISCLOSED
`native_decide` check here (kernel decide stuck on the `evalB`
prec/rfind' recursion at fuel 49, observed this loop). -/
theorem sq1K49_oracle :
    tmCost (fun n => Nat.testBit 16 n)
      49 (.rfind' (.comp .right (.rfind' .query))) 1 = (49, 7) := by
  native_decide

theorem sq1K49_oracleAttains : OracleAttainsAt clockSq1 49 7 :=
  ⟨.rfind' (.comp .right (.rfind' .query)), 1,
    fun n => Nat.testBit 16 n,
    by decide, sq1K49_oracle⟩

theorem clockSq1_not_attainable : ¬ AttainableBreakingClock clockSq1 := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 9 2 sq1K9_oracleAttains
  exact sq1K9_empty_ne hκ hcost

/-! ### `clockSq0` gap at K = 4 (q = 2) -/

theorem sq0K4_table :
    (codesUpTo 2).all (fun c =>
      costB (fun _ => false) 4 c (2 - codeSize c) != (4, 2)) = true := by
  decide

theorem sq0K4_empty_ne {c : OCode} {x : Nat} (h : clockSq0 (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 2) :=
  sq0_empty_ne_of_table (k := 2) (by norm_num) sq0K4_table h

theorem sq0K4_oracle :
    tmCost (fun n => Nat.testBit 1 n) 4 (.rfind' .query) 0 = (4, 2) := by
  rw [← costB_eq_tmCost]
  decide

theorem sq0K4_oracleAttains : OracleAttainsAt clockSq0 4 2 :=
  ⟨.rfind' .query, 0, fun n => Nat.testBit 1 n, by decide, sq0K4_oracle⟩

theorem clockSq0_not_attainable : ¬ AttainableBreakingClock clockSq0 := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 4 2 sq0K4_oracleAttains
  exact sq0K4_empty_ne hκ hcost

/-! ### `clockProd` gaps at K = 4 (q = 4) and K = 5 (q = 4) -/

theorem prod_cases4 {s x : Nat} (h : s * (x + 1) = 4) :
    (s = 1 ∧ x = 3) ∨ (s = 2 ∧ x = 1) ∨ (s = 4 ∧ x = 0) := by
  have hsle : s ≤ 4 := Nat.le_of_dvd (by norm_num) ⟨x + 1, h.symm⟩
  interval_cases s <;> omega

theorem prod_cases5 {s x : Nat} (h : s * (x + 1) = 5) :
    (s = 1 ∧ x = 4) ∨ (s = 5 ∧ x = 0) := by
  have hsle : s ≤ 5 := Nat.le_of_dvd (by norm_num) ⟨x + 1, h.symm⟩
  interval_cases s <;> omega

/-- DISCLOSED native chunk: `clockProd` K=4 empty spectrum
(representations `(1,3),(2,1),(4,0)`) excludes `(4,4)`. -/
theorem prodK4_table :
    (codesUpTo 4).all (fun c =>
      if codeSize c = 1 ∨ codeSize c = 2 ∨ codeSize c = 4 then
        costB (fun _ => false) 4 c
          (if codeSize c = 1 then 3 else if codeSize c = 2 then 1 else 0)
          != (4, 4)
      else true) = true := by
  native_decide

theorem prodK4_empty_ne {c : OCode} {x : Nat} (h : clockProd (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 4) := by
  have hcases := prod_cases4 (s := codeSize c) (x := x) h
  have hmem : c ∈ codesUpTo 4 :=
    mem_codesUpTo_mono (by omega : codeSize c ≤ 4) c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp prodK4_table c hmem
  intro hh
  have hcost : costB (fun _ => false) 4 c x = (4, 4) := by
    rw [costB_eq_tmCost]; exact hh
  rcases hcases with ⟨hs, hx⟩ | ⟨hs, hx⟩ | ⟨hs, hx⟩ <;> subst hx <;>
    simp [hs] at hallc <;> rw [hcost] at hallc <;> simp at hallc

/-- Delta-at-0 oracle: `rfind' (pair query query)` (size 4) at
input `0`, fuel 4: 4 queries. Kernel decide. -/
theorem prodK4_oracle :
    tmCost (fun n => Nat.testBit 1 n) 4
      (.rfind' (.pair .query .query)) 0 = (4, 4) := by
  rw [← costB_eq_tmCost]
  decide

theorem prodK4_oracleAttains : OracleAttainsAt clockProd 4 4 :=
  ⟨.rfind' (.pair .query .query), 0, fun n => Nat.testBit 1 n,
    by decide, prodK4_oracle⟩

/-- DISCLOSED native chunk: `clockProd` K=5 empty spectrum
(representations `(1,4),(5,0)`) excludes `(5,4)`. -/
theorem prodK5_table :
    (codesUpTo 5).all (fun c =>
      if codeSize c = 1 ∨ codeSize c = 5 then
        costB (fun _ => false) 5 c (if codeSize c = 1 then 4 else 0)
          != (5, 4)
      else true) = true := by
  native_decide

theorem prodK5_empty_ne {c : OCode} {x : Nat} (h : clockProd (c, x) = 5) :
    tmCost (fun _ => false) 5 c x ≠ (5, 4) := by
  have hcases := prod_cases5 (s := codeSize c) (x := x) h
  have hmem : c ∈ codesUpTo 5 :=
    mem_codesUpTo_mono (by omega : codeSize c ≤ 5) c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp prodK5_table c hmem
  intro hh
  have hcost : costB (fun _ => false) 5 c x = (5, 4) := by
    rw [costB_eq_tmCost]; exact hh
  rcases hcases with ⟨hs, hx⟩ | ⟨hs, hx⟩ <;> subst hx <;>
    simp [hs] at hallc <;> rw [hcost] at hallc <;> simp at hallc

/-- Delta-at-0 oracle: `pair (rfind' query) (rfind' query)`
(size 5) at input `0`, fuel 5: 2+2 queries. Kernel decide. -/
theorem prodK5_oracle :
    tmCost (fun n => Nat.testBit 1 n) 5
      (.pair (.rfind' .query) (.rfind' .query)) 0 = (5, 4) := by
  rw [← costB_eq_tmCost]
  decide

theorem prodK5_oracleAttains : OracleAttainsAt clockProd 5 4 :=
  ⟨.pair (.rfind' .query) (.rfind' .query), 0,
    fun n => Nat.testBit 1 n, by decide, prodK5_oracle⟩

theorem clockProd_not_attainable : ¬ AttainableBreakingClock clockProd := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 4 4 prodK4_oracleAttains
  exact prodK4_empty_ne hκ hcost

/-! ### `clockLinS2X` gap at K = 4 (q = 4) -/

theorem lins2x_cases4 {s x : Nat} (h : s + 2 * x = 4) (hs : 1 ≤ s) :
    (s = 2 ∧ x = 1) ∨ (s = 4 ∧ x = 0) := by
  have hsle : s ≤ 4 := by omega
  interval_cases s <;> omega

/-- DISCLOSED native chunk: `clockLinS2X` K=4 empty spectrum
(representations `(2,1),(4,0)`) excludes `(4,4)`. -/
theorem lins2xK4_table :
    (codesUpTo 4).all (fun c =>
      if codeSize c = 2 ∨ codeSize c = 4 then
        costB (fun _ => false) 4 c (if codeSize c = 2 then 1 else 0)
          != (4, 4)
      else true) = true := by
  native_decide

theorem lins2xK4_empty_ne {c : OCode} {x : Nat}
    (h : clockLinS2X (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 4) := by
  have hcases := lins2x_cases4 (s := codeSize c) (x := x) h (codeSize_pos c)
  have hmem : c ∈ codesUpTo 4 :=
    mem_codesUpTo_mono (by omega : codeSize c ≤ 4) c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp lins2xK4_table c hmem
  intro hh
  have hcost : costB (fun _ => false) 4 c x = (4, 4) := by
    rw [costB_eq_tmCost]; exact hh
  rcases hcases with ⟨hs, hx⟩ | ⟨hs, hx⟩ <;> subst hx <;>
    simp [hs] at hallc <;> rw [hcost] at hallc <;> simp at hallc

theorem lins2xK4_oracleAttains : OracleAttainsAt clockLinS2X 4 4 :=
  ⟨.rfind' (.pair .query .query), 0, fun n => Nat.testBit 1 n,
    by decide, prodK4_oracle⟩

theorem clockLinS2X_not_attainable :
    ¬ AttainableBreakingClock clockLinS2X := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 4 4 lins2xK4_oracleAttains
  exact lins2xK4_empty_ne hκ hcost

/-! ### `clockLin2SX` gap at K = 4 (q = 2) -/

theorem lin2sx_cases4 {s x : Nat} (h : 2 * s + x = 4) (hs : 1 ≤ s) :
    (s = 1 ∧ x = 2) ∨ (s = 2 ∧ x = 0) := by
  have hsle : s ≤ 2 := by omega
  interval_cases s <;> omega

/-- DISCLOSED native chunk: `clockLin2SX` K=4 empty spectrum
(representations `(1,2),(2,0)`) excludes `(4,2)`. -/
theorem lin2sxK4_table :
    (codesUpTo 2).all (fun c =>
      costB (fun _ => false) 4 c (if codeSize c = 1 then 2 else 0)
        != (4, 2)) = true := by
  native_decide

theorem lin2sxK4_empty_ne {c : OCode} {x : Nat}
    (h : clockLin2SX (c, x) = 4) :
    tmCost (fun _ => false) 4 c x ≠ (4, 2) := by
  have hcases := lin2sx_cases4 (s := codeSize c) (x := x) h (codeSize_pos c)
  have hmem : c ∈ codesUpTo 2 :=
    mem_codesUpTo_mono (by omega : codeSize c ≤ 2) c (mem_codesUpTo_self c)
  have hallc := List.all_eq_true.mp lin2sxK4_table c hmem
  intro hh
  have hcost : costB (fun _ => false) 4 c x = (4, 2) := by
    rw [costB_eq_tmCost]; exact hh
  rcases hcases with ⟨hs, hx⟩ | ⟨hs, hx⟩ <;> subst hx <;>
    simp [hs] at hallc <;> exact hallc hcost

theorem lin2sxK4_oracleAttains : OracleAttainsAt clockLin2SX 4 2 :=
  ⟨.rfind' .query, 0, fun n => Nat.testBit 1 n, by decide, sq0K4_oracle⟩

theorem clockLin2SX_not_attainable :
    ¬ AttainableBreakingClock clockLin2SX := by
  intro hA
  obtain ⟨c, x, hκ, hcost⟩ := hA 4 2 lin2sxK4_oracleAttains
  exact lin2sxK4_empty_ne hκ hcost

#print axioms sq1_pump_range
#print axioms sq0_pump_range
#print axioms prod_pump_range
#print axioms lins2x_pump_range
#print axioms lin2sx_pump_range
#print axioms tmCost_pair_query_query
#print axioms sq1K9_table
#print axioms sq1K9_empty_ne
#print axioms sq1K9_oracle
#print axioms clockSq1_not_attainable
#print axioms sq1K16_table
#print axioms sq1K16_oracle
#print axioms sq1K25_table
#print axioms sq1K25_oracle
#print axioms sq1K36_table
#print axioms sq1K36_oracle
#print axioms sq1K49_table
#print axioms sq1K49_empty_ne
#print axioms sq1K49_oracle
#print axioms prod_pump_range_odd
#print axioms lin2sxK4_table
#print axioms sq0K4_table
#print axioms clockSq0_not_attainable
#print axioms prodK4_table
#print axioms prodK4_oracle
#print axioms prodK5_table
#print axioms prodK5_oracle
#print axioms clockProd_not_attainable
#print axioms lins2xK4_table
#print axioms clockLinS2X_not_attainable
#print axioms lin2sxK4_empty_ne
#print axioms clockLin2SX_not_attainable

end CombinedClockShadow
