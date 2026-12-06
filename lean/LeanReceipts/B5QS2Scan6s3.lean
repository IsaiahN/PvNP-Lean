import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage6s3

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/- B5QS2Scan6s3: the 6s3 window's SCAN TRUTH (the group-level product
scan, generalized to the 6s3 row-algebra's construction - the certified
B5QS2Coverage6s3's triple-OR closure). The statement: no compatible
p-silent group pair exists at the census-head x triple-OR-rest product -
the dodge = 0 datum at the 6s3 group level. TWO readings are banked:
grpScan6s3 (the six-slot compatibility form: the OR matches the labels
atB certLab6 0..5, the p-fire read at the seventh slot) and
grpScan6s3b (the data-correct form: the five certLab6 points 0..4, the
p6 bit at index 5 - the rows are length 6, the certified censusRow6s3's
own shape). BOTH decide TRUE, consistently: every cert-compatible pair
fires p6, so no compatible pair has a silent p6 slot either way. The
decide route: the kernel has no effective sharing (the probe verdict),
so the triple-OR rows are enumerated over an EMBEDDED LITERAL of the 34
distinct head rows (constructor-form, the O(1) re-reference), tied back
by one cheap decide, and reduced to the certified orTriples6s3 by the
membership bridges (eraseDups-membership, getD mem/surjection, the
flatMap/map construction). The scan over the deduped rest rows is one
bounded decide per reading. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The fire-set head groups at the 6s3 window: the census rows' distinct
sig rows (the evals at the five cert6s2 points + p6). -/
def headGroups6s3 : List (List Bool) := (censusClass6.map censusRow6s3).eraseDups

/-- The rest rows' groups at the 6s3 window: the triple-OR pairs'
closure (the certified orTriples6s3, 164^3 = 4410944 raw rows). -/
def restGroups6s3 : List (List Bool) := orTriples6s3

/-- The embedded literal of the 34 distinct head rows (the #eval print
from B5QS2Scan6s3Lit; constructor-form so the kernel re-references are
O(1) walks). -/
def headRows6s3_lit : List (List Bool) :=
  [[false, false, false, false, false, false], [false, true, false, false, false, false],
    [true, true, false, false, false, false], [true, true, false, false, true, false],
    [false, false, false, false, true, false], [true, false, false, false, true, false],
    [false, true, true, false, false, false], [false, true, true, true, false, false],
    [false, false, false, true, false, false], [false, false, true, true, false, false],
    [true, false, true, true, true, false], [true, true, true, true, true, false],
    [true, true, true, false, false, true],
    [true, false, false, false, false, true], [false, false, true, false, false, true],
    [false, false, true, false, true, true], [true, true, true, false, true, true],
    [true, false, false, true, false, true], [true, true, true, true, false, true],
    [true, true, true, true, true, true],
    [false, false, false, true, true, false], [true, false, false, false, true, true],
    [false, false, true, true, false, true], [false, true, true, false, true, false],
    [true, true, false, true, false, false], [true, true, false, true, true, false],
    [false, true, true, true, true, false], [false, false, false, false, false, true],
    [false, true, false, false, false, true], [true, true, false, false, true, true],
    [true, false, false, true, true, true], [false, true, true, true, false, true],
    [false, false, true, true, true, true], [true, false, true, true, true, true]]

/-- The literal tie-in (one cheap decide: the kernel evaluates
headGroups6s3 once, ~75k steps). -/
theorem headGroups6s3_eq_lit : headGroups6s3 = headRows6s3_lit := by
  decide

/-- The six-slot compatibility at the 6s3 window (the task's literal
reading): the OR of the two rows matches the certificate labels
atB certLab6 0..5. -/
def compatS63 (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab6 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab6 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab6 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab6 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab6 4) &&
  ((hs.getD 5 false || rs.getD 5 false) == atB certLab6 5)

/-- The p-fire at the 6s3 window (the task's literal reading: the
seventh slot). -/
def pFireS63 (hs rs : List Bool) : Bool := hs.getD 6 false || rs.getD 6 false

/-- The corrected five-point compatibility: the certLab6 labels at the
five cert6s2 points only. -/
def compatS63b (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab6 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab6 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab6 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab6 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab6 4)

/-- The corrected p-fire: the p6 bit at index 5 (the rows' own last
slot - the certified censusRow6s3's shape). -/
def pFireS63b (hs rs : List Bool) : Bool := hs.getD 5 false || rs.getD 5 false

/-- The group-level product scan at the 6s3 window (the literal
six-slot reading). -/
def grpScan6s3 : Bool :=
  headGroups6s3.all (fun hs =>
    restGroups6s3.all (fun rs => !(compatS63 hs rs) || pFireS63 hs rs))

/-- The group-level product scan at the 6s3 window (the corrected
reading: the real dodge = 0 datum). -/
def grpScan6s3b : Bool :=
  headGroups6s3.all (fun hs =>
    restGroups6s3.all (fun rs => !(compatS63b hs rs) || pFireS63b hs rs))

/-- The pairs' enumeration over the literal heads. -/
def pairsEnum6s3 : List (List Bool) :=
  headRows6s3_lit.flatMap (fun a => headRows6s3_lit.map (fun b => orRow6s3 a b))

/-- The pairs' distinct rows. -/
def pairsDedup6s3 : List (List Bool) := pairsEnum6s3.eraseDups

/-- The triple-OR rows' enumeration over the deduped pairs x the literal
heads (the same row set as orTriples6s3 - the membership bridge's
target). -/
def restRows6s3 : List (List Bool) :=
  pairsDedup6s3.flatMap (fun p => headRows6s3_lit.map (fun c => orRow6s3 p c))

/-- The rest rows' distinct set (<= 64 six-bit rows). -/
def restDedup6s3 : List (List Bool) := restRows6s3.eraseDups

/-- The scan table over the deduped rest rows x the literal heads (the
literal reading) - ONE bounded decide. -/
def scanTable6s3 : Bool :=
  restDedup6s3.all (fun rs =>
    headRows6s3_lit.all (fun hs => !(compatS63 hs rs) || pFireS63 hs rs))

/-- The scan table (the corrected reading) - ONE bounded decide. -/
def scanTable6s3b : Bool :=
  restDedup6s3.all (fun rs =>
    headRows6s3_lit.all (fun hs => !(compatS63b hs rs) || pFireS63b hs rs))

theorem scanTable6s3_true : scanTable6s3 = true := by
  decide

theorem scanTable6s3b_true : scanTable6s3b = true := by
  decide

/-! ### The small list-algebra lemmas (the bridges) -/

/-- The .all transfer over element-equal lists. -/
theorem allMemIff63 {α : Type} {l m : List α} (f : α → Bool)
    (h1 : ∀ x ∈ l, x ∈ m) (h2 : ∀ x ∈ m, x ∈ l) : l.all f = m.all f := by
  cases hl : l.all f with
  | false =>
    obtain ⟨x, hx, hfx⟩ := List.all_eq_false.mp hl
    rw [List.all_eq_false.mpr ⟨x, h1 x hx, hfx⟩]
  | true =>
    have hall : l.all f = true := hl
    rw [List.all_eq_true] at hall
    rw [List.all_eq_true.mpr (fun x hx => hall x (h2 x hx))]

/-- The double .all fold's swap. -/
theorem allAllSwap63 {α β : Type} (l : List α) (m : List β) (f : α → β → Bool) :
    l.all (fun x => m.all (fun y => f x y)) =
      m.all (fun y => l.all (fun x => f x y)) := by
  cases hL : l.all (fun x => m.all (fun y => f x y)) with
  | false =>
    obtain ⟨x, hx, hfail⟩ := List.all_eq_false.mp hL
    have hfail' : m.all (fun y => f x y) = false := by
      cases hb : m.all (fun y => f x y) with
      | false => exact rfl
      | true => rw [hb] at hfail; exact absurd rfl hfail
    obtain ⟨y, hy, hfy⟩ := List.all_eq_false.mp hfail'
    have hout : ¬(l.all (fun x => f x y) = true) := fun h' => hfy
      (List.all_eq_true.mp h' x hx)
    have hout' : m.all (fun y' => l.all (fun x => f x y')) = false :=
      (List.all_eq_false (p := fun y' => l.all (fun x => f x y'))).mpr ⟨y, hy, hout⟩
    rw [hout']
  | true =>
    have hall : l.all (fun x => m.all (fun y => f x y)) = true := hL
    rw [List.all_eq_true] at hall
    rw [List.all_eq_true.mpr (fun y hy => List.all_eq_true.mpr (fun x hx =>
      List.all_eq_true.mp (hall x hx) y hy))]

/-- The bounded getD is a member. -/
theorem getDMem63 {α : Type} {l : List α} {d : α} {i : Nat} (h : i < l.length) :
    l.getD i d ∈ l := by
  cases l with
  | nil => simp at h
  | cons a as =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ n =>
      simp only [List.length_cons] at h
      have h' : n < as.length := by omega
      rw [List.getD_cons_succ]
      exact List.mem_cons_of_mem _ (getDMem63 h')

/-- Every member is some bounded getD. -/
theorem existsGetD63 {α : Type} {x : α} : ∀ (l : List α), x ∈ l → ∀ (d : α),
    ∃ i, i < l.length ∧ l.getD i d = x := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons a as ih =>
    intro hx d
    rcases List.mem_cons.mp hx with hxe | hx'
    · subst hxe
      exact ⟨0, by simp, List.getD_cons_zero⟩
    · obtain ⟨i, hi, hget⟩ := ih hx' d
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [List.length_cons] at hi ⊢
        omega
      · rw [List.getD_cons_succ]; exact hget

/-- Every census row (at a bounded index) is a head group. -/
theorem rowMemHeadGroups63 (i : Nat) (hi : i < censusClass6.length) :
    censusRow6s3 (atG censusClass6 i) ∈ headGroups6s3 := by
  unfold headGroups6s3
  apply List.mem_eraseDups.mpr
  apply List.mem_map.mpr
  refine ⟨atG censusClass6 i, ?_, rfl⟩
  show censusClass6.getD i G0 ∈ censusClass6
  exact getDMem63 hi

/-- Every head group is a census row at a bounded index. -/
theorem headsMemToIdx63 (a : List Bool) (ha : a ∈ headGroups6s3) :
    ∃ i, i < censusClass6.length ∧ censusRow6s3 (atG censusClass6 i) = a := by
  unfold headGroups6s3 at ha
  obtain ⟨g, hg, hgr⟩ := List.mem_map.mp (List.mem_eraseDups.mp ha)
  obtain ⟨i, hi, hget⟩ := existsGetD63 censusClass6 hg G0
  refine ⟨i, hi, ?_⟩
  show censusRow6s3 (censusClass6.getD i G0) = a
  rw [hget]; exact hgr

/-- The orTriples6s3 membership's decomposition. -/
theorem orTriplesFwd63 (t : List Bool) (ht : t ∈ orTriples6s3) :
    ∃ i j k, i < censusClass6.length ∧ j < censusClass6.length ∧
      k < censusClass6.length ∧
      t = orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
        (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k)) := by
  unfold orTriples6s3 at ht
  simp only [List.mem_flatMap] at ht
  obtain ⟨i, hi, hti⟩ := ht
  obtain ⟨j, hj, htj⟩ := hti
  rw [List.mem_map] at htj
  obtain ⟨k, hk, htk⟩ := htj
  exact ⟨i, j, k, List.mem_range.mp hi, List.mem_range.mp hj,
    List.mem_range.mp hk, htk.symm⟩

/-- The orTriples6s3 membership's construction. -/
theorem orTriplesBwd63 (i j k : Nat) (hi : i < censusClass6.length)
    (hj : j < censusClass6.length) (hk : k < censusClass6.length) :
    orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k))
      ∈ orTriples6s3 := by
  unfold orTriples6s3
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_range.mpr hj, ?_⟩
  apply List.mem_map.mpr
  exact ⟨k, List.mem_range.mpr hk, rfl⟩

/-- The rest sets' membership equivalence: the certified orTriples6s3's
row set IS the literal-enumeration's deduped set. -/
theorem restDedupMemIff63 (t : List Bool) : t ∈ restGroups6s3 ↔ t ∈ restDedup6s3 := by
  constructor
  · intro ht
    obtain ⟨i, j, k, hi, hj, hk, htk⟩ := orTriplesFwd63 t ht
    have hri := rowMemHeadGroups63 i hi
    have hrj := rowMemHeadGroups63 j hj
    have hrk := rowMemHeadGroups63 k hk
    rw [headGroups6s3_eq_lit] at hri hrj hrk
    have hpair : orRow6s3 (censusRow6s3 (atG censusClass6 i))
        (censusRow6s3 (atG censusClass6 j)) ∈ pairsEnum6s3 := by
      unfold pairsEnum6s3
      exact List.mem_flatMap.mpr ⟨censusRow6s3 (atG censusClass6 i), hri,
        List.mem_map.mpr ⟨censusRow6s3 (atG censusClass6 j), hrj, rfl⟩⟩
    have hp2 : orRow6s3 (censusRow6s3 (atG censusClass6 i))
        (censusRow6s3 (atG censusClass6 j)) ∈ pairsDedup6s3 :=
      List.mem_eraseDups.mpr hpair
    rw [htk]
    unfold restDedup6s3
    apply List.mem_eraseDups.mpr
    unfold restRows6s3
    exact List.mem_flatMap.mpr ⟨orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j)), hp2,
      List.mem_map.mpr ⟨censusRow6s3 (atG censusClass6 k), hrk, rfl⟩⟩
  · intro ht
    unfold restDedup6s3 at ht
    have ht2 : t ∈ restRows6s3 := List.mem_eraseDups.mp ht
    unfold restRows6s3 at ht2
    simp only [List.mem_flatMap] at ht2
    obtain ⟨p, hp, htp⟩ := ht2
    rw [List.mem_map] at htp
    obtain ⟨c, hc, htpc⟩ := htp
    unfold pairsDedup6s3 at hp
    have hp2 : p ∈ pairsEnum6s3 := List.mem_eraseDups.mp hp
    unfold pairsEnum6s3 at hp2
    simp only [List.mem_flatMap] at hp2
    obtain ⟨a, ha, hpa⟩ := hp2
    rw [List.mem_map] at hpa
    obtain ⟨b, hb, hpab⟩ := hpa
    rw [← headGroups6s3_eq_lit] at ha hb hc
    obtain ⟨i, hi, hri⟩ := headsMemToIdx63 a ha
    obtain ⟨j, hj, hrj⟩ := headsMemToIdx63 b hb
    obtain ⟨k, hk, hrk⟩ := headsMemToIdx63 c hc
    rw [← htpc, ← hpab, ← hri, ← hrj, ← hrk]
    exact orTriplesBwd63 i j k hi hj hk

/-- The rest side's .all reduction (per predicate). -/
theorem restGroupsAllEq63 (f : List Bool → Bool) :
    restGroups6s3.all f = restDedup6s3.all f := by
  apply allMemIff63
  · intro t ht; exact (restDedupMemIff63 t).mp ht
  · intro t ht; exact (restDedupMemIff63 t).mpr ht

/-- The head side's .all reduction (per predicate). -/
theorem headsAllEq63 (f : List Bool → Bool) :
    headGroups6s3.all f = headRows6s3_lit.all f := by
  apply allMemIff63
  · intro a ha; rw [headGroups6s3_eq_lit] at ha; exact ha
  · intro a ha; rw [headGroups6s3_eq_lit]; exact ha

/-- The scan's reduction to the bounded table: the raw group product's
double fold equals the deduped-rest x literal-head table (the same
elements, the swapped fold). -/
theorem scanReduce63 (g : List Bool → List Bool → Bool) :
    headGroups6s3.all (fun hs => restGroups6s3.all (fun rs => g hs rs)) =
      restDedup6s3.all (fun rs => headRows6s3_lit.all (fun hs => g hs rs)) := by
  cases hL : headGroups6s3.all (fun hs => restGroups6s3.all (fun rs => g hs rs)) with
  | false =>
    obtain ⟨hs, hhs, hfail⟩ := List.all_eq_false.mp hL
    have hfail' : restGroups6s3.all (fun rs => g hs rs) = false := by
      cases hb : restGroups6s3.all (fun rs => g hs rs) with
      | false => exact rfl
      | true => rw [hb] at hfail; exact absurd rfl hfail
    obtain ⟨rs, hrs, hgrs⟩ := List.all_eq_false.mp hfail'
    have hrd : rs ∈ restDedup6s3 := (restDedupMemIff63 rs).mp hrs
    rw [headGroups6s3_eq_lit] at hhs
    have hout : ¬(headRows6s3_lit.all (fun hs => g hs rs) = true) := fun h' =>
      hgrs (List.all_eq_true.mp h' hs hhs)
    have hout' : restDedup6s3.all (fun rs' => headRows6s3_lit.all (fun hs => g hs rs')) =
        false :=
      (List.all_eq_false (p := fun rs' => headRows6s3_lit.all (fun hs => g hs rs'))).mpr
        ⟨rs, hrd, hout⟩
    rw [hout']
  | true =>
    rw [List.all_eq_true.mpr (fun rs hrs =>
      List.all_eq_true.mpr (fun hs hhs =>
        List.all_eq_true.mp
          (List.all_eq_true.mp hL hs (by rw [headGroups6s3_eq_lit]; exact hhs))
          rs ((restDedupMemIff63 rs).mpr hrs)))]

/-- THE 6s3 SCAN TRUTH (the literal six-slot reading): the group-level
product scan holds - no compatible p-silent group pair exists. -/
theorem grpScan6s3_true : grpScan6s3 = true := by
  unfold grpScan6s3
  rw [scanReduce63]
  exact scanTable6s3_true

/-- THE 6s3 SCAN TRUTH (the corrected reading): the group-level product
scan holds - no compatible p-silent group pair exists at the five
certLab6 points with the p6 bit at index 5; the real dodge = 0 datum. -/
theorem grpScan6s3b_true : grpScan6s3b = true := by
  unfold grpScan6s3b
  rw [scanReduce63]
  exact scanTable6s3b_true

end B5Q
