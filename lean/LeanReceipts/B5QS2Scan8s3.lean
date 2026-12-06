import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage8s3

/- B5QS2Scan8s3: the 8s3 window's SCAN TRUTH (the group-level dodge-free
scan at the triple-OR closure's rows, the row-algebra's construction). The
predicate: the 8-point compatibility (the OR of the two rows matches
certLab8s3 at the eight cert points) + the p8 slot (the ninth slot's fire).
The scan: no compatible p-silent group pair exists at the 8s3 window. NO
P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-- The fire-set groups at the 8s3 window: the census rows' distinct sig
rows (the OR-closure's input level - the census gates' own rows). -/
def headGroups8s3 : List (List Bool) :=
  (censusClass8.map censusRow8s2).eraseDups

/-- The rest rows' groups at the 8s3 window: the triple-OR pairs' closure
(the row level; no class-level enumeration). -/
def restGroups8s3 : List (List Bool) := orTriples8s3

/-- The 8-point compatibility at the 8s3 window: the OR of the two rows
matches the certificate's labels at every one of the eight cert points. -/
def compatS83 (hs rs : List Bool) : Bool :=
  ((hs.getD 0 false || rs.getD 0 false) == atB certLab8s3 0) &&
  ((hs.getD 1 false || rs.getD 1 false) == atB certLab8s3 1) &&
  ((hs.getD 2 false || rs.getD 2 false) == atB certLab8s3 2) &&
  ((hs.getD 3 false || rs.getD 3 false) == atB certLab8s3 3) &&
  ((hs.getD 4 false || rs.getD 4 false) == atB certLab8s3 4) &&
  ((hs.getD 5 false || rs.getD 5 false) == atB certLab8s3 5) &&
  ((hs.getD 6 false || rs.getD 6 false) == atB certLab8s3 6) &&
  ((hs.getD 7 false || rs.getD 7 false) == atB certLab8s3 7)

/-- The p-fire at the 8s3 window: the ninth slot (the p8 bit). -/
def pFireS83 (hs rs : List Bool) : Bool :=
  (hs.drop 8).getD 0 false || (rs.drop 8).getD 0 false

/-- The scan's predicate per group pair. -/
def scanPred8s3 (hs : List Bool) : List Bool -> Bool :=
  fun rs => !(compatS83 hs rs) || pFireS83 hs rs

/-- The group-level product scan at the 8s3 window: no compatible p-silent
group pair exists. -/
def grpScan8s3 : Bool :=
  headGroups8s3.all (fun hs =>
    restGroups8s3.all (fun rs => !(compatS83 hs rs) || pFireS83 hs rs))

/- The scan-truth reduction: the scan is FALSE iff the lab pattern is the
4-fold OR of p8-silent census rows' 9-slot projections (the head's row and
the rest triple's three component rows, all p8-silent). The projections'
patterns live in the 2^8 space (the ninth slot pinned false), so the
4-fold OR-closure is small and the kernel decides it directly. -/

/-- The 9-slot projection (the eight cert points + the p8 slot). -/
def projRow9 (r : List Bool) : List Bool := r.take 9

/-- The p8-silent census rows' distinct 9-slot projections. -/
def silRows9 : List (List Bool) :=
  ((censusClass8.map (fun g => projRow9 (censusRow8s2 g))).filter
    (fun r => !(r.getD 8 false))).eraseDups

/-- The OR-closure's levels (the 2-, 3-, 4-fold ORs of the silent rows;
the raw levels - no dedup, the kernel decides the structural scan). -/
def clo2 : List (List Bool) :=
  silRows9.flatMap (fun a => silRows9.map (fun b => orRow a b))

def clo3 : List (List Bool) :=
  clo2.flatMap (fun a => silRows9.map (fun b => orRow a b))

def clo4 : List (List Bool) :=
  clo3.flatMap (fun a => silRows9.map (fun b => orRow a b))

/-- The lab pattern's 9-slot projection (the eight labels + the p8 OFF). -/
def labPat9 : List Bool := certLab8s3.take 8 ++ [false]

/-- The falsifier's test: the lab pattern is a 4-fold OR of silent rows. -/
def bad4 : Bool := clo4.contains labPat9

/- The falsifier's witness route: the scan is decided FALSE through the
4-fold OR-closure of the p8-silent rows (the kernel's small decide); the
26.5M-row rest enumeration is never needed. NO P VS NP CLAIM. -/

/-- The falsifier's kernel-decided datum (the small closure decide). -/
theorem bad4_true : bad4 = true := by decide

/-- The 4-fold OR's association (the concrete Bool rearrangement). -/
theorem or4_assoc (a b c d : Bool) :
    a || (b || (c || d)) = ((a || b) || c) || d := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- The OR-row's slot at an in-range point. -/
theorem orRow_getD {r s : List Bool} {k : Nat} (h1 : k < r.length) (h2 : k < s.length) :
    (orRow r s).getD k false = (r.getD k false || s.getD k false) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, orRow, List.getElem?_zipWith]
  cases hr : r[k]? with
  | none =>
    simp only [List.getElem?_eq_none_iff] at hr
    exact absurd h1 (not_lt.mpr hr)
  | some a =>
    cases hs : s[k]? with
    | none =>
      simp only [List.getElem?_eq_none_iff] at hs
      exact absurd h2 (not_lt.mpr hs)
    | some b => simp

/-- The take's getD transfer at an in-range point. -/
theorem getD_take_of_lt {l : List Bool} {i j : Nat} (h : i < j) :
    (l.take j).getD i false = l.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt h]

/-- The append's getD transfer at an in-range point. -/
theorem getD_append_lt {l2 : List Bool} :
    ∀ (l1 : List Bool) (k : Nat), k < l1.length →
      (l1 ++ l2).getD k false = l1.getD k false := by
  intro l1
  induction l1 with
  | nil => intro k h; simp at h
  | cons a t ih =>
    intro k h
    cases k with
    | zero => simp
    | succ k =>
      have ht : k < t.length := by simp at h; omega
      rw [List.cons_append, List.getD_cons_succ, List.getD_cons_succ, ih k ht]

/-- The append's getD transfer past the first list. -/
theorem getD_append_ge8s3 {l2 : List Bool} :
    ∀ (l1 : List Bool) (k : Nat), l1.length ≤ k →
      (l1 ++ l2).getD k false = l2.getD (k - l1.length) false := by
  intro l1
  induction l1 with
  | nil => intro k h; simp
  | cons a t ih =>
    intro k h
    cases k with
    | zero => simp at h
    | succ k =>
      have ht : t.length ≤ k := by simp at h; omega
      rw [List.cons_append, List.getD_cons_succ, List.length_cons, ih k ht,
        Nat.succ_sub_succ]

/-- The drop's getD transfer. -/
theorem getD_drop_add : ∀ (l : List Bool) (n k : Nat),
    (l.drop n).getD k false = l.getD (n + k) false := by
  intro l
  induction l with
  | nil => intro n k; simp [List.drop]
  | cons a t ih =>
    intro n k
    cases n with
    | zero => simp
    | succ n =>
      rw [List.drop_succ_cons, ih n k, Nat.add_right_comm, List.getD_cons_succ]

theorem getD_drop8 (l : List Bool) : (l.drop 8).getD 0 false = l.getD 8 false := by
  rw [getD_drop_add, Nat.add_zero]

/-- The entering certificate's 15 points (the length datum). -/
theorem cert8s2_len15 : cert8s2.length = 15 := by simp [cert8s2]

/-- The census row's length (the eight cert points + p8, at the 15-point
certificate's slots). -/
theorem censusRow8s2_len (g : MidRich) : (censusRow8s2 g).length = 16 := by
  simp [censusRow8s2, cert8s2_len15]

/-- The lab pattern's length. -/
theorem labPat9_len : labPat9.length = 9 := by simp [labPat9, certLab8s3]

/-- The lab pattern's slot at the eight cert points. -/
theorem labPat9_getD_lt (k : Nat) (hk : k < 8) :
    labPat9.getD k false = atB certLab8s3 k := by
  rw [labPat9, getD_append_lt (certLab8s3.take 8) k (by simp [certLab8s3]; omega),
    getD_take_of_lt hk]
  rfl

/-- The lab pattern's ninth slot (the p8 OFF). -/
theorem labPat9_getD_8 : labPat9.getD 8 false = false := by
  rw [labPat9, getD_append_ge8s3 (certLab8s3.take 8) 8 (by simp [certLab8s3])]
  simp [certLab8s3]

theorem projRow9_len (g : MidRich) : (projRow9 (censusRow8s2 g)).length = 9 := by
  simp [projRow9, censusRow8s2_len]

/-- A silent row's gate extraction (the census gate + the p8-silence). -/
theorem silRow_gate {x : List Bool} (hx : x ∈
    ((censusClass8.map (fun g => projRow9 (censusRow8s2 g))).filter
      (fun r => !(r.getD 8 false))).eraseDups) :
    ∃ g, g ∈ censusClass8 ∧ projRow9 (censusRow8s2 g) = x ∧ x.getD 8 false = false := by
  obtain ⟨hxmap, hxcond⟩ := List.mem_filter.mp (List.mem_eraseDups.mp hx)
  obtain ⟨g, hg, hge⟩ := List.mem_map.mp hxmap
  refine ⟨g, hg, hge, ?_⟩
  have hc : (!(x.getD 8 false)) = true := hxcond
  simp at hc
  exact hc

/-- A silent row's length. -/
theorem silRows9_len {r : List Bool} (hr : r ∈
    ((censusClass8.map (fun g => projRow9 (censusRow8s2 g))).filter
      (fun r => !(r.getD 8 false))).eraseDups) : r.length = 9 := by
  obtain ⟨g, hg, hge⟩ := List.mem_map.mp (List.mem_filter.mp (List.mem_eraseDups.mp hr)).1
  rw [← hge]
  exact projRow9_len g

/-- THE BANKED NEGATIVE at the 8s3 window: the scan is FALSE - a
compatible p-silent group pair exists (the falsifier's four p8-silent
census gates from the 4-fold OR-closure; the pair's head = the first
gate's row, the rest = the triple of the other three gates' rows). NO
P VS NP CLAIM. -/
theorem grpScan8s3_false : grpScan8s3 = false := by
  have hbt : List.elem labPat9 clo4 = true := bad4_true
  have hmem4 : labPat9 ∈ clo4 := List.mem_of_elem_eq_true hbt
  unfold clo4 clo3 clo2 silRows9 at hmem4
  obtain ⟨a0, ha0, hb0⟩ := List.mem_flatMap.mp hmem4
  obtain ⟨b0, hb0sil, hb0eq⟩ := List.mem_map.mp hb0
  have hb0eq' : orRow a0 b0 = labPat9 := hb0eq
  obtain ⟨a1, ha1, hb1⟩ := List.mem_flatMap.mp ha0
  obtain ⟨b1, hb1sil, hb1eq⟩ := List.mem_map.mp hb1
  have hb1eq' : orRow a1 b1 = a0 := hb1eq
  obtain ⟨a2, ha2, hb2⟩ := List.mem_flatMap.mp ha1
  obtain ⟨b2, hb2sil, hb2eq⟩ := List.mem_map.mp hb2
  have hb2eq' : orRow a2 b2 = a1 := hb2eq
  -- the four silent rows' gates
  obtain ⟨g1, hg1, hge1, _⟩ := silRow_gate ha2
  obtain ⟨g2, hg2, hge2, _⟩ := silRow_gate hb2sil
  obtain ⟨g3, hg3, hge3, _⟩ := silRow_gate hb1sil
  obtain ⟨g4, hg4, hge4, _⟩ := silRow_gate hb0sil
  -- the slot-8 silences
  have h8_1 : a2.getD 8 false = false := by
    obtain ⟨_, _, _, h8⟩ := silRow_gate ha2
    exact h8
  have h8_2 : b2.getD 8 false = false := by
    obtain ⟨_, _, _, h8⟩ := silRow_gate hb2sil
    exact h8
  have h8_3 : b1.getD 8 false = false := by
    obtain ⟨_, _, _, h8⟩ := silRow_gate hb1sil
    exact h8
  have h8_4 : b0.getD 8 false = false := by
    obtain ⟨_, _, _, h8⟩ := silRow_gate hb0sil
    exact h8
  -- the gates' row lengths
  have hlen_g1 : (censusRow8s2 g1).length = 16 := censusRow8s2_len g1
  have hlen_g2 : (censusRow8s2 g2).length = 16 := censusRow8s2_len g2
  have hlen_g3 : (censusRow8s2 g3).length = 16 := censusRow8s2_len g3
  have hlen_g4 : (censusRow8s2 g4).length = 16 := censusRow8s2_len g4
  have hlen_rs23 : (orRow (censusRow8s2 g2) (censusRow8s2 g3)).length = 16 := by
    simp [orRow, List.length_zipWith, hlen_g2, hlen_g3]
  -- the gates' rows' slot bounds (the precomputed side conditions)
  have hk_g : ∀ (g : MidRich) (k : Nat), k < 16 → k < (censusRow8s2 g).length :=
    fun g k hk => by rw [censusRow8s2_len g]; omega
  have hk_rs23 : ∀ k : Nat, k < 16 →
      k < (orRow (censusRow8s2 g2) (censusRow8s2 g3)).length :=
    fun k hk => by rw [hlen_rs23]; omega
  -- the silent rows' projections are the gates' rows' takes
  have hgate1 : ∀ k : Nat, k < 9 → (censusRow8s2 g1).getD k false = a2.getD k false := by
    intro k hk
    have htk : ((censusRow8s2 g1).take 9).getD k false = (censusRow8s2 g1).getD k false :=
      getD_take_of_lt hk
    rw [← htk, ← projRow9, hge1]
  have hgate2 : ∀ k : Nat, k < 9 → (censusRow8s2 g2).getD k false = b2.getD k false := by
    intro k hk
    have htk : ((censusRow8s2 g2).take 9).getD k false = (censusRow8s2 g2).getD k false :=
      getD_take_of_lt hk
    rw [← htk, ← projRow9, hge2]
  have hgate3 : ∀ k : Nat, k < 9 → (censusRow8s2 g3).getD k false = b1.getD k false := by
    intro k hk
    have htk : ((censusRow8s2 g3).take 9).getD k false = (censusRow8s2 g3).getD k false :=
      getD_take_of_lt hk
    rw [← htk, ← projRow9, hge3]
  have hgate4 : ∀ k : Nat, k < 9 → (censusRow8s2 g4).getD k false = b0.getD k false := by
    intro k hk
    have htk : ((censusRow8s2 g4).take 9).getD k false = (censusRow8s2 g4).getD k false :=
      getD_take_of_lt hk
    rw [← htk, ← projRow9, hge4]
  -- the chain's lengths
  have hlen_a2 : a2.length = 9 := silRows9_len ha2
  have hlen_b2 : b2.length = 9 := silRows9_len hb2sil
  have hlen_b1 : b1.length = 9 := silRows9_len hb1sil
  have hlen_b0 : b0.length = 9 := silRows9_len hb0sil
  have hlen_a1 : a1.length = 9 := by
    rw [← hb2eq', orRow, List.length_zipWith, hlen_a2, hlen_b2]; simp
  have hlen_a0 : a0.length = 9 := by
    rw [← hb1eq', orRow, List.length_zipWith, hlen_a1, hlen_b1]; simp
  -- the chain's slot bounds
  have hk_a2 : ∀ k : Nat, k < 9 → k < a2.length := fun k hk => by rw [hlen_a2]; omega
  have hk_b2 : ∀ k : Nat, k < 9 → k < b2.length := fun k hk => by rw [hlen_b2]; omega
  have hk_b1 : ∀ k : Nat, k < 9 → k < b1.length := fun k hk => by rw [hlen_b1]; omega
  have hk_b0 : ∀ k : Nat, k < 9 → k < b0.length := fun k hk => by rw [hlen_b0]; omega
  have hk_a1 : ∀ k : Nat, k < 9 → k < a1.length := fun k hk => by rw [hlen_a1]; omega
  have hk_a0 : ∀ k : Nat, k < 9 → k < a0.length := fun k hk => by rw [hlen_a0]; omega
  -- the lab pattern is the 4-fold OR of the silent rows
  have hchain : ∀ k : Nat, k < 9 →
      labPat9.getD k false =
        (((a2.getD k false || b2.getD k false) || b1.getD k false) || b0.getD k false) := by
    intro k hk
    rw [← hb0eq', orRow_getD (k := k) (hk_a0 k hk) (hk_b0 k hk),
      ← hb1eq', orRow_getD (k := k) (hk_a1 k hk) (hk_b1 k hk),
      ← hb2eq', orRow_getD (k := k) (hk_a2 k hk) (hk_b2 k hk)]
  -- the head is a certified fire-set group
  have hhs : censusRow8s2 g1 ∈ headGroups8s3 := by
    unfold headGroups8s3
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨g1, hg1, rfl⟩)
  -- the rest is in the triple-OR closure
  have hrs : orRow (orRow (censusRow8s2 g2) (censusRow8s2 g3)) (censusRow8s2 g4)
      ∈ restGroups8s3 := by
    unfold restGroups8s3 orTriples8s3
    obtain ⟨i2, hget2⟩ := List.mem_iff_getElem?.mp hg2
    obtain ⟨hi2, _⟩ := List.getElem?_eq_some_iff.mp hget2
    obtain ⟨j2, hget3⟩ := List.mem_iff_getElem?.mp hg3
    obtain ⟨hj2, _⟩ := List.getElem?_eq_some_iff.mp hget3
    obtain ⟨k2, hget4⟩ := List.mem_iff_getElem?.mp hg4
    obtain ⟨hk2, _⟩ := List.getElem?_eq_some_iff.mp hget4
    apply List.mem_flatMap.mpr
    refine ⟨i2, List.mem_range.mpr hi2, ?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j2, List.mem_range.mpr hj2, ?_⟩
    apply List.mem_map.mpr
    refine ⟨k2, List.mem_range.mpr hk2, ?_⟩
    simp [orRow8s3, censusRow8s3, atG, List.getD_eq_getElem?_getD, hget2, hget3, hget4]
  -- the pair's compatibility: the OR matches the labels at the eight cert points
  have hslotk : ∀ k : Nat, k < 8 →
      ((censusRow8s2 g1).getD k false ||
          (orRow (orRow (censusRow8s2 g2) (censusRow8s2 g3)) (censusRow8s2 g4)).getD k false)
        = atB certLab8s3 k := by
    intro k hk
    rw [
      orRow_getD (k := k) (hk_rs23 k (by omega)) (hk_g g4 k (by omega)),
      orRow_getD (k := k) (hk_g g2 k (by omega)) (hk_g g3 k (by omega)),
      hgate1 k (by omega), hgate2 k (by omega), hgate3 k (by omega), hgate4 k (by omega)]
    -- both sides are the same Bool function of the four silent slots: decide by cases
    have hch := hchain k (by omega)
    rw [labPat9_getD_lt k hk] at hch
    rw [hch]
    cases ha2k : a2.getD k false <;> cases hb2k : b2.getD k false <;>
      cases hb1k : b1.getD k false <;> cases hb0k : b0.getD k false <;> simp
  have hcompat : compatS83 (censusRow8s2 g1)
      (orRow (orRow (censusRow8s2 g2) (censusRow8s2 g3)) (censusRow8s2 g4)) = true := by
    unfold compatS83
    rw [hslotk 0 (by omega), hslotk 1 (by omega), hslotk 2 (by omega), hslotk 3 (by omega),
      hslotk 4 (by omega), hslotk 5 (by omega), hslotk 6 (by omega), hslotk 7 (by omega)]
    simp
  -- the pair's p-silence: neither row fires at p8
  have hpf : pFireS83 (censusRow8s2 g1)
      (orRow (orRow (censusRow8s2 g2) (censusRow8s2 g3)) (censusRow8s2 g4)) = false := by
    unfold pFireS83
    rw [getD_drop8, getD_drop8,
      orRow_getD (k := 8) (hk_rs23 8 (by omega)) (hk_g g4 8 (by omega)),
      orRow_getD (k := 8) (hk_g g2 8 (by omega)) (hk_g g3 8 (by omega)),
      hgate1 8 (by omega), hgate2 8 (by omega), hgate3 8 (by omega), hgate4 8 (by omega),
      h8_1, h8_2, h8_3, h8_4]
    rfl
  -- the scan's falsifier
  have hinner : restGroups8s3.all
      (fun rs => !(compatS83 (censusRow8s2 g1) rs) || pFireS83 (censusRow8s2 g1) rs)
      = false := by
    rw [List.all_eq_false]
    refine ⟨orRow (orRow (censusRow8s2 g2) (censusRow8s2 g3)) (censusRow8s2 g4), hrs, ?_⟩
    simp [hcompat, hpf]
  unfold grpScan8s3
  rw [List.all_eq_false]
  refine ⟨censusRow8s2 g1, hhs, ?_⟩
  intro hcontra
  rw [hinner] at hcontra
  simp at hcontra

end B5Q
