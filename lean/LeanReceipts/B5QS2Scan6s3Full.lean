import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage6s3

/- B5QS2Scan6s3Full: the 6s3 window's SCAN TRUTH (the group-level
dodge-free scan at the 6s3 row-algebra's construction) + the datum's
wiring (the 6s3 datum's eval form). The template: B5QS2Scan8s2 /
B5QS2Scan8s2Fixed (the 8s2 scan + the window's own predicates), and the
composition template: B5QS2PortE's prodDodgeFree6s2_eval (the scan
truth + the coverage + the row-algebra -> the pair circuit errs at the
entering point).

THE WINDOW'S OWN PREDICATES (the task's literal form, A1 in the probe
B5QS2Scan6s3Probe): compatS63 checks the six slots 0..5 against
atB certLab6 k — atB certLab6 5 is `false` by the default (certLab6 has
the five cert points), so the sixth slot's check IS the p6-silence
clause (the rows' slot 5 carries the p6 bit); pFireS63 reads the
seventh slot, dead on the length-6 rows. So the scan's verdict is the
same as the probe's variant B (the five cert points + the pFire at the
p6 slot) — the two readings coincide.

THE SCALABLE REST GROUPS: restGroups6s3's element set is the SAME as
orTriples6s3's (the certified 6s3 coverage's closure), but the raw
164^3 = 4410944-row enumeration cannot be decided on (the kernel's
eraseDups over 4.41M rows is out of budget). Since the rows are
length-6 Bool lists, there are at most 64 distinct rows: the groups
are computed over the DEDUPED head rows (the probe's measured 34
distinct census rows) — the pair groups (34^2 = 1156 raw rows, the
orTriples6s3 pair level deduped), then the pair groups OR-ed with the
head groups, deduped. Element set = orTriples6s3's: every triple-OR
row = the pair-OR of its first two census rows' head rows with its
third census row's head row (each census row is a head group by the
dedup's membership), and every rest-group element is such a triple-OR
row (a head row IS a census row of some gate). The mem lemma
mem_restGroups6s3 pins every triple-OR row (hence every rest class
member's sig row, by the certified sigRow6s3_restOf) into
restGroups6s3 — the direction the coverage + the scan's extraction
consume. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

/-! ### The rows' getD algebra (the length-5 cert + the p6 slot) -/

/-- getD through an append, in the left part. -/
theorem getD_append_left {α : Type} (A B : List α) (d : α) (k : Nat) (hk : k < A.length) :
    (A ++ B).getD k d = A.getD k d := by
  induction A generalizing k with
  | nil =>
    simp only [List.length_nil] at hk
    exact absurd hk (Nat.not_lt_zero k)
  | cons a t ih =>
    cases k with
    | zero => simp only [List.cons_append, List.getD_cons_zero]
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.cons_append, List.getD_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hk)

/-- getD through an append, in the right part. -/
theorem getD_append_ge {α : Type} (A B : List α) (d : α) (k : Nat) (hk : A.length ≤ k) :
    (A ++ B).getD k d = B.getD (k - A.length) d := by
  induction A generalizing k with
  | nil => simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  | cons a t ih =>
    cases k with
    | zero =>
      simp only [List.length_cons] at hk
      exact absurd hk (by omega)
    | succ k =>
      simp only [List.length_cons] at hk
      have hle : t.length ≤ k := by omega
      simp only [List.cons_append, List.getD_cons_succ, List.length_cons,
        Nat.succ_sub_succ]
      exact ih k hle

/-- getD through a map. -/
theorem getD_map_lt {α β : Type} (l : List α) (f : α → β) (da : α) (d : β) (k : Nat)
    (hk : k < l.length) :
    (l.map f).getD k d = f (l.getD k da) := by
  induction l generalizing k with
  | nil =>
    simp only [List.length_nil] at hk
    exact absurd hk (Nat.not_lt_zero k)
  | cons a t ih =>
    cases k with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih k (Nat.lt_of_succ_lt_succ hk)

theorem cert6s2_length : cert6s2.length = 5 := rfl

theorem cert6s2_map_len (f : List Bool → Bool) : (cert6s2.map f).length = 5 := rfl

/-- The generic row's getD below the cert's length (the five cert slots). -/
theorem rowGetD_lt5 (f : List Bool → Bool) (b : Bool) : ∀ k : Nat, k < 5 →
    (cert6s2.map f ++ [b]).getD k false = f (cert6s2.getD k []) := by
  intro k hk
  rw [getD_append_left _ _ _ k (by rw [cert6s2_map_len f]; exact hk),
    getD_map_lt cert6s2 f [] false k (by rw [cert6s2_length]; exact hk)]

/-- The generic row's getD at the p6 slot (the sixth slot). -/
theorem rowGetD5 (f : List Bool → Bool) (b : Bool) :
    (cert6s2.map f ++ [b]).getD 5 false = b := by
  rw [getD_append_ge _ _ _ 5 (Nat.le_of_eq (cert6s2_map_len f)), cert6s2_map_len f]
  rfl

/-- The generic row's getD at the dead seventh slot. -/
theorem rowGetD6 (f : List Bool → Bool) (b : Bool) :
    (cert6s2.map f ++ [b]).getD 6 false = false := by
  rw [getD_append_ge _ _ _ 6
    (Nat.le_trans (Nat.le_of_eq (cert6s2_map_len f)) (Nat.le_succ 5)),
    cert6s2_map_len f]
  rfl

theorem censusRow6s3_getD_lt5 (g : MidRich) : ∀ k : Nat, k < 5 →
    (censusRow6s3 g).getD k false = midEvalR g (cert6s2.getD k []) :=
  rowGetD_lt5 (fun a => midEvalR g a) (midEvalR g p6)

theorem censusRow6s3_getD5 (g : MidRich) :
    (censusRow6s3 g).getD 5 false = midEvalR g p6 :=
  rowGetD5 (fun a => midEvalR g a) (midEvalR g p6)

theorem censusRow6s3_getD6 (g : MidRich) :
    (censusRow6s3 g).getD 6 false = false :=
  rowGetD6 (fun a => midEvalR g a) (midEvalR g p6)

theorem sigRow6s3_getD_lt5 (r : Ac0Rich) : ∀ k : Nat, k < 5 →
    (sigRow6s3 r).getD k false = evalRich r (cert6s2.getD k []) :=
  rowGetD_lt5 (fun a => evalRich r a) (evalRich r p6)

theorem sigRow6s3_getD5 (r : Ac0Rich) :
    (sigRow6s3 r).getD 5 false = evalRich r p6 :=
  rowGetD5 (fun a => evalRich r a) (evalRich r p6)

theorem sigRow6s3_getD6 (r : Ac0Rich) :
    (sigRow6s3 r).getD 6 false = false :=
  rowGetD6 (fun a => evalRich r a) (evalRich r p6)

theorem certLab6_at5 : atB certLab6 5 = false := rfl

/-! ### The clean Bool beq algebra (the core eq_iff_eq's default
instance synthesis goes through Mathlib's Ord/compare chain, which is
Classical.choice-tainted; these are the choice-free forms) -/

theorem beq63_refl (a : Bool) : (a == a) = true := by
  cases a <;> rfl

theorem beq63_eq {a b : Bool} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact Bool.noConfusion h

theorem beq63_eq_true (a b : Bool) : (a == b) = true ↔ a = b :=
  ⟨fun h => beq63_eq h, fun h => by
    rw [h]
    exact beq63_refl b⟩

/-- The eraseDups membership with the clean instances (the default
synthesis pulls the Mathlib Ord chain; the clean Bool instances are
installed locally). -/
theorem mem_eraseDups63 {a : List Bool} {l : List (List Bool)} (h : a ∈ l) :
    a ∈ l.eraseDups := by
  have : ReflBEq Bool := ⟨@beq63_refl⟩
  have : LawfulBEq Bool := LawfulBEq.mk @beq63_eq
  exact List.mem_eraseDups.mpr h

/-- The cert labels at the cert points (the choice-free form of
Block5qBase's certLab6_at — the same route, with the clean beq). -/
theorem certLab6_at63 (k : Nat) (hk : k < 5) :
    atB certLab6 k = satOfBits (cert6s2.getD k []) := by
  have h := all_atD (fun k => atB certLab6 k == satOfBits (cert6s2.getD k []))
    (List.range 5) 0 certLab6_ok k hk
  rw [range5_getD k hk] at h
  exact (beq63_eq_true _ _).mp h

/-- The mem-to-getD helper (the choice-free form of ProbeMach's
exists_getD_of_mem). -/
theorem exists_getD63 {α : Type} (d : α) : ∀ (l : List α) (x : α), x ∈ l →
    ∃ i, i < l.length ∧ l.getD i d = x := by
  intro l
  induction l with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with hhe | hta
    · refine ⟨0, ?_, ?_⟩
      · simp only [List.length_cons]
        exact Nat.zero_lt_succ t.length
      · simp only [List.getD_cons_zero]
        exact hhe.symm
    · obtain ⟨i, hi, hget⟩ := ih x hta
      refine ⟨i + 1, ?_, ?_⟩
      · simp only [List.length_cons]
        exact Nat.succ_lt_succ hi
      · simp only [List.getD_cons_succ]
        exact hget

/-- The all-from-getD-forall (the choice-free form of ProbeMach's
all_from_getD_forall). -/
theorem all_from_getD63 {α : Type} (P : α → Bool) (d : α) (l : List α)
    (h : ∀ i : Nat, i < l.length → P (l.getD i d) = true) : l.all P = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, hget⟩ := exists_getD63 d l x hx
  rw [← hget]
  exact h i hi

/-! ### The 6s3 window's own scan predicates -/

/-- The 6-point compatibility at the 6s3 window: the OR of the two rows
matches the certificate's labels at the six cert points (the sixth =
`false` by the default: the p6-silence clause). -/
def compatS63 (hs rs : List Bool) : Bool :=
  (List.range 6).all (fun k => (hs.getD k false || rs.getD k false) == atB certLab6 k)

/-- The p-silence at the 6s3 window: the seventh slot (dead on the
length-6 rows; the p6 bit lives in slot 5, inside compatS63's sixth
check). -/
def pFireS63 (hs rs : List Bool) : Bool := hs.getD 6 false || rs.getD 6 false

/-- The compat's split: the five cert points' all && the sixth slot's
check. -/
theorem compatS63_split (hs rs : List Bool) :
    compatS63 hs rs =
      ((List.range 5).all (fun k => (hs.getD k false || rs.getD k false) == atB certLab6 k)
        && ((hs.getD 5 false || rs.getD 5 false) == atB certLab6 5)) := by
  unfold compatS63
  rw [show (List.range 6) = (List.range 5) ++ [5] from by decide, all_append_true']
  simp only [List.all_cons, List.all_nil, Bool.and_true]

/-! ### The groups (the scalable form) -/

/-- The fire-set groups at the 6s3 window: the census rows' distinct sig
rows. -/
def headGroups6s3 : List (List Bool) := (censusClass6.map censusRow6s3).eraseDups

/-- The deduped pair-OR rows at the 6s3 window: the head rows' pairwise
ORs, deduped (34^2 = 1156 raw rows; at most 64 distinct length-6
rows) — the orTriples6s3 pair level, deduped. -/
def pairGroups6s3 : List (List Bool) :=
  (headGroups6s3.flatMap (fun a => headGroups6s3.map (fun b => orRow6s3 a b))).eraseDups

/-- The rest rows' groups at the 6s3 window: the triple-OR closure's
DISTINCT rows — the pair groups OR-ed with the head groups, deduped.
Element set = orTriples6s3's (the certified coverage's closure); the
dedup keeps the decide on budget. -/
def restGroups6s3 : List (List Bool) :=
  (pairGroups6s3.flatMap (fun p => headGroups6s3.map (fun h => orRow6s3 p h))).eraseDups

/-- Every census row at an in-bounds index is a head group. -/
theorem headRow6s3_mem (t : Nat) (ht : t < censusClass6.length) :
    censusRow6s3 (atG censusClass6 t) ∈ headGroups6s3 := by
  have h0 : censusRow6s3 (atG censusClass6 t) ∈ censusClass6.map censusRow6s3 := by
    apply List.mem_map.mpr
    exact ⟨atG censusClass6 t, getD_mem censusClass6 G0 t ht, rfl⟩
  exact mem_eraseDups63 h0

/-- Every pair-OR row of census rows is a pair group. -/
theorem pairRow6s3_mem (i j : Nat) (hi : i < censusClass6.length)
    (hj : j < censusClass6.length) :
    orRow6s3 (censusRow6s3 (atG censusClass6 i)) (censusRow6s3 (atG censusClass6 j))
      ∈ pairGroups6s3 := by
  have h0 : orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j))
      ∈ headGroups6s3.flatMap (fun a => headGroups6s3.map (fun b => orRow6s3 a b)) := by
    apply List.mem_flatMap.mpr
    refine ⟨censusRow6s3 (atG censusClass6 i), headRow6s3_mem i hi, ?_⟩
    apply List.mem_map.mpr
    exact ⟨censusRow6s3 (atG censusClass6 j), headRow6s3_mem j hj, rfl⟩
  exact mem_eraseDups63 h0

/-- Every triple-OR row at in-bounds indices is a rest group (the
direction the coverage + the scan's extraction consume). -/
theorem mem_restGroups6s3 (i j k : Nat) (hi : i < censusClass6.length)
    (hj : j < censusClass6.length) (hk : k < censusClass6.length) :
    orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k))
      ∈ restGroups6s3 := by
  have h0 : orRow6s3 (orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j))) (censusRow6s3 (atG censusClass6 k))
      ∈ pairGroups6s3.flatMap (fun p => headGroups6s3.map (fun h => orRow6s3 p h)) := by
    apply List.mem_flatMap.mpr
    refine ⟨orRow6s3 (censusRow6s3 (atG censusClass6 i))
      (censusRow6s3 (atG censusClass6 j)), ?_, ?_⟩
    · exact pairRow6s3_mem i j hi hj
    · apply List.mem_map.mpr
      exact ⟨censusRow6s3 (atG censusClass6 k), headRow6s3_mem k hk, rfl⟩
  exact mem_eraseDups63 h0

/-! ### The scan -/

/-- The group-level product scan at the 6s3 window: no compatible
p-silent group pair exists. -/
def grpScan6s3 : Bool :=
  headGroups6s3.all (fun hs =>
    restGroups6s3.all (fun rs => !(compatS63 hs rs) || pFireS63 hs rs))

theorem grpScan6s3_true : grpScan6s3 = true := by
  decide

/-! ### The datum's wiring (the composition) -/

/-- The 6s3 rest-class membership: every member is a triple gate at
indices (the class's flatMap+flatMap+map construction). -/
theorem mem_restClass6s3 {rest : Ac0Rich} (h : rest ∈ restClass6s3) :
    ∃ i j k, i < censusClass6.length ∧ j < censusClass6.length ∧
      k < censusClass6.length ∧ restOf6s3 (i, j, k) = rest := by
  unfold restClass6s3 at h
  simp only [List.mem_flatMap] at h
  obtain ⟨i, hi, j, hj, hkx⟩ := h
  rw [List.mem_map] at hkx
  obtain ⟨k, hk, hrk⟩ := hkx
  exact ⟨i, j, k, List.mem_range.mp hi, List.mem_range.mp hj, List.mem_range.mp hk, hrk⟩

/-- The five cert slots' compat at a cert-correct pair: the pair's
circuit evals ARE the labels (the defeats3's route). -/
theorem compatS63_lt5 (g : MidRich) (rest : Ac0Rich)
    (hcorr : B5F.defeats3 cert6s2 (pairCirc g rest)) : ∀ k : Nat, k < 5 →
    (((censusRow6s3 g).getD k false || (sigRow6s3 rest).getD k false)
      == atB certLab6 k) = true := by
  intro k hk
  rw [censusRow6s3_getD_lt5 g k hk, sigRow6s3_getD_lt5 rest k hk, certLab6_at63 k hk]
  have hp := hcorr (cert6s2.getD k []) (pt6_mem k hk)
  rw [B5F.evalRich_pairCirc] at hp
  rw [hp]
  exact (beq63_eq_true _ _).mpr rfl

/-- The five cert slots' compat as the range-5 all (the getD-chained
form). -/
theorem compatS63_head_rest (g : MidRich) (rest : Ac0Rich)
    (hcorr : B5F.defeats3 cert6s2 (pairCirc g rest)) :
    (List.range 5).all (fun k =>
      ((censusRow6s3 g).getD k false || (sigRow6s3 rest).getD k false)
        == atB certLab6 k) = true :=
  all_from_getD63 _ 0 (List.range 5) (fun t ht => by
    have ht5 : t < 5 := by simpa using ht
    rw [range5_getD t ht5]
    exact compatS63_lt5 g rest hcorr t ht5)

/-- The pFire's dead slot at a census-product pair. -/
theorem pFireS63_dead (g : MidRich) (rest : Ac0Rich) :
    pFireS63 (censusRow6s3 g) (sigRow6s3 rest) = false := by
  unfold pFireS63
  rw [censusRow6s3_getD6 g, sigRow6s3_getD6 rest]
  rfl

/-- THE SCAN'S PER-PAIR CONSEQUENCE (the composition's core): every
cert-correct census-product pair's row pair is NOT compatible, hence —
the sixth slot's check being the p6-silence clause — the pair's p6
slots' OR is true. -/
theorem scanPair6s3 (g : MidRich) (rest : Ac0Rich)
    (hg : g ∈ censusClass6) (hrest : rest ∈ restClass6s3)
    (hcorr : B5F.defeats3 cert6s2 (pairCirc g rest))
    (hscan : grpScan6s3 = true) :
    ((censusRow6s3 g).getD 5 false || (sigRow6s3 rest).getD 5 false) = true := by
  obtain ⟨i', j', k', hi', hj', hk', hrst⟩ := mem_restClass6s3 hrest
  have hhead : censusRow6s3 g ∈ headGroups6s3 := by
    apply mem_eraseDups63
    apply List.mem_map.mpr
    exact ⟨g, hg, rfl⟩
  have hrow := sigRow6s3_restOf i' j' k'
  rw [hrst] at hrow
  have hmem : sigRow6s3 rest ∈ restGroups6s3 := by
    rw [hrow]
    exact mem_restGroups6s3 i' j' k' hi' hj' hk'
  have hbody : headGroups6s3.all (fun hs =>
      restGroups6s3.all (fun rs => !(compatS63 hs rs) || pFireS63 hs rs)) = true :=
    hscan
  have h1 := B5L.all_extract
    (fun hs => restGroups6s3.all (fun rs => !(compatS63 hs rs) || pFireS63 hs rs))
    headGroups6s3 hbody (censusRow6s3 g) hhead
  have h2raw := B5L.all_extract
    (fun rs => !(compatS63 (censusRow6s3 g) rs) || pFireS63 (censusRow6s3 g) rs)
    restGroups6s3 h1 (sigRow6s3 rest) hmem
  have h2 : (!(compatS63 (censusRow6s3 g) (sigRow6s3 rest)) ||
      pFireS63 (censusRow6s3 g) (sigRow6s3 rest)) = true := h2raw
  rw [pFireS63_dead g rest, Bool.or_false] at h2
  cases hc : compatS63 (censusRow6s3 g) (sigRow6s3 rest)
  · rw [compatS63_split, compatS63_head_rest g rest hcorr, Bool.true_and,
      certLab6_at5] at hc
    apply Bool.eq_true_of_ne_false
    intro hz
    rw [hz] at hc
    exact Bool.noConfusion hc
  · rw [hc] at h2
    exact Bool.noConfusion h2

/-- **THE PRODUCT DATUM AT n = 6 s = 3, THE EVAL LEVEL (conditional on
the scan truth):** every cert-correct census-product pair errs at the
entering point — the scan truth + the certified coverage
(cover6s3_rows) + the certified row-algebra (sigRow6s3_restOf). -/
theorem prodDodgeFree6s3_eval_of_scan (hscan : grpScan6s3 = true) :
    ∀ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass6 → rest ∈ restClass6s3 →
      richSize rest = 3 → B5F.defeats3 cert6s2 (pairCirc g rest) →
      evalRich (pairCirc g rest) p6 ≠ satOfBits p6 := by
  intro g rest hg hrest _hsize hcorr
  have hfire := scanPair6s3 g rest hg hrest hcorr hscan
  rw [censusRow6s3_getD5 g, sigRow6s3_getD5 rest] at hfire
  rw [B5F.evalRich_pairCirc, hfire, p6_off]
  exact fun hcon => Bool.noConfusion hcon

/-- **THE PRODUCT DATUM AT n = 6 s = 3, THE EVAL LEVEL (PROVEN):** the
scan truth's unconditional form. -/
theorem prodDodgeFree6s3_eval :
    ∀ (g : MidRich) (rest : Ac0Rich), g ∈ censusClass6 → rest ∈ restClass6s3 →
      richSize rest = 3 → B5F.defeats3 cert6s2 (pairCirc g rest) →
      evalRich (pairCirc g rest) p6 ≠ satOfBits p6 :=
  prodDodgeFree6s3_eval_of_scan grpScan6s3_true

end B5Q
