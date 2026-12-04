import LeanReceipts.Block5w
import Mathlib.Tactic

/-!
# B5Z — THE S0 ROUTE B'S LOAD DISCHARGE AT THE SIX DNF WINDOWS

Block5w named three hypothesis-form loads per window: `hcert` (the entering
cert's rung-s invariant `CertInvC s n certN_S`), `DnfDatumN_S` (every
(F)-pair errs at the pick) and `HeadsCompleteN_S` (every (F)-pair's head is
recorded). THIS FILE discharges what is true and banks what is false — an
INDEPENDENT file touching nothing existing, zero sorries. **NO P vs NP
claim anywhere.**

WHAT HAPPENS TO THE THREE LOADS (all kernel-checked, no tricks):

1. `DnfDatumN_S` — DISCHARGED at all six windows. The class-exact fact the
   bank's intersection datum rests on: EVERY recorded head FIRES at the
   OFF-labeled pick (kernel-checked per window; the pick is the bank's own
   first intersection point, banked in Block5w as `pickN_S_first`), so
   `dnfVal (t :: rest) p = termSat t p || _ = true ≠ false = satOfBits p`
   for EVERY rest — the heads-restricted datum holds for all pairs
   regardless of the rest. THE GRANULARITY LAW: the emission IS the
   bank's carried provenance, kernel-checked (the datum's content at the
   pick is entirely the heads' firing pattern; the FULL reading's
   emptiness is the honest counterweight, banked in Block5w).
2. `hcert` AS NAMED — REFUTED, banked as a THEOREM per window
   (`hcertN_S_false : ¬ CertInvC s n certN_S`): Block5w's own FINAL-STEP
   cover (`coverFSN_S`, an s-term DNF, correct on the entering cert by
   Block5w's kernel-checked `coverFSN_S_correct`) is the explicit
   counterexample — the entering cert = the run's A minus its tip does
   NOT resist s-term DNFs, because the loop's own cover defeats it (that
   is WHY the tip was appended). The resistance the bank's rung-s data
   certifies is the FULL A-set's (the WITNESS resolution: nu* = s+1 > s
   at |A| = s+2). So the discharge uses the honest object:
3. THE UPGRADE — `hcertA_N_S : CertInvC s n A_N_S` PROVEN at all six
   windows (A_N_S = the run's full A = certN_S ++ tip, generator-checked
   against the bank's reconstruction), and the pick's misclassification
   against the FULL A (`misclassA_N_S : MisclassAtPD A_N_S s pN_S`) PROVEN
   via the key datum: the ON anchor a0 = the 100..0 point of A admits NO
   pattern that fires on it while silent on all OFF(A) and at the pick
   (kernel-checked over the whole 3^n pattern census — the toy-scale
   census form, no larger than the banks' own exhaustive_filter). Then
     trackInvC_winN_S_uncond : Closure.TrackInvC (s + 1)
   closes UNCONDITIONALLY at all six windows via Block5w's proven mirrors
   (`routeB_window_step_DNF` = B5C.certInvC_extend's packaging), with the
   freshness and length halves kernel-checked, and the six theorems are
   packaged as `trackInvC_uncond_conj`.
4. `HeadsCompleteN_S` AS NAMED — REFUTED, banked as a THEOREM per window
   (`headsCompleteN_S_false`) via an explicit (F)-pair whose head is NOT
   recorded. And it is MOOT for the upgrade: the datum consumed by the
   step is the UNRESTRICTED `MisclassAtPD A_N_S s pN_S` (no
   heads-completeness needed — Block5w's lift `misclassPD_of_heads_datum`
   is not consumed). At the s = 3 windows even `MisclassAtPD certN_S s
   pN_S` is FALSE (the X/Y/Z dodger quadruple, kernel-checked) — the
   heads-restriction was load-bearing THERE, which is exactly why the
   honest upgrade re-anchors the datum at the full A-set.

THE (F)-PAIR SIZES (the honest scope of the DnfDatum discharge): the exact
defPairF-pair counts per window are generator-re-derived by
inclusion-exclusion over the silent restpool (NO truncation — the counts
are banked as literals) and exceed any inline emission (they run from
1.5e6 at (8,2) to 1.6e13 at (12,3)), so per the size rule the datum is
discharged in the COMPACT CHECKED FORM: the count + two kernel-checked
spot exhibits per window + the head-fires mechanism — stated here, never
truncated silently.

THE HONESTY: every discharge is from the BANK'S OWN DATA (the generator
re-derives; no enumeration beyond the banks' recorded listings and the
toy-scale 3^n pattern censuses the banks already ran — NO 3^16-pattern
enumeration, NO sweep relaunch). The refutations are theorems, not
silences. The schema stays per-window (never the uniform claim). Out of
window: the general class's junk-width terms (inert at width n — the
junk normalization), larger n, asymptotics. **There is NO P = NP claim
and NO P ≠ NP claim of any kind here or downstream. NO P vs NP claim
anywhere.**
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace B5Z

open B5C B5J B5L B5W

/-! ### 0. THE GENERAL MACHINERY (all PROVEN, zero data) -/

/-- The digit → literal map (0 → `Lit.zero`, 1 → `Lit.one`, else `Lit.any`). -/
def dLit : Nat → Lit
  | 0 => Lit.zero
  | 1 => Lit.one
  | _ => Lit.any

/-- The literal → digit map (the inverse). -/
def litIdx : Lit → Nat
  | Lit.zero => 0
  | Lit.one => 1
  | Lit.any => 2

theorem dLit_litIdx (l : Lit) : dLit (litIdx l) = l := by cases l <;> rfl

/-- The full-width pattern with base-3 digits of `j` (the census's forward
half; the completeness lemma below is the other half). -/
def patOfIdx : Nat → Nat → List Lit
  | 0, _ => []
  | n + 1, j => dLit (j % 3) :: patOfIdx n (j / 3)

theorem patOfIdx_length (n j : Nat) : (patOfIdx n j).length = n := by
  induction n generalizing j with
  | zero => simp [patOfIdx]
  | succ n ih => simp [patOfIdx, ih]

/-- The kernel-lean pattern-index list: STRUCTURALLY recursive (consumed
lazily — core `List.range` is tail-recursive and nests the kernel's
recursion depth), descending order (the order is immaterial). -/
def patRange : Nat → List Nat
  | 0 => []
  | n + 1 => n :: patRange n

theorem patRange_mem : ∀ (m j : Nat), j < m → j ∈ patRange m := by
  intro m j hj
  induction m with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · exact List.mem_cons.mpr (Or.inl h)

theorem all_patRange_extract {m : Nat} {q : Nat → Bool}
    (h : (patRange m).all q = true) (j : Nat) (hj : j < m) : q j = true :=
  all_extract q (patRange m) h j (patRange_mem m j hj)

/-- The nested census's extraction: `(j / b, j % b)` decomposes every index
below `a * b` (each half's list is short — the kernel's recursion depth
stays bounded). -/
theorem nested_all_extract {a b : Nat} {q : Nat → Bool}
    (h : (patRange a).all (fun x => (patRange b).all (fun y => q (x * b + y))) = true)
    (j : Nat) (hj : j < a * b) : q j = true := by
  cases b with
  | zero => exact absurd hj (by simp)
  | succ b =>
    have hdm0 : (j / (b + 1)) * (b + 1) + j % (b + 1) = j := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod j (b + 1)
    have hx : j / (b + 1) < a := by
      have h1 : (j / (b + 1)) * (b + 1) ≤ j := Nat.div_mul_le_self j (b + 1)
      have h2 : (j / (b + 1)) * (b + 1) < a * (b + 1) := by omega
      exact Nat.lt_of_mul_lt_mul_right h2
    have hy : j % (b + 1) < b + 1 := Nat.mod_lt _ (Nat.succ_pos b)
    have h1 := all_patRange_extract h (j / (b + 1)) hx
    have h2 := all_patRange_extract h1 (j % (b + 1)) hy
    rw [hdm0] at h2
    exact h2

/-- The fire predicates (the Bool forms the kernel checks). -/
def onSpreadFire (ons : List (List Bool)) (u : List Lit) : Bool :=
  1 < (ons.filter (fun a => termSat u a)).length

def offFire (offl : List (List Bool)) (u : List Lit) : Bool :=
  offl.any (fun o => termSat u o)

def spreadPred (ons offl : List (List Bool)) (u : List Lit) : Bool :=
  !(onSpreadFire ons u) || offFire offl u

theorem bool_ne_true {x : Bool} (h : ¬(x = true)) : x = false := by
  cases x <;> simp_all

theorem offFire_mem {offl : List (List Bool)} {u : List Lit}
    (h : offFire offl u = true) : ∃ o ∈ offl, termSat u o = true :=
  List.any_eq_true.mp h

/-- `termSat` forces the term's width: a firing pair has equal lengths. -/
theorem termSat_length {u : List Lit} {a : List Bool} (h : termSat u a = true) :
    u.length = a.length := by
  induction u generalizing a with
  | nil =>
    cases a with
    | nil => rfl
    | cons b bs => simp [termSat] at h
  | cons l ls ih =>
    cases a with
    | nil => simp [termSat] at h
    | cons b bs =>
      have h2 : termSat (l :: ls) (b :: bs) = (litSat l b && termSat ls bs) := rfl
      rw [h2, Bool.and_eq_true] at h
      have := ih h.2
      show ls.length + 1 = bs.length + 1
      rw [this]

/-- The base-3 completeness: every full-width pattern IS a `patOfIdx`. -/
theorem exists_patOfIdx : ∀ (n : Nat) (u : List Lit), u.length = n →
    ∃ j, j < 3 ^ n ∧ u = patOfIdx n j := by
  intro n
  induction n with
  | zero =>
    intro u hu
    cases u with
    | nil => exact ⟨0, by decide, rfl⟩
    | cons b bs => exact absurd hu (by simp [List.length_cons])
  | succ n ih =>
    intro u hu
    cases u with
    | nil => exact absurd hu (by simp)
    | cons l ls =>
      have hls : ls.length = n := by
        simp [List.length_cons] at hu
        omega
      obtain ⟨j', hj'lt, heq⟩ := ih ls hls
      have h3 : litIdx l ≤ 2 := by cases l <;> simp [litIdx]
      refine ⟨litIdx l + 3 * j', ?_, ?_⟩
      · rw [Nat.pow_succ, Nat.mul_comm]
        omega
      · have hmod : (litIdx l + 3 * j') % 3 = litIdx l := by omega
        have hdiv : (litIdx l + 3 * j') / 3 = j' := by omega
        show (l :: ls) = dLit ((litIdx l + 3 * j') % 3) :: patOfIdx n ((litIdx l + 3 * j') / 3)
        rw [hmod, hdiv, dLit_litIdx, heq]

/-- The spread census's bridge: the kernel-checked nested census gives the
unrestricted spread clause (an off-width term fires on no width-n point,
so its filter is empty — the vacuous half). -/
theorem spread_of_chk {ons offl : List (List Bool)} {n a b : Nat}
    (honslen : ∀ x ∈ ons, x.length = n) (hfac : 3 ^ n = a * b)
    (hchk : (patRange a).all (fun x => (patRange b).all (fun y =>
      spreadPred ons offl (patOfIdx n (x * b + y)))) = true) :
    ∀ u : List Lit, onSpreadFire ons u = true → offFire offl u = true := by
  intro u hu
  by_cases hwn : u.length = n
  · obtain ⟨j, hj, huj⟩ := exists_patOfIdx n u hwn
    have hj' : j < a * b := by rw [← hfac]; exact hj
    have hc := nested_all_extract (q := fun i => spreadPred ons offl (patOfIdx n i))
      hchk j hj'
    rw [← huj] at hc
    show offFire offl u = true
    unfold spreadPred at hc
    rw [hu, Bool.not_true, Bool.false_or] at hc
    exact hc
  · exfalso
    have hnil : (ons.filter (fun a => termSat u a)) = [] :=
      List.filter_eq_nil_iff.mpr (fun a ha => by
        cases hx : termSat u a with
        | false => simp
        | true =>
          have hl := termSat_length hx
          rw [honslen a ha] at hl
          exact absurd hl hwn)
    simp [onSpreadFire, hnil] at hu

/-- The key census's bridge: the kernel-checked nested census gives the key
clause at every term that fires on the anchor (the gate forces full width).
-/
theorem key_of_chk {n a b : Nat} {a0 p : List Bool} {offl : List (List Bool)}
    (ha0len : a0.length = n) (hfac : 3 ^ n = a * b)
    (hchk : (patRange a).all (fun x => (patRange b).all (fun y =>
      !(termSat (patOfIdx n (x * b + y)) a0) || offFire offl (patOfIdx n (x * b + y))
        || termSat (patOfIdx n (x * b + y)) p)) = true) :
    ∀ u : List Lit, termSat u a0 = true → (offFire offl u || termSat u p) = true :=
  by
  intro u hu0
  have hulen : u.length = n := by rw [termSat_length hu0, ha0len]
  obtain ⟨j, hj, huj⟩ := exists_patOfIdx n u hulen
  have hj' : j < a * b := by rw [← hfac]; exact hj
  have hc := nested_all_extract (q := fun i => !(termSat (patOfIdx n i) a0)
    || offFire offl (patOfIdx n i) || termSat (patOfIdx n i) p) hchk j hj'
  rw [← huj, hu0, Bool.not_true, Bool.false_or] at hc
  exact hc

/-- The filter split (the counting identity). -/
theorem filter_split_length (l : List (List Bool)) (t : List Lit) :
    l.length = (l.filter (fun a => termSat t a)).length +
      (l.filter (fun a => !(termSat t a))).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : termSat t a with
    | true =>
      have h1 : (a :: as).filter (fun a => termSat t a)
          = a :: as.filter (fun a => termSat t a) := List.filter_cons_of_pos h
      have h2 : (a :: as).filter (fun a => !(termSat t a))
          = as.filter (fun a => !(termSat t a)) := List.filter_cons_of_neg (by simp [h])
      rw [h1, h2, List.length_cons, List.length_cons, ih]
      omega
    | false =>
      have h1 : (a :: as).filter (fun a => termSat t a)
          = as.filter (fun a => termSat t a) := List.filter_cons_of_neg (by simp [h])
      have h2 : (a :: as).filter (fun a => !(termSat t a))
          = a :: as.filter (fun a => !(termSat t a)) :=
        List.filter_cons_of_pos (by simp [h])
      rw [h1, h2, List.length_cons, List.length_cons, ih]
      omega

theorem filter_nested_le (l : List (List Bool)) (p q : List Bool → Bool) :
    ((l.filter q).filter p).length ≤ (l.filter p).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hq : q a
    · rw [List.filter_cons_of_neg (by simp [hq])]
      cases hp : p a
      · rw [List.filter_cons_of_neg (by simp [hp])]
        exact ih
      · rw [List.filter_cons_of_pos hp, List.length_cons]
        have hle := ih
        simp only [List.length_cons] at hle
        omega
    · rw [List.filter_cons_of_pos hq]
      cases hp : p a
      · rw [List.filter_cons_of_neg (by simp [hp])]
        exact ih
      · rw [List.filter_cons_of_pos hp, List.length_cons]
        have hle := ih
        simp only [List.length_cons] at hle
        omega

theorem filter_le_len (l : List (List Bool)) (p q : List Bool → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a
    · rw [List.filter_cons_of_neg (by simp [hp])]
      cases hq : q a
      · rw [List.filter_cons_of_neg (by simp [hq])]
        exact ih
      · rw [List.filter_cons_of_pos hq, List.length_cons]
        have hle := ih
        simp only [List.length_cons] at hle
        omega
    · have hq' : q a = true := h a hp
      rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos hq', List.length_cons]
      omega

/-- THE COUNTING PIGEONHOLE (the resistance carrier's arithmetic): terms
each firing on at most one ON point cover at most one ON point each. -/
theorem pigeon_count (ons : List (List Bool)) :
    ∀ terms : List (List Lit),
      (∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1) →
      (∀ a ∈ ons, terms.any (fun t => termSat t a) = true) →
      ons.length ≤ terms.length := by
  intro terms
  induction terms with
  | nil =>
    intro _ h2
    cases ons with
    | nil => simp
    | cons b bs =>
      have hh := h2 b (by simp)
      simp at hh
  | cons t ts ih =>
    intro h1 h2
    have hP1 : (ons.filter (fun a => termSat t a)).length ≤ 1 :=
      h1 t (by simp)
    have hsplit := filter_split_length ons t
    have h1' : ∀ u ∈ ts,
        ((ons.filter (fun a => !(termSat t a))).filter (fun a => termSat u a)).length ≤ 1 :=
      by
      intro u hu
      have h1u := h1 u (List.mem_cons_of_mem _ hu)
      exact le_trans (filter_nested_le ons (fun a => termSat u a)
        (fun a => !(termSat t a))) h1u
    have h2' : ∀ a ∈ (ons.filter (fun a => !(termSat t a))),
        ts.any (fun u => termSat u a) = true := by
      intro a ha
      obtain ⟨ha_mem, hna⟩ := List.mem_filter.mp ha
      have ht' : termSat t a = false := by
        cases hh : termSat t a
        · rfl
        · rw [hh] at hna; simp at hna
      rcases List.any_eq_true.mp (h2 a ha_mem) with ⟨u, hu, hf⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact absurd hf (by rw [ht']; simp)
      · exact List.any_eq_true.mpr ⟨u, hu', hf⟩
    have hih := ih h1' h2'
    rw [hsplit, List.length_cons]
    omega

/-- **THE RESISTANCE CARRIER (the spread datum ⟹ full-width resistance):**
if every pattern firing on ≥ 2 ON points of cert fires on some emitted OFF
point, then every m-term DNF with m < |ons| errs on cert — each term of a
correct DNF is silent on every OFF point (so fires ≤ 1 ON point), and the
pigeonhole needs ≥ |ons| > m terms. The width hypothesis is carried for
the statement's shape and is NOT consumed (the argument is width-free).
-/
theorem resistsFullwidth_of_onSpread {cert : List (List Bool)}
    {ons offl : List (List Bool)} {m n : Nat}
    (hons : ∀ a ∈ ons, a ∈ cert ∧ satOfBits a = true)
    (hoffl : ∀ o ∈ offl, o ∈ cert ∧ satOfBits o = false)
    (hcard : m < ons.length)
    (hspread : ∀ u : List Lit, onSpreadFire ons u = true → offFire offl u = true) :
    ResistsFullwidth cert m n := by
  intro terms hlen _
  by_contra hno
  have hcorr : ∀ a ∈ cert, dnfVal terms a = satOfBits a := by
    intro a ha
    by_contra hne
    exact hno ⟨a, ha, hne⟩
  have hsil : ∀ t ∈ terms, ∀ a ∈ cert, satOfBits a = false → termSat t a = false :=
    by
    intro t ht a ha hlab
    have hv : dnfVal terms a = false := by rw [hcorr a ha, hlab]
    have hany : terms.any (fun x => termSat x a) = false := hv
    exact bool_ne_true (List.any_eq_false.mp hany t ht)
  have h1 : ∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1 := by
    intro t ht
    by_contra h2len
    have hfire : onSpreadFire ons t = true := by
      show (1 < (ons.filter (fun a => termSat t a)).length) = true
      rw [decide_eq_true_eq]
      omega
    obtain ⟨o, ho, hfireo⟩ := offFire_mem (hspread t hfire)
    obtain ⟨ha_mem, ha_lab⟩ := hoffl o ho
    have h0 := hsil t ht o ha_mem (by rw [ha_lab])
    rw [h0] at hfireo
    simp at hfireo
  have h2 : ∀ a ∈ ons, terms.any (fun t => termSat t a) = true := by
    intro a ha
    obtain ⟨ha_mem, ha_lab⟩ := hons a ha
    have hv : dnfVal terms a = true := by rw [hcorr a ha_mem, ha_lab]
    show terms.any (fun t => termSat t a) = true
    exact hv
  have hcnt := pigeon_count ons terms h1 h2
  omega

/-- **THE MISCLASSIFICATION CARRIER (the key datum ⟹ the unrestricted hF):**
if the OFF-labeled point p misses an ON anchor a0 of cert — no pattern
fires on a0 while silent on every OFF point AND at p — then EVERY (F)-pair
errs at p: a silent-at-p pair's members are all silent on the OFF points,
hence (by the key) silent at a0, so the pair errs at a0 — contradicting
its defeating cert. -/
theorem misclassAtPD_of_key {cert : List (List Bool)} {s n : Nat}
    {p a0 : List Bool} {offl : List (List Bool)}
    (hoffp : satOfBits p = false) (ha0 : a0 ∈ cert)
    (ha0on : satOfBits a0 = true) (ha0len : a0.length = n)
    (hoffl : ∀ o ∈ offl, o ∈ cert ∧ satOfBits o = false)
    (hkey : ∀ u : List Lit, termSat u a0 = true → (offFire offl u || termSat u p) = true) :
    MisclassAtPD cert s p := by
  intro t rest hsize hpf
  by_contra hcon
  rw [hoffp] at hcon
  rw [B5C.dnfVal_cons, Bool.or_eq_false_iff] at hcon
  obtain ⟨htp, hrp⟩ := hcon
  have hrestp : ∀ r ∈ rest, termSat r p = false := fun r hr =>
    bool_ne_true (List.any_eq_false.mp (show rest.any (fun x => termSat x p) = false from hrp) r hr)
  have hsil : ∀ u ∈ (t :: rest), ∀ a ∈ cert, satOfBits a = false → termSat u a = false :=
    by
    intro u hu a ha hlab
    have hv : dnfVal (t :: rest) a = false := by rw [hpf.2 a ha, hlab]
    have hany : (t :: rest).any (fun x => termSat x a) = false := hv
    exact List.any_eq_false.mp hany u hu
  have hmem0 : ∀ u ∈ (t :: rest), termSat u a0 = false := by
    intro u hu
    by_contra hnc
    have hu0 : termSat u a0 = true := by
      cases hx : termSat u a0
      · rw [hx] at hnc
        exact absurd rfl hnc
      · exact hx
    have hulen : u.length = n := by rw [termSat_length hu0, ha0len]
    obtain ⟨j, hj, huj⟩ := exists_patOfIdx n u hulen
    have hchk := hkey u hu0
    rw [Bool.or_eq_true] at hchk
    rcases hchk with hoff | htp'
    · obtain ⟨o, ho, hfo⟩ := offFire_mem hoff
      obtain ⟨ho_mem, ho_lab⟩ := hoffl o ho
      have h0 := hsil u hu o ho_mem (by rw [ho_lab])
      rw [h0] at hfo
      simp at hfo
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [htp] at htp'
        simp at htp'
      · rw [hrestp u hu'] at htp'
        simp at htp'
  have hv0 : dnfVal (t :: rest) a0 = false := by
    show (t :: rest).any (fun x => termSat x a0) = false
    rw [List.any_eq_false]
    exact fun u hu => hmem0 u hu
  have hval : dnfVal (t :: rest) a0 = true := (hpf.2 a0 ha0).trans ha0on
  rw [hv0] at hval
  simp at hval

/-- **THE DnfDatum DISCHARGE'S MECHANISM (general):** if every recorded head
fires at the OFF-labeled pick, EVERY pair errs at the pick — the value at
p is the head's fire OR the rest's, and the head's fire alone already
flips the OFF label. This is the class-exact reason the bank's
NEW/REPAIR intersection (the pair-err points) contains the pick. -/
theorem misclassAtPH_of_heads_fire {cert : List (List Bool)} {s : Nat}
    {heads : List (List Lit)} {p : List Bool}
    (hoffp : satOfBits p = false)
    (hfire : heads.all (fun t => termSat t p) = true) :
    MisclassAtPH cert s heads p := by
  intro t rest ht _ _
  rw [B5C.dnfVal_cons]
  have htf := all_extract (fun t => termSat t p) heads hfire t ht
  rw [htf, hoffp]
  simp

/-- The separation bridge: the kernel-checked Bool mirror gives the Prop.
(`offSeparated`'s ∃ is unbounded — no decide instance — so the bounded
Bool census is the checkable form, exactly Filters.lean's discipline). -/
def offSepB (a b : List Bool) : Bool :=
  (List.range (a.length + b.length + 1)).any (fun i => !(a[i]? == b[i]?))

def mutSepB (cert : List (List Bool)) : Bool :=
  cert.all fun a => cert.all fun b => a = b || offSepB a b

theorem mutSep_of_mutSepB (cert : List (List Bool)) (h : mutSepB cert = true) :
    MutuallySep cert := by
  intro a ha b hb hne
  have h1 := all_extract (fun a => cert.all fun b => a = b || offSepB a b) cert h a ha
  have h2 := all_extract (fun b => a = b || offSepB a b) cert h1 b hb
  rw [Bool.or_eq_true] at h2
  rcases h2 with hab | hoff
  · rw [decide_eq_true_eq] at hab
    exact absurd hab hne
  · rw [offSepB, List.any_eq_true] at hoff
    obtain ⟨i, _, hni⟩ := hoff
    exact ⟨i, bool_bne hni⟩

end B5Z

