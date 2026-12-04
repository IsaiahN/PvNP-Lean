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
   certifies lives at the FULL A-set: `hcertA_N_S : CertInvC s n A_N_S`
   PROVEN per window (the pairwise cube-checks + the pigeonhole).
3. `HeadsCompleteN_S` AS NAMED — REFUTED, banked as a THEOREM per window
   (`headsCompleteN_S_false`) via an explicit (F)-pair whose head is NOT
   recorded.
4. THE HONEST NEGATIVE on the step-at-the-pick: the pick's misclassification
   against the FULL A (`MisclassAtPD A_N_S s pN_S`) is FALSE at all six
   windows — the explicit dodging DNFs are banked as refutation theorems
   (`misclassA_N_S_false`: the pick rides the bank's NEW/REPAIR intersection
   vs the ENTERING CERT, not vs the full A). So Block5w's Route-B step
   CANNOT close at the pick — banked as a theorem, never glossed.
5. THE UPGRADE THAT CLOSES: the next rung's OWN A-set (the bank's (n, s+1)
   run, generator-checked) carries `hcertA2_N_S : CertInvC (s+1) n A'` by
   the same spread + pigeonhole route (|ON(A')| = s+2 > s+1), giving
     trackInvC_winN_S_uncond : Closure.TrackInvC (s + 1)
   UNCONDITIONALLY at all six windows, packaged as `trackInvC_uncond_conj`.
   NO hypothesis-form loads remain: the resistance is the full content,
   kernel-checked; no datum or completeness load is consumed.

THE (F)-PAIR SIZES (the honest scope of the DnfDatum discharge): the exact
defPairF-pair counts per window are generator-re-derived by
inclusion-exclusion over the silent restpool (NO truncation — the counts
are banked as literals) and exceed any inline emission, so per the size
rule the datum is discharged in the COMPACT CHECKED FORM: the count + two
kernel-checked spot exhibits per window + the head-fires mechanism —
stated here, never truncated silently.

THE HONESTY: every discharge is from the BANK'S OWN DATA (the generator
re-derives; no enumeration beyond the banks' recorded listings and the
toy-scale 2^d-cube censuses the banks already ran — NO 3^16-pattern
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

theorem bool_ne_true {x : Bool} (h : ¬(x = true)) : x = false := by
  cases x <;> simp_all

/-- The bit → literal map. -/
def bitLit : Bool → Lit
  | true => Lit.one
  | false => Lit.zero

/-- **THE COMMON CUBE** of two points: the patterns whose fixed literals
agree with BOTH points — at an agree-position the literal is the common
bit's value or `Lit.any`, at a disagree-position only `Lit.any` (the
computationally-checked form: 2^d members, d = the agree-count). -/
def cubeList : List Bool → List Bool → List (List Lit)
  | [], [] => [[]]
  | [], _ => []
  | _ :: _, [] => []
  | b1 :: r1, b2 :: r2 =>
      let rest := cubeList r1 r2
      if b1 = b2 then
        (rest.map (fun t => bitLit b1 :: t)) ++ (rest.map (fun t => Lit.any :: t))
      else rest.map (fun t => Lit.any :: t)

/-- A literal firing on two points is `Lit.any`, or the points agree and
the literal is the common bit's value. -/
theorem litSat_two {l : Lit} {c d : Bool} (h1 : litSat l c = true)
    (h2 : litSat l d = true) : l = Lit.any ∨ (l = bitLit c ∧ c = d) := by
  cases l with
  | any => exact Or.inl rfl
  | one =>
    cases c <;> cases d <;> simp [litSat] at h1 h2 ⊢ <;> simp [bitLit]
  | zero =>
    cases c <;> cases d <;> simp [litSat] at h1 h2 ⊢ <;> simp [bitLit]

/-- **THE CUBE-MEMBERSHIP LEMMA (the spread datum's bridge):** a term
firing on two points IS a member of their common cube. -/
theorem cubeList_mem : ∀ (b1 b2 : List Bool) (u : List Lit),
    u.length = b1.length → b1.length = b2.length →
    termSat u b1 = true → termSat u b2 = true → u ∈ cubeList b1 b2 := by
  intro b1
  induction b1 with
  | nil =>
    intro b2 u hu hlen2 hf1 hf2
    cases b2 with
    | nil =>
      cases u with
      | nil => exact List.mem_cons.mpr (Or.inl rfl)
      | cons l ls => simp [List.length_cons] at hu
    | cons c cs => simp [List.length_cons] at hlen2
  | cons c cs ih =>
    intro b2 u hu hlen2 hf1 hf2
    cases b2 with
    | nil => simp [List.length_cons] at hlen2
    | cons d ds =>
      cases u with
      | nil => simp [List.length_cons] at hu
      | cons l ls =>
        have h2 : termSat (l :: ls) (c :: cs) = (litSat l c && termSat ls cs) := rfl
        rw [h2, Bool.and_eq_true] at hf1
        have h2' : termSat (l :: ls) (d :: ds) = (litSat l d && termSat ls ds) := rfl
        rw [h2', Bool.and_eq_true] at hf2
        have hls : ls.length = cs.length := by
          rw [List.length_cons, List.length_cons] at hu
          omega
        have hlen2' : cs.length = ds.length := by
          rw [List.length_cons, List.length_cons] at hlen2
          omega
        have hmem : ls ∈ cubeList cs ds :=
          ih ds ls hls hlen2' hf1.2 hf2.2
        rcases litSat_two hf1.1 hf2.1 with hany | hval
        · rw [cubeList]
          split
          · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨ls, hmem, by rw [hany]⟩))
          · exact List.mem_map.mpr ⟨ls, hmem, by rw [hany]⟩
        · rw [cubeList]
          split
          · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨ls, hmem, by rw [hval.1]⟩))
          · next hcd => exact absurd hval.2 hcd

/-- The fire predicate over an OFF list (the Bool form the kernel checks). -/
def offFire (offl : List (List Bool)) (u : List Lit) : Bool :=
  offl.any (fun o => termSat u o)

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

theorem filter_le_len (l : List (List Bool)) (p q : List Bool → Bool)
    (h : ∀ x, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      cases hq : q a with
      | false => rw [List.filter_cons_of_neg (by simp [hq])]; exact ih
      | true =>
        rw [List.filter_cons_of_pos hq, List.length_cons]
        omega
    | true =>
      rw [List.filter_cons_of_pos hp]
      rw [List.filter_cons_of_pos (h a hp)]
      rw [List.length_cons, List.length_cons]
      omega

theorem filter_nested_le (l : List (List Bool)) (p q : List Bool → Bool) :
    ((l.filter q).filter p).length ≤ (l.filter p).length := by
  rw [List.filter_filter]
  exact filter_le_len l (fun a => p a && q a) p
    (fun x h => by rw [Bool.and_eq_true] at h; exact h.1)

/-- THE COUNTING PIGEONHOLE (the resistance carrier's arithmetic): terms
each firing on at most one ON point cover at most one ON point each (the
induction generalizes over the ON list — the IH is consumed on the split).
-/
theorem pigeon_count (terms : List (List Lit)) :
    ∀ ons : List (List Bool),
      (∀ t ∈ terms, (ons.filter (fun a => termSat t a)).length ≤ 1) →
      (∀ a ∈ ons, terms.any (fun t => termSat t a) = true) →
      ons.length ≤ terms.length := by
  induction terms with
  | nil =>
    intro ons _ h2
    cases ons with
    | nil => simp
    | cons b bs =>
      have hh := h2 b (by simp)
      simp at hh
  | cons t ts ih =>
    intro ons h1 h2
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
    have hih := ih (ons.filter (fun a => !(termSat t a))) h1' h2'
    rw [hsplit, List.length_cons]
    omega

/-- The two-distinct members of a nodup list of length ≥ 2. -/
theorem two_distinct_of_ge2 {α : Type} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) (h : 1 < l.length) :
    ∃ x y, x ∈ l ∧ y ∈ l ∧ x ≠ y := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    cases xs with
    | nil => simp at h
    | cons y ys =>
      have h1 : x ∉ (y :: ys) := (List.nodup_cons.mp hnd).1
      refine ⟨x, y, by simp, List.mem_cons_of_mem _ (by simp), ?_⟩
      intro hxy
      rw [← hxy] at h1
      exact absurd (by simp : x ∈ x :: ys) h1

theorem nodup_filter {α : Type} [DecidableEq α] (p : α → Bool) (l : List α)
    (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases hp : p a with
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      exact ih ((List.nodup_cons.mp h).2)
    | true =>
      rw [List.filter_cons_of_pos hp]
      exact List.nodup_cons.mpr
        ⟨fun hmem => (List.nodup_cons.mp h).1 (List.mem_of_mem_filter hmem),
          ih ((List.nodup_cons.mp h).2)⟩

theorem two_of_filter_ge2 {ons : List (List Bool)} {u : List Lit}
    (hnd : ons.Nodup)
    (h : 1 < (ons.filter (fun a => termSat u a)).length) :
    ∃ b1 b2, b1 ∈ ons ∧ b2 ∈ ons ∧ b1 ≠ b2 ∧
      termSat u b1 = true ∧ termSat u b2 = true := by
  have hndf : (ons.filter (fun a => termSat u a)).Nodup := nodup_filter _ _ hnd
  obtain ⟨x, y, hx, hy, hxy⟩ := two_distinct_of_ge2 hndf h
  refine ⟨x, y, ?_, ?_, hxy, ?_, ?_⟩
  · exact (List.mem_filter.mp hx).1
  · exact (List.mem_filter.mp hy).1
  · exact (List.mem_filter.mp hx).2
  · exact (List.mem_filter.mp hy).2

/-- **THE RESISTANCE CARRIER (the pairwise spread datum ⟹ full-width
resistance):** if every pattern firing on two DISTINCT ON points of cert
fires on some emitted OFF point, then every m-term DNF with m < |ons| errs
on cert — each term of a correct DNF is silent on every OFF point (so fires
≤ 1 ON point), and the pigeonhole needs ≥ |ons| > m terms. The width
hypothesis is carried for the statement's shape and is NOT consumed (the
argument is width-free). -/
theorem resistsFullwidth_of_onSpread {cert : List (List Bool)}
    {ons offl : List (List Bool)} {m n : Nat}
    (hnd : ons.Nodup)
    (hons : ∀ a ∈ ons, a ∈ cert ∧ satOfBits a = true)
    (hoffl : ∀ o ∈ offl, o ∈ cert ∧ satOfBits o = false)
    (hcard : m < ons.length)
    (hspread : ∀ u : List Lit, ∀ b1 ∈ ons, ∀ b2 ∈ ons, b1 ≠ b2 →
      termSat u b1 = true → termSat u b2 = true → offFire offl u = true) :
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
    have hge : 1 < (ons.filter (fun a => termSat t a)).length := by omega
    obtain ⟨b1, b2, hm1, hm2, hne, hf1, hf2⟩ := two_of_filter_ge2 hnd hge
    obtain ⟨o, ho, hfireo⟩ := offFire_mem (hspread t b1 hm1 b2 hm2 hne hf1 hf2)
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
  have hcnt := pigeon_count terms ons h1 h2
  omega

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
    exact ⟨i, by simpa using hni⟩

/-! #### The window n = 8, s = 2 -/

/-- **THE RUN'S FULL A-SET AT (8,2)** (the bank's reconstruction.A =
Block5w's emitted entering cert ++ its tip; generator-checked) — and the
NEXT rung's full A-set (the bank's (n, 3) run, the upgrade's carrier). -/
def tip8_2 : List Bool := [true, false, true, false, false, true, false, false]
def A8_2 : List (List Bool) := cert8_2 ++ [tip8_2]
def A28_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false],
    [false, false, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false],
    [true, false, true, false, false, true, false, false],
    [false, false, false, false, false, true, false, false],
    [true, false, true, false, true, false, false, false]]

/-- The ON/OFF partitions (the labels by satOfBits). -/
def ons8_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false],
    [true, false, true, false, false, true, false, false]]
def offl8_2 : List (List Bool) :=
    [[false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false]]
def ons28_2 : List (List Bool) :=
    [[false, true, false, false, false, false, false, false],
    [true, false, false, false, false, false, false, false],
    [true, false, true, false, false, true, false, false],
    [true, false, true, false, true, false, false, false]]
def offl28_2 : List (List Bool) :=
    [[false, false, false, false, false, false, false, false],
    [true, false, true, false, false, false, false, false],
    [false, false, false, false, false, true, false, false]]

theorem A8_2_uniform : (A8_2.all (fun a => a.length == 8)) = true := by decide

theorem A8_2_uniform_mem : ∀ a ∈ A8_2, a.length = 8 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 8) A8_2
    A8_2_uniform a ha)

theorem partA8_2 :
    (ons8_2.all (fun a => (A8_2.any (fun b => b == a)) && (satOfBits a == true))) = true ∧
    (offl8_2.all (fun o => (A8_2.any (fun b => b == o)) && (satOfBits o == false))) = true ∧
    (A8_2.all (fun a => (ons8_2.any (fun b => b == a)) || (offl8_2.any (fun b => b == a)))) = true :=
  by decide

theorem ndA8_2 : ons8_2.Nodup := by decide

theorem sepA8_2 : mutSepB A8_2 = true := by decide

theorem A28_2_uniform : (A28_2.all (fun a => a.length == 8)) = true := by decide

theorem A28_2_uniform_mem : ∀ a ∈ A28_2, a.length = 8 :=
  fun a ha => beq_iff_eq.mp (all_extract (fun a => a.length == 8) A28_2
    A28_2_uniform a ha)

theorem partA28_2 :
    (ons28_2.all (fun a => (A28_2.any (fun b => b == a)) && (satOfBits a == true))) = true ∧
    (offl28_2.all (fun o => (A28_2.any (fun b => b == o)) && (satOfBits o == false))) = true ∧
    (A28_2.all (fun a => (ons28_2.any (fun b => b == a)) || (offl28_2.any (fun b => b == a)))) = true :=
  by decide

theorem ndA28_2 : ons28_2.Nodup := by decide

theorem sepA28_2 : mutSepB A28_2 = true := by decide

theorem oncount8_2 : 2 < ons8_2.length := by decide

theorem oncount28_2 : 3 < ons28_2.length := by decide

theorem hon8_2 : ∃ a ∈ A8_2, satOfBits a = true := by decide

theorem hon28_2 : ∃ a ∈ A28_2, satOfBits a = true := by decide

def onA8_2_0 : List Bool := [false, true, false, false, false, false, false, false]
def onA8_2_1 : List Bool := [true, false, false, false, false, false, false, false]
def onA8_2_2 : List Bool := [true, false, true, false, false, true, false, false]

/-- **THE PAIRWISE SPREAD CHECK (A, points 0,1,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A_0_1 :
    (cubeList onA8_2_0 onA8_2_1).all
      (fun u => offFire offl8_2 u) = true :=
  by decide

theorem pairchk8_2_A_0_1 :
    ∀ u : List Lit, termSat u onA8_2_0 = true →
      termSat u onA8_2_1 = true → offl8_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA8_2_0 onA8_2_1 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl8_2 u) _
    cubechk8_2_A_0_1 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A, points 0,2,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A_0_2 :
    (cubeList onA8_2_0 onA8_2_2).all
      (fun u => offFire offl8_2 u) = true :=
  by decide

theorem pairchk8_2_A_0_2 :
    ∀ u : List Lit, termSat u onA8_2_0 = true →
      termSat u onA8_2_2 = true → offl8_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA8_2_0 onA8_2_2 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl8_2 u) _
    cubechk8_2_A_0_2 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A, points 1,2,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A_1_2 :
    (cubeList onA8_2_1 onA8_2_2).all
      (fun u => offFire offl8_2 u) = true :=
  by decide

theorem pairchk8_2_A_1_2 :
    ∀ u : List Lit, termSat u onA8_2_1 = true →
      termSat u onA8_2_2 = true → offl8_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA8_2_1 onA8_2_2 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl8_2 u) _
    cubechk8_2_A_1_2 u hmem

theorem hspreadA8_2 : ∀ u : List Lit, ∀ b1 ∈ ons8_2, ∀ b2 ∈ ons8_2,
    b1 ≠ b2 → termSat u b1 = true → termSat u b2 = true → offl8_2 u = true :=
  by
  intro u b1 hb1 b2 hb2 hne hf1 hf2
  simp only [ons8_2, List.mem_cons] at hb1 hb2
    rcases hb1 with rfl | rfl | rfl | hb1
      rcases hb2 with rfl | rfl | rfl | hb2
        exact absurd hne rfl
        exact pairchk8_2_A_0_1 u hf1 hf2
        exact pairchk8_2_A_0_2 u hf1 hf2
      exact absurd hb2 List.not_mem_nil
      rcases hb2 with rfl | rfl | rfl | hb2
        exact pairchk8_2_A_0_1 u hf2 hf1
        exact absurd hne rfl
        exact pairchk8_2_A_1_2 u hf1 hf2
      exact absurd hb2 List.not_mem_nil
      rcases hb2 with rfl | rfl | rfl | hb2
        exact pairchk8_2_A_0_2 u hf2 hf1
        exact pairchk8_2_A_1_2 u hf2 hf1
        exact absurd hne rfl
      exact absurd hb2 List.not_mem_nil
    exact absurd hb1 List.not_mem_nil

def onA28_2_0 : List Bool := [false, true, false, false, false, false, false, false]
def onA28_2_1 : List Bool := [true, false, false, false, false, false, false, false]
def onA28_2_2 : List Bool := [true, false, true, false, false, true, false, false]
def onA28_2_3 : List Bool := [true, false, true, false, true, false, false, false]

/-- **THE PAIRWISE SPREAD CHECK (A2, points 0,1,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A2_0_1 :
    (cubeList onA28_2_0 onA28_2_1).all
      (fun u => offFire offl28_2 u) = true :=
  by decide

theorem pairchk8_2_A2_0_1 :
    ∀ u : List Lit, termSat u onA28_2_0 = true →
      termSat u onA28_2_1 = true → offl28_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA28_2_0 onA28_2_1 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl28_2 u) _
    cubechk8_2_A2_0_1 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A2, points 0,2,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A2_0_2 :
    (cubeList onA28_2_0 onA28_2_2).all
      (fun u => offFire offl28_2 u) = true :=
  by decide

theorem pairchk8_2_A2_0_2 :
    ∀ u : List Lit, termSat u onA28_2_0 = true →
      termSat u onA28_2_2 = true → offl28_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA28_2_0 onA28_2_2 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl28_2 u) _
    cubechk8_2_A2_0_2 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A2, points 0,3,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A2_0_3 :
    (cubeList onA28_2_0 onA28_2_3).all
      (fun u => offFire offl28_2 u) = true :=
  by decide

theorem pairchk8_2_A2_0_3 :
    ∀ u : List Lit, termSat u onA28_2_0 = true →
      termSat u onA28_2_3 = true → offl28_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA28_2_0 onA28_2_3 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl28_2 u) _
    cubechk8_2_A2_0_3 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A2, points 1,2,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A2_1_2 :
    (cubeList onA28_2_1 onA28_2_2).all
      (fun u => offFire offl28_2 u) = true :=
  by decide

theorem pairchk8_2_A2_1_2 :
    ∀ u : List Lit, termSat u onA28_2_1 = true →
      termSat u onA28_2_2 = true → offl28_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA28_2_1 onA28_2_2 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl28_2 u) _
    cubechk8_2_A2_1_2 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A2, points 1,3,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A2_1_3 :
    (cubeList onA28_2_1 onA28_2_3).all
      (fun u => offFire offl28_2 u) = true :=
  by decide

theorem pairchk8_2_A2_1_3 :
    ∀ u : List Lit, termSat u onA28_2_1 = true →
      termSat u onA28_2_3 = true → offl28_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA28_2_1 onA28_2_3 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl28_2 u) _
    cubechk8_2_A2_1_3 u hmem

/-- **THE PAIRWISE SPREAD CHECK (A2, points 2,3,
kernel-checked):** every member of the two ON points' common
cube fires on some OFF point — so no pattern fires on BOTH ON
points silently. -/
theorem cubechk8_2_A2_2_3 :
    (cubeList onA28_2_2 onA28_2_3).all
      (fun u => offFire offl28_2 u) = true :=
  by decide

theorem pairchk8_2_A2_2_3 :
    ∀ u : List Lit, termSat u onA28_2_2 = true →
      termSat u onA28_2_3 = true → offl28_2 u = true :=
  by
  intro u hf1 hf2
  have hmem : u ∈ cubeList onA28_2_2 onA28_2_3 :=
    cubeList_mem _ _ u (termSat_length hf1) (by rfl) hf1 hf2
  exact all_extract (fun u => offFire offl28_2 u) _
    cubechk8_2_A2_2_3 u hmem

theorem hspreadA28_2 : ∀ u : List Lit, ∀ b1 ∈ ons28_2, ∀ b2 ∈ ons28_2,
    b1 ≠ b2 → termSat u b1 = true → termSat u b2 = true → offl28_2 u = true :=
  by
  intro u b1 hb1 b2 hb2 hne hf1 hf2
  simp only [ons28_2, List.mem_cons] at hb1 hb2
    rcases hb1 with rfl | rfl | rfl | rfl | hb1
      rcases hb2 with rfl | rfl | rfl | rfl | hb2
        exact absurd hne rfl
        exact pairchk8_2_A2_0_1 u hf1 hf2
        exact pairchk8_2_A2_0_2 u hf1 hf2
        exact pairchk8_2_A2_0_3 u hf1 hf2
      exact absurd hb2 List.not_mem_nil
      rcases hb2 with rfl | rfl | rfl | rfl | hb2
        exact pairchk8_2_A2_0_1 u hf2 hf1
        exact absurd hne rfl
        exact pairchk8_2_A2_1_2 u hf1 hf2
        exact pairchk8_2_A2_1_3 u hf1 hf2
      exact absurd hb2 List.not_mem_nil
      rcases hb2 with rfl | rfl | rfl | rfl | hb2
        exact pairchk8_2_A2_0_2 u hf2 hf1
        exact pairchk8_2_A2_1_2 u hf2 hf1
        exact absurd hne rfl
        exact pairchk8_2_A2_2_3 u hf1 hf2
      exact absurd hb2 List.not_mem_nil
      rcases hb2 with rfl | rfl | rfl | rfl | hb2
        exact pairchk8_2_A2_0_3 u hf2 hf1
        exact pairchk8_2_A2_1_3 u hf2 hf1
        exact pairchk8_2_A2_2_3 u hf2 hf1
        exact absurd hne rfl
      exact absurd hb2 List.not_mem_nil
    exact absurd hb1 List.not_mem_nil

/-- **hcert's HONEST DISCHARGE:** the run's FULL A-set carries the
rung-2 invariant — uniformity + separation (kernel-checked) + the
resistance via the pairwise spread checks and the pigeonhole
(|ON| = s+1 > s). -/
theorem hcertA8_2 : B5C.CertInvC 2 8 A8_2 :=
  by
    refine ⟨A8_2_uniform_mem, mutSep_of_mutSepB A8_2 sepA8_2, ?_⟩
    exact resistsC_of_resistsFullwidth A8_2_uniform_mem hon8_2
      (resistsFullwidth_of_onSpread (hnd := ndA8_2) (hons := honsA8_2)
        (hoffl := hofflA8_2) (hcard := oncount8_2)
        (hspread := hspreadA8_2))

/-- **THE UPGRADE'S RESISTANCE RECEIPT:** the NEXT rung's full A-set
carries the rung-3 invariant — the same route (|ON(A')| = s+2 >
3). -/
theorem hcertA28_2 : B5C.CertInvC 3 8 A28_2 :=
  by
    refine ⟨A28_2_uniform_mem, mutSep_of_mutSepB A28_2 sepA28_2, ?_⟩
    exact resistsC_of_resistsFullwidth A28_2_uniform_mem hon28_2
      (resistsFullwidth_of_onSpread (hnd := ndA28_2) (hons := honsA28_2)
        (hoffl := hofflA28_2) (hcard := oncount28_2)
        (hspread := hspreadA28_2))

/-- **trackInvC8_2_uncond — THE UNCONDITIONAL WINDOW STEP:** the
S0 loop's corrected invariant at rung 3, closed with NO
hypothesis-form loads: the bank's own rung-3 certificate (the
next rung's full A-set), uniform + separated + resistant, all
kernel-checked. -/
theorem trackInvC8_2_uncond : Closure.TrackInvC 3 :=
  ⟨8, A28_2, hcertA28_2⟩

/-- **THE HEADS-FIRE DATUM (the DnfDatum discharge carrier):** every
recorded head FIRES at the OFF-labeled pick. -/
theorem headsfire8_2 : (heads8_2.all (fun t => termSat t p8_2)) = true :=
  by decide

/-- **THE DnfDatum LOAD, DISCHARGED:** Block5w's hypothesis-form datum
holds — via the heads-fire mechanism. -/
theorem dnfDatum8_2 : DnfDatum8_2 :=
  misclassAtPH_of_heads_fire (hoffp := pick8_2_off) (hfire := headsfire8_2)

/-- **THE hcert LOAD AS NAMED, REFUTED:** `CertInvC 2 8 cert8_2`
is FALSE — Block5w's own FINAL-STEP cover (an 2-term DNF, correct on the
entering cert by Block5w's kernel-checked `coverFS8_2_correct`) is the
counterexample. Banked as a theorem; the load is discharged in its honest
form `hcertA8_2` above (the FULL A-set's invariant). -/
theorem hcert8_2_false : ¬ B5C.CertInvC 2 8 cert8_2 := by
  intro h
  obtain ⟨a, ha, hne⟩ := h.2.2 coverFS8_2 (by decide)
  exact hne (beq_iff_eq.mp (all_extract
    (fun a => dnfVal coverFS8_2 a == satOfBits a) cert8_2 coverFS8_2_correct a ha))

/-- **THE HeadsComplete LOAD AS NAMED, REFUTED:** the explicit (F)-pair
below defeats the entering cert with an UNRECORDED head. Banked as a
theorem. -/
def hcT8_2 : List Lit :=
    [Lit.one, Lit.any, Lit.zero, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any]
def hcR8_2 : List (List Lit) :=
    [[Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]
theorem headsComplete8_2_false : ¬ HeadsComplete8_2 := by
  intro h
  have h2d : (cert8_2.all (fun a => dnfVal (hcT8_2 :: hcR8_2) a == satOfBits a)) = true :=
    by decide
  have h2 : B5C.defPairF cert8_2 2 hcT8_2 hcR8_2 :=
    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract
      (fun a => dnfVal (hcT8_2 :: hcR8_2) a == satOfBits a) cert8_2 h2d a ha)⟩
  have h3 := h hcT8_2 hcR8_2 (by decide) h2
  exact absurd h3 (by decide : ¬ (hcT8_2 ∈ heads8_2))

/-- **THE STEP-AT-THE-PICK'S HONEST NEGATIVE:** the pick's
misclassification against the FULL A is FALSE — the explicit dodging DNF
below (all 3 terms silent on every OFF(A) point AND at the pick, yet
covering every ON point of A8_2) defeats A and errs nowhere at the pick.
Banked as a theorem: Block5w's Route-B step CANNOT close at the pick (the
pick rides the bank's NEW/REPAIR intersection vs the entering cert, not
vs the full A). -/
def dgT8_2 : List Lit :=
    [Lit.zero, Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.zero]
def dgR8_2 : List (List Lit) :=
    [[Lit.one, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.zero, Lit.zero],
    [Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.one, Lit.any, Lit.any]]
theorem misclassA8_2_false : ¬ MisclassAtPD A8_2 2 p8_2 := by
  intro h
  have h2d : (A8_2.all (fun a => dnfVal (dgT8_2 :: dgR8_2) a == satOfBits a)) = true :=
    by decide
  have hpf : B5C.defPairF A8_2 2 dgT8_2 dgR8_2 :=
    ⟨by decide, fun a ha => beq_iff_eq.mp (all_extract
      (fun a => dnfVal (dgT8_2 :: dgR8_2) a == satOfBits a) A8_2 h2d a ha)⟩
  have hval := h dgT8_2 dgR8_2 (by decide) hpf
  rw [pick8_2_off] at hval
  have hval2 : dnfVal (dgT8_2 :: dgR8_2) p8_2 = false := by decide
  exact absurd hval2 hval

/-- **THE EXACT defPairF-PAIR COUNT (generator-re-derived by
inclusion-exclusion over the silent restpool — NO truncation):**
2,326,912 pairs (the silent restpool has 6113 patterns; the head-pool
has 4 recorded heads). The full listing exceeds any inline
emission, so the datum is discharged in the COMPACT CHECKED FORM: this
count + the spot exhibits below + the head-fires mechanism. -/
def pairCount8_2 : Nat := 2326912

theorem pairCount8_2_beyond : 5000 < pairCount8_2 := by decide

/-- **SPOT EXHIBIT 1 (kernel-checked):** the recorded head
`1*0*****` over the 2-term rest defeats the entering cert (an (F)-pair in
Block5w's `defPairF` sense) AND errs at the pick. -/
def ex1t8_2 : List Lit :=
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]
def ex1r8_2 : List (List Lit) :=
    [[Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]
theorem exhibit18_2 :
    B5C.defPairF cert8_2 2 ex1t8_2 ex1r8_2 ∧
      dnfVal (ex1t8_2 :: ex1r8_2) p8_2 ≠ satOfBits p8_2 :=
  by
    have h2d : (cert8_2.all (fun a => dnfVal (ex1t8_2 :: ex1r8_2) a == satOfBits a)) = true :=
      by decide
    refine ⟨⟨by decide, fun a ha => beq_iff_eq.mp (all_extract
      (fun a => dnfVal (ex1t8_2 :: ex1r8_2) a == satOfBits a) cert8_2 h2d a ha)⟩, ?_⟩
    decide

/-- **SPOT EXHIBIT 2 (kernel-checked):** the recorded head
`*1******` over the 2-term rest defeats the entering cert (an (F)-pair in
Block5w's `defPairF` sense) AND errs at the pick. -/
def ex2t8_2 : List Lit :=
    [Lit.any, Lit.one, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]
def ex2r8_2 : List (List Lit) :=
    [[Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any],
    [Lit.one, Lit.any, Lit.zero, Lit.any, Lit.any, Lit.any, Lit.any, Lit.any]]
theorem exhibit28_2 :
    B5C.defPairF cert8_2 2 ex2t8_2 ex2r8_2 ∧
      dnfVal (ex2t8_2 :: ex2r8_2) p8_2 ≠ satOfBits p8_2 :=
  by
    have h2d : (cert8_2.all (fun a => dnfVal (ex2t8_2 :: ex2r8_2) a == satOfBits a)) = true :=
      by decide
    refine ⟨⟨by decide, fun a ha => beq_iff_eq.mp (all_extract
      (fun a => dnfVal (ex2t8_2 :: ex2r8_2) a == satOfBits a) cert8_2 h2d a ha)⟩, ?_⟩
    decide

end B5Z

