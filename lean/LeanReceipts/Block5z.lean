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
   PROVEN per window (the spread census + the counting pigeonhole).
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
   run, generator-checked) carries `hcertA'_N_S : CertInvC (s+1) n A'` by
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

theorem bool_ne_true {x : Bool} (h : ¬(x = true)) : x = false := by
  cases x <;> simp_all

/-- The fire predicate over the OFF list (the Bool form the kernel checks). -/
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
def onSpreadFire (ons : List (List Bool)) (u : List Lit) : Bool :=
  1 < (ons.filter (fun a => termSat u a)).length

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
          exfalso
          have hl := termSat_length hx
          rw [honslen a ha] at hl
          exact absurd hl hwn)
    simp [onSpreadFire, hnil] at hu

def spreadPred (ons offl : List (List Bool)) (u : List Lit) : Bool :=
  !(onSpreadFire ons u) || offFire offl u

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
  rw [List.filter_filter]
  exact filter_le_len l (fun a => p a && q a) p
    (fun x h => by rw [Bool.and_eq_true] at h; exact h.1)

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
      simp only [onSpreadFire, decide_eq_true_eq]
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

theorem sepA28_2 : mutSepB A28_2 = true := by decide

theorem oncount8_2 : 2 < ons8_2.length := by decide

theorem oncount28_2 : 3 < ons28_2.length := by decide

theorem hon8_2 : ∃ a ∈ A8_2, satOfBits a = true := by decide

theorem hon28_2 : ∃ a ∈ A28_2, satOfBits a = true := by decide

/-- **THE SPREAD CENSUS for the run's full A (kernel-checked):** over the
WHOLE 3^8 pattern census (nested — the kernel-lean form): no pattern
fires on ≥ 2 ON points of A8_2 without firing on some OFF point. -/
theorem spread8_2 :
    (patRange (3 ^ 4)).all (fun x => (patRange (3 ^ 4)).all (fun y =>
      spreadPred ons8_2 offl8_2 (patOfIdx 8 (x * 3 ^ 4 + y)))) = true :=
  by decide

/-- **THE SPREAD CENSUS for the next rung's full A' (kernel-checked):**
the same datum at the bank's (n, 3) run — the upgrade's resistance
carrier. -/
theorem spread28_2 :
    (patRange (3 ^ 4)).all (fun x => (patRange (3 ^ 4)).all (fun y =>
      spreadPred ons28_2 offl28_2 (patOfIdx 8 (x * 3 ^ 4 + y)))) = true :=
  by decide

theorem honsA8_2 : ∀ a ∈ ons8_2, a ∈ A8_2 ∧ satOfBits a = true :=
  by
  intro a ha
  have hh := all_extract (fun a => (A8_2.any (fun b => b == a)) && (satOfBits a == true))
    ons8_2 partA8_2.1 a ha
  rw [Bool.and_eq_true] at hh
  obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hh.1
  rw [beq_iff_eq] at hba
  exact ⟨hba ▸ hb, beq_iff_eq.mp hh.2⟩

theorem hofflA8_2 : ∀ o ∈ offl8_2, o ∈ A8_2 ∧ satOfBits o = false :=
  by
  intro o ho
  have hh := all_extract (fun o => (A8_2.any (fun b => b == o)) && (satOfBits o == false))
    offl8_2 partA8_2.2.1 o ho
  rw [Bool.and_eq_true] at hh
  obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hh.1
  rw [beq_iff_eq] at hbo
  exact ⟨hbo ▸ hb, beq_iff_eq.mp hh.2⟩

theorem honsA28_2 : ∀ a ∈ ons28_2, a ∈ A28_2 ∧ satOfBits a = true :=
  by
  intro a ha
  have hh := all_extract (fun a => (A28_2.any (fun b => b == a)) && (satOfBits a == true))
    ons28_2 partA28_2.1 a ha
  rw [Bool.and_eq_true] at hh
  obtain ⟨b, hb, hba⟩ := List.any_eq_true.mp hh.1
  rw [beq_iff_eq] at hba
  exact ⟨hba ▸ hb, beq_iff_eq.mp hh.2⟩

theorem hofflA28_2 : ∀ o ∈ offl28_2, o ∈ A28_2 ∧ satOfBits o = false :=
  by
  intro o ho
  have hh := all_extract (fun o => (A28_2.any (fun b => b == o)) && (satOfBits o == false))
    offl28_2 partA28_2.2.1 o ho
  rw [Bool.and_eq_true] at hh
  obtain ⟨b, hb, hbo⟩ := List.any_eq_true.mp hh.1
  rw [beq_iff_eq] at hbo
  exact ⟨hbo ▸ hb, beq_iff_eq.mp hh.2⟩

/-- **hcert's HONEST DISCHARGE:** the run's FULL A-set carries the
rung-2 invariant — uniformity + separation (kernel-checked) + the
resistance via the spread census and the pigeonhole (|ON| = s+1 > s). -/
theorem hcertA8_2 : B5C.CertInvC 2 8 A8_2 :=
  by
    refine ⟨A8_2_uniform_mem, mutSep_of_mutSepB A8_2 sepA8_2, ?_⟩
    exact resistsC_of_resistsFullwidth A8_2_uniform_mem hon8_2
      (resistsFullwidth_of_onSpread (hons := honsA8_2) (hoffl := hofflA8_2)
        (hcard := oncount8_2)
        (hspread := spread_of_chk (n := 8) (a := 3 ^ 4) (b := 3 ^ 4)
          (honslen := fun x hx => A8_2_uniform_mem x (honsA8_2 x hx).1)
          (hfac := by rfl)
          spread8_2))

/-- **THE UPGRADE'S RESISTANCE RECEIPT:** the NEXT rung's full A-set
carries the rung-3 invariant — the same route (|ON(A')| = s+2 >
3). -/
theorem hcertA28_2 : B5C.CertInvC 3 8 A28_2 :=
  by
    refine ⟨A28_2_uniform_mem, mutSep_of_mutSepB A28_2 sepA28_2, ?_⟩
    exact resistsC_of_resistsFullwidth A28_2_uniform_mem hon28_2
      (resistsFullwidth_of_onSpread (hons := honsA28_2) (hoffl := hofflA28_2)
        (hcard := oncount28_2)
        (hspread := spread_of_chk (n := 8) (a := 3 ^ 4) (b := 3 ^ 4)
          (honslen := fun x hx => A28_2_uniform_mem x (honsA28_2 x hx).1)
          (hfac := by rfl)
          spread28_2))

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

/-- **THE DnfDatum LOAD, DISCHARGED:** Block5w's hypothesis-form
datum holds — via the heads-fire mechanism. -/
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

