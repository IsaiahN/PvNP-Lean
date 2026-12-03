import LeanReceipts.WeakDual
import Mathlib.Tactic

/-!
# WeakDualExt — the scaled-dual extension of the reusable core (BR3-c-β, piece 4b)

`WeakDual.lean` is the generic counting core for the ALL-1 dual shape (weight ≤ 1 per
core point, every distinct pair of core points carrying an OFF betweenness witness).
Two of this pipeline's instances (the n=12 window's s=10 rung and the n=10 window's
s=12 rung) carry FRACTIONAL dual solutions: halved on a "light" sub-support. Scaling
the weights by 2 keeps them integral (weights 1 and 2), and the load bound doubles:
the counting now needs every admissible term to cover scaled weight ≤ 2, with the
mass comparison 2·s < W. This file is that shape's reusable core, proven once:

1. **The 3-way betweenness** `Btwn3` + the 3-cube-convexity lemma `covers_inter3`
   (the same induction as `covers_inter`, three points). The triple datum: an OFF
   point inside three core points' 3-way co-cube excludes any admissible cube
   covering all three. On binary wires the triple case does not follow from the
   pairwise one — the data supplies it explicitly (the harness banks it per triple).
2. **The scaled load lemma** `wtLoad_le_two`: weight ≤ 2 per point, every HEAVY pair
   (scaled weight sum ≥ 3) pairwise-bracketed, and every light triple (pairwise sums
   ≤ 2, total ≥ 3) carrying a `Btwn3` OFF witness ⇒ every admissible term covers
   scaled weight ≤ 2.
3. **The scaled counting lemma** `weak_dual_counting2`: 2·s < W ⇒ the s-term
   admissible DNF errs on the core — and the packaging `weak_dual_err2_of_cert`.
4. **The unconditional glue** `err_unconditional_of`: the polarity case split that
   turns "every admissible s-term DNF errs" into the receipt form
   `∀ terms, terms.length = s → ∃ a ∈ Aset, dnfVal terms a ≠ satOfBits a`
   (a term covering an OFF member fires there and errs immediately; a term avoiding
   the OFF set is admissible and the counting lemma applies).

Filter-level plan only. **No P vs NP claim and no P ≠ NP claim anywhere; every
definition and lemma here is a FILTER on the receipts, never a claim about SAT or
circuits.**
-/

namespace WeakDual

/-! ## §E1 — the 3-way betweenness and the 3-cube-convexity lemma -/

/-- The 3-way pointwise-between predicate: `o` agrees, per wire, with at least one of
`p`, `q`, `r` (the scaled instances' triple datum: an OFF point in a light triple's
3-way co-cube). -/
inductive Btwn3 : List Bool → List Bool → List Bool → List Bool → Prop where
  | nil : Btwn3 [] [] [] []
  | cons {a b c d : Bool} {as bs cs ds : List Bool} :
      (d = a ∨ d = b ∨ d = c) → Btwn3 as bs cs ds →
      Btwn3 (a :: as) (b :: bs) (c :: cs) (d :: ds)

/-- THE 3-CUBE-CONVEXITY LEMMA: a cube covering three points covers every point that
is 3-way between them — the scaled instances' triple exclusion. -/
theorem covers_inter3 : ∀ (t : List Lit) {p q r o : List Bool},
    covers t p = true → covers t q = true → covers t r = true →
    Btwn3 p q r o → covers t o = true := by
  intro t
  induction t with
  | nil =>
    intro p q r o h1 _ _ h
    cases h with
    | nil => rfl
    | cons _ _ => simp [covers, termSat] at h1
  | cons l ts ih =>
    intro p q r o h1 h2 h3 h
    cases h with
    | nil => simp [covers, termSat] at h1
    | cons hd h' =>
      simp only [covers, termSat] at h1 h2 h3 ⊢
      simp at h1 h2 h3
      obtain ⟨hl1, ht1⟩ := h1
      obtain ⟨hl2, ht2⟩ := h2
      obtain ⟨hl3, ht3⟩ := h3
      rcases hd with rfl | rfl | rfl
      · simp [hl1]
        exact ih ht1 ht2 ht3 h'
      · simp [hl2]
        exact ih ht1 ht2 ht3 h'
      · simp [hl3]
        exact ih ht1 ht2 ht3 h'

/-! ## §E1b — betweenness symmetry (the instances' witness-reuse lemmas) -/

/-- Pairwise betweenness is symmetric in its first two arguments. -/
theorem Btwn_comm {p q o : List Bool} (h : Btwn p q o) : Btwn q p o := by
  induction h with
  | nil => exact Btwn.nil
  | cons h' _ ih =>
    refine Btwn.cons ?_ ih
    rcases h' with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- 3-way betweenness is symmetric in its first two arguments. -/
theorem Btwn3_comm12 {p q r o : List Bool} (h : Btwn3 p q r o) : Btwn3 q p r o := by
  induction h with
  | nil => exact Btwn3.nil
  | cons h' _ ih =>
    refine Btwn3.cons ?_ ih
    rcases h' with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

/-- 3-way betweenness is symmetric in its last two core arguments. -/
theorem Btwn3_comm23 {p q r o : List Bool} (h : Btwn3 p q r o) : Btwn3 p r q o := by
  induction h with
  | nil => exact Btwn3.nil
  | cons h' _ ih =>
    refine Btwn3.cons ?_ ih
    rcases h' with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)

/-! ## §E2 — generic distinct-point extraction from Nodup lists -/

/-- Two distinct members of a Nodup list of length ≥ 2. -/
theorem two_distinct_of_nodup {α : Type} : ∀ (L : List α), L.Nodup → 2 ≤ L.length →
    ∃ p q : α, p ∈ L ∧ q ∈ L ∧ p ≠ q := by
  intro L
  induction L with
  | nil => intro _ h2; simp at h2
  | cons x rest ih =>
    intro hn h2
    have hxr : x ∉ rest := (List.nodup_cons.mp hn).1
    have hne : rest ≠ [] := by
      intro h0
      rw [h0] at h2
      simp at h2
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil rest hne
    exact ⟨x, b, List.mem_cons_self, List.mem_cons_of_mem x hb, fun hxb => hxr (hxb ▸ hb)⟩

/-- Three distinct members of a Nodup list of length ≥ 3. -/
theorem three_distinct_of_nodup {α : Type} : ∀ (L : List α), L.Nodup → 3 ≤ L.length →
    ∃ p q r : α, p ∈ L ∧ q ∈ L ∧ r ∈ L ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  intro L
  induction L with
  | nil => intro _ h3; simp at h3
  | cons x rest ih =>
    intro hn h3
    have hxr : x ∉ rest := (List.nodup_cons.mp hn).1
    have hrest2 : 2 ≤ rest.length := by
      cases rest with
      | nil => simp at h3
      | cons b bs => simp at h3 ⊢; omega
    obtain ⟨b, c, hb, hc, hbc⟩ :=
      two_distinct_of_nodup rest (List.nodup_cons.mp hn).2 hrest2
    refine ⟨x, b, c, List.mem_cons_self, List.mem_cons_of_mem x hb,
      List.mem_cons_of_mem x hc, ?_, ?_, ?_⟩
    · intro hxb
      exact hxr (hxb ▸ hb)
    · intro hxc
      exact hxr (hxc ▸ hc)
    · exact hbc

/-! ## §E3 — the foldl bookkeeping for the scaled bound -/

/-- A foldl sum whose integrand is bounded by k on every member is at most k times
the list's length. -/
theorem foldl_le_length_mul {α : Type} (f : α → Nat) (l : List α) (k : Nat)
    (hf : ∀ a ∈ l, f a ≤ k) : l.foldl (fun acc a => acc + f a) 0 ≤ k * l.length := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    rw [List.foldl_cons, foldl_add_start f tl (0 + f x), List.length_cons, Nat.mul_add]
    have h1 : f x ≤ k := hf x (by simp)
    have h2 := ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
    omega

/-- A foldl scalar-integrand is the scalar times the count. -/
theorem foldl_mul_const {α : Type} (g : α → Nat) (k : Nat) (l : List α) :
    l.foldl (fun acc a => acc + k * g a) 0 = k * l.foldl (fun acc a => acc + g a) 0 := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons,
      foldl_add_start (fun a => k * g a) tl (0 + k * g x),
      foldl_add_start g tl (0 + g x), ih]
    ring

/-- The scaled load decomposes over the weight-1 and weight-2 covered counts. -/
theorem wtLoad_eq_counts (core : List (List Bool)) (wt : List Bool → Nat) (t : List Lit)
    (hw : ∀ a ∈ core, wt a ≤ 2) :
    wtLoad t core wt
      = (core.filter (fun a => covers t a && decide (wt a = 1))).length
        + 2 * (core.filter (fun a => covers t a && decide (wt a = 2))).length := by
  have hcongr : ∀ a ∈ core,
      (if covers t a = true then wt a else 0)
        = (if covers t a && decide (wt a = 1) then 1 else 0)
          + 2 * (if covers t a && decide (wt a = 2) then 1 else 0) := by
    intro a ha
    have hle := hw a ha
    by_cases hc : covers t a = true
    · rcases (by omega : wt a = 0 ∨ wt a = 1 ∨ wt a = 2) with h0 | h1 | h2
      · rw [h0]; simp [hc]
      · rw [h1]; simp [hc]
      · rw [h2]; simp [hc]
    · simp [hc]
  rw [wtLoad, foldl_add_congr core hcongr 0,
    foldl_add_add (fun a => if covers t a && decide (wt a = 1) then 1 else 0)
      (fun a => 2 * (if covers t a && decide (wt a = 2) then 1 else 0)) core,
    foldl_count_eq_filter_length (fun a => covers t a && decide (wt a = 1)) core,
    foldl_mul_const (fun a => if covers t a && decide (wt a = 2) then 1 else 0) 2 core,
    foldl_count_eq_filter_length (fun a => covers t a && decide (wt a = 2)) core]

/-! ## §E4 — the scaled load lemma -/

/-- THE SCALED LOAD LEMMA: weight ≤ 2 per core point, every heavy pair (scaled weight
sum ≥ 3) pairwise-bracketed, and every light triple (pairwise sums ≤ 2, total ≥ 3)
carrying a 3-way OFF witness ⇒ every admissible term covers scaled weight ≤ 2. -/
theorem wtLoad_le_two (core off : List (List Bool)) (wt : List Bool → Nat) (t : List Lit)
    (hn : core.Nodup)
    (hw : ∀ a ∈ core, wt a ≤ 2)
    (hheavy : ∀ p ∈ core, ∀ q ∈ core, p ≠ q → wt p + wt q ≥ 3 → ∃ o ∈ off, Btwn p q o)
    (htri3 : ∀ p ∈ core, ∀ q ∈ core, ∀ r ∈ core, p ≠ q → p ≠ r → q ≠ r →
      wt p + wt q ≤ 2 → wt p + wt r ≤ 2 → wt q + wt r ≤ 2 → wt p + wt q + wt r ≥ 3 →
      ∃ o ∈ off, Btwn3 p q r o)
    (hadm : admissible t off = true) : wtLoad t core wt ≤ 2 := by
  -- the heavy-pair exclusion: two distinct covered points with weight sum ≥ 3
  -- cannot both be covered by an admissible term
  have hheavycontra : ∀ p ∈ core, ∀ q ∈ core, p ≠ q → wt p + wt q ≥ 3 →
      covers t p = true → covers t q = true → False := by
    intro p hp q hq hpq hsum hcovp hcovq
    obtain ⟨o, ho, hbt⟩ := hheavy p hp q hq hpq hsum
    have hcovo : covers t o = true := covers_inter t hcovp hcovq hbt
    have hany : off.any (fun x => covers t x) = true := List.any_eq_true.mpr ⟨o, ho, hcovo⟩
    have hcon : admissible t off = false := by
      simp only [admissible, hany, Bool.not_true]
    rw [hcon] at hadm
    exact Bool.noConfusion hadm
  -- weight-2 covered count ≤ 1
  have hc2 : (core.filter (fun a => covers t a && decide (wt a = 2))).length ≤ 1 := by
    by_contra hge
    have h2 : 2 ≤ (core.filter (fun a => covers t a && decide (wt a = 2))).length := by omega
    obtain ⟨p, q, hpm, hqm, hpq⟩ :=
      two_distinct_of_nodup (core.filter (fun a => covers t a && decide (wt a = 2)))
        (hn.filter (fun a => covers t a && decide (wt a = 2))) h2
    have hp : p ∈ core := (List.mem_filter.mp hpm).1
    have hq : q ∈ core := (List.mem_filter.mp hqm).1
    have hfp := (List.mem_filter.mp hpm).2
    have hfq := (List.mem_filter.mp hqm).2
    simp at hfp hfq
    obtain ⟨hcovp, hw2p⟩ := hfp
    obtain ⟨hcovq, hw2q⟩ := hfq
    exact hheavycontra p hp q hq hpq (by omega) hcovp hcovq
  -- a covered weight-2 point excludes all covered weight-1 points
  have hc2c1 : ∀ p ∈ core, wt p = 2 → covers t p = true →
      ∀ q ∈ core, wt q = 1 → covers t q = false := by
    intro p hp hw2p hcovp q hq hw1q
    have hpq : p ≠ q := by
      intro h0
      subst h0
      omega
    have hcontra := hheavycontra p hp q hq hpq (by omega) hcovp
    cases hcq : covers t q with
    | false => rfl
    | true => exact absurd (hcontra hcq) (by simp)
  -- weight-1 covered count ≤ 2
  have hc1 : (core.filter (fun a => covers t a && decide (wt a = 1))).length ≤ 2 := by
    by_contra hge
    have h3 : 3 ≤ (core.filter (fun a => covers t a && decide (wt a = 1))).length := by omega
    obtain ⟨p, q, r, hpm, hqm, hrm, hpq, hpr, hqr⟩ :=
      three_distinct_of_nodup (core.filter (fun a => covers t a && decide (wt a = 1)))
        (hn.filter (fun a => covers t a && decide (wt a = 1))) h3
    have hpc : p ∈ core := (List.mem_filter.mp hpm).1
    have hqc : q ∈ core := (List.mem_filter.mp hqm).1
    have hrc : r ∈ core := (List.mem_filter.mp hrm).1
    have hfp := (List.mem_filter.mp hpm).2
    have hfq := (List.mem_filter.mp hqm).2
    have hfr := (List.mem_filter.mp hrm).2
    simp at hfp hfq hfr
    obtain ⟨hcovp, hw1p⟩ := hfp
    obtain ⟨hcovq, hw1q⟩ := hfq
    obtain ⟨hcovr, hw1r⟩ := hfr
    obtain ⟨o, ho, hbt⟩ := htri3 p hpc q hqc r hrc hpq hpr hqr
      (by omega) (by omega) (by omega) (by omega)
    have hcovo : covers t o = true := covers_inter3 t hcovp hcovq hcovr hbt
    have hany : off.any (fun x => covers t x) = true := List.any_eq_true.mpr ⟨o, ho, hcovo⟩
    have hcon : admissible t off = false := by
      simp only [admissible, hany, Bool.not_true]
    rw [hcon] at hadm
    exact Bool.noConfusion hadm
  rw [wtLoad_eq_counts core wt t hw]
  by_cases h2z : (core.filter (fun a => covers t a && decide (wt a = 2))).length = 0
  · rw [h2z]
    simp only [Nat.mul_zero, add_zero]
    exact hc1
  · have h2ge : 1 ≤ (core.filter (fun a => covers t a && decide (wt a = 2))).length := by omega
    -- some weight-2 point is covered ⇒ no weight-1 point is covered
    have hc1z : (core.filter (fun a => covers t a && decide (wt a = 1))).length = 0 := by
      by_contra hne
      have h1ge : 1 ≤ (core.filter (fun a => covers t a && decide (wt a = 1))).length := by omega
      have hmem1 : core.filter (fun a => covers t a && decide (wt a = 1)) ≠ [] := by
        intro h0
        rw [h0] at h1ge
        simp at h1ge
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil
        (core.filter (fun a => covers t a && decide (wt a = 1))) hmem1
      have hxc : x ∈ core := (List.mem_filter.mp hx).1
      have hxf := (List.mem_filter.mp hx).2
      simp at hxf
      obtain ⟨hcovx, hw1x⟩ := hxf
      have hmem2 : core.filter (fun a => covers t a && decide (wt a = 2)) ≠ [] := by
        intro h0
        rw [h0] at h2ge
        simp at h2ge
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil
        (core.filter (fun a => covers t a && decide (wt a = 2))) hmem2
      have hpc : p ∈ core := (List.mem_filter.mp hp).1
      have hfp := (List.mem_filter.mp hp).2
      simp at hfp
      obtain ⟨hcovp, hw2p⟩ := hfp
      have := hc2c1 p hpc hw2p hcovp x hxc hw1x
      rw [hcovx] at this
      exact absurd this (by simp)
    have h2le := hc2
    omega

/-! ## §E5 — the scaled counting lemma + the certificate packaging -/

/-- THE SCALED WEAK-DUALITY COUNTING LEMMA: the certificate's core is all ON, every
admissible term covers scaled weight ≤ 2, the term list has length s and consists of
admissible terms, and 2·s < W — then the s-term DNF errs on some core point. -/
theorem weak_dual_counting2 (core off : List (List Bool)) (wt : List Bool → Nat)
    (terms : List (List Lit)) (s : Nat)
    (hadm : ∀ t ∈ terms, admissible t off = true)
    (hload : ∀ t : List Lit, admissible t off = true → wtLoad t core wt ≤ 2)
    (hon : ∀ a ∈ core, satOfBits a = true)
    (hlen : terms.length = s) (hmass : 2 * s < wtMass core wt) :
    ∃ a ∈ core, dnfVal terms a ≠ satOfBits a := by
  by_contra hcon
  have hfire : ∀ a ∈ core, dnfVal terms a = true := by
    intro a ha
    have h1 : dnfVal terms a = satOfBits a := by
      by_contra hne
      exact hcon ⟨a, ha, hne⟩
    rw [h1, hon a ha]
  have hcovered : coveredMass terms core wt = wtMass core wt := by
    simp only [coveredMass, wtMass]
    exact foldl_add_congr core (fun a ha => by simp [hfire a ha]) 0
  have hsum := coveredMass_le_sum core wt terms 0
  have hcap : terms.foldl (fun acc t => acc + wtLoad t core wt) 0 ≤ 2 * terms.length := by
    refine foldl_le_length_mul (fun t => wtLoad t core wt) terms 2 ?_
    intro t ht
    exact hload t (hadm t ht)
  omega

/-- THE SCALED CERTIFICATE (the pipeline's explicit, kernel-checkable data, scaled
shape): the core is all ON, Nodup, weight ≤ 2 per point; every heavy pair carries an
OFF pairwise witness; every light triple (pairwise sums ≤ 2, total ≥ 3) carries an
OFF 3-way witness; 2·s < W. -/
def WeakDualCert2 (off core : List (List Bool)) (wt : List Bool → Nat) (s : Nat) : Prop :=
  (∀ a ∈ core, satOfBits a = true) ∧
  core.Nodup ∧
  (∀ a ∈ core, wt a ≤ 2) ∧
  (∀ p ∈ core, ∀ q ∈ core, p ≠ q → wt p + wt q ≥ 3 → ∃ o ∈ off, Btwn p q o) ∧
  (∀ p ∈ core, ∀ q ∈ core, ∀ r ∈ core, p ≠ q → p ≠ r → q ≠ r →
      wt p + wt q ≤ 2 → wt p + wt r ≤ 2 → wt q + wt r ≤ 2 → wt p + wt q + wt r ≥ 3 →
      ∃ o ∈ off, Btwn3 p q r o) ∧
  2 * s < wtMass core wt

/-- THE SCALED PACKAGING: a certificate + an s-term admissible DNF → the err on the
core. -/
theorem weak_dual_err2_of_cert (off core : List (List Bool)) (wt : List Bool → Nat)
    (s : Nat) (hcert : WeakDualCert2 off core wt s) (terms : List (List Lit))
    (hlen : terms.length = s) (hadm : ∀ t ∈ terms, admissible t off = true) :
    ∃ a ∈ core, dnfVal terms a ≠ satOfBits a := by
  refine weak_dual_counting2 core off wt terms s hadm ?_ hcert.1 hlen hcert.2.2.2.2.2
  intro t hadm'
  exact wtLoad_le_two core off wt t hcert.2.1 hcert.2.2.1 hcert.2.2.2.1 hcert.2.2.2.2.1 hadm'

/-! ## §E6 — the unconditional glue (the receipt form) -/

/-- THE POLARITY GLUE, receipt form: with the certificate's OFF side really OFF, an
s-term DNF errs on the certificate UNCONDITIONALLY — a term covering an OFF member
fires there (true on a false point); if no term does, every term is admissible and
the counting lemma errs on the core. -/
theorem err_unconditional_of (off core : List (List Bool)) (terms : List (List Lit))
    (hoff : AllOff off)
    (herr : (∀ t ∈ terms, admissible t off = true) → ∃ a ∈ core, dnfVal terms a ≠ satOfBits a) :
    ∃ a ∈ off ++ core, dnfVal terms a ≠ satOfBits a := by
  by_cases h : terms.any (fun t => off.any (fun o => covers t o)) = true
  · obtain ⟨t, ht, hinner⟩ := List.any_eq_true.mp h
    obtain ⟨o, ho, hocov⟩ := List.any_eq_true.mp hinner
    refine ⟨o, List.mem_append.mpr (Or.inl ho), ?_⟩
    have hdnf : dnfVal terms o = true := List.any_eq_true.mpr ⟨t, ht, hocov⟩
    rw [hdnf, hoff o ho]
    simp
  · have hadm : ∀ t ∈ terms, admissible t off = true := by
      intro t ht
      simp only [admissible]
      have hanyfalse : off.any (fun x => covers t x) = false := by
        rw [List.any_eq_false]
        intro x hx hcov
        exact absurd (List.any_eq_true.mpr ⟨t, ht, List.any_eq_true.mpr ⟨x, hx, hcov⟩⟩) h
      simp [hanyfalse]
    obtain ⟨a, ha, hne⟩ := herr hadm
    exact ⟨a, List.mem_append.mpr (Or.inr ha), hne⟩

end WeakDual
