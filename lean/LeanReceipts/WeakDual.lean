import LeanReceipts.Statement
import Mathlib.Tactic

/-!
# WeakDual — the weak-duality counting pipeline's reusable core (BR3-c-β, piece 4)

The pricing document `record/data/bridge_br3cd_pricing_paper_form.md` §2(b) states the
pipeline's four pieces; this file is piece 4, the GENERIC COUNTING LEMMA proven once and
reused at every rung (the first instance target: n = 14, s = 32, the τ(14) ≥ 33 edge).

The pipeline's shape, in this file's vocabulary:

1. **The certificate**: an OFF set `off` (the A-set's OFF side), an ON core
   `core : List (List Bool)` with weights `wt : List Bool → Nat` (at the instances:
   weight 1 on the small ON core, 0 elsewhere — the rows' `sep` lists), total mass
   `W = wtMass core wt`.
2. **The polarity** (the resistance clause): `dnfVal terms a = terms.any (fun t => termSat t a)`
   — a DNF FIRES on every point its term-cubes contain. A term-cube containing an OFF
   cert point fires there, and `dnfVal ≠ satOfBits` there — so a correct DNF's terms must
   avoid the OFF set: `admissible t off` (`Dual.admissible` in Block0, restated here).
3. **The load lemma's kernel-checkable form (piece 3's shape)**: for each pair of core
   points an explicit OFF WITNESS `o` inside their co-cube (`Btwn p q o`: `o` agrees with
   `p` or with `q` on every wire). The cube-convexity lemma `covers_inter` (Block2 §5's
   `termSat_inter`, restated inline) turns each triple (p, q, o) into: any term covering
   both p and q covers o, hence errs on an OFF point, hence is NOT admissible. Finitely
   many triples, each a per-wire check at the instance.
4. **THE COUNTING LEMMA (this file's core, proven once)**: if every admissible term
   covers weight ≤ 1 (directly, or derived from the pairwise witnesses), then s terms
   cover mass ≤ s < W, so some ON core point is unfired by the whole s-term DNF — that
   point is the err: `dnfVal terms a ≠ satOfBits a`.

The instance scaffolding is `WeakDualCert` + `weak_dual_err_of_cert`: the shape the
harness's output fills (the weight list, the pair-witness triples, the mass arithmetic —
all explicit data, kernel-checked).

Filter-level plan only. **No P vs NP claim and no P ≠ NP claim anywhere; every
definition and lemma here is a FILTER on the receipts, never a claim about SAT or
circuits.**
-/

namespace WeakDual

/-! ## §0 — the vocabulary (Statement's terms; Block0's `Dual.covers`/`Dual.admissible`
restated so this file imports only `Statement` + `Mathlib.Tactic`) -/

/-- A cube covers the point (`Dual.covers` in Block0: `termSat t p`). -/
def covers (t : List Lit) (p : List Bool) : Bool := termSat t p

/-- A cube is admissible for the OFF set: it covers NO OFF point (`Dual.admissible`
in Block0). A term covering an OFF cert point FIRES there — the DNF then says TRUE on
an OFF point, the err — so such a term cannot appear in a correct DNF. -/
def admissible (t : List Lit) (off : List (List Bool)) : Bool :=
  !(off.any (fun o => covers t o))

/-- The certificate's OFF-side consistency datum: every OFF member is really OFF. -/
def AllOff (off : List (List Bool)) : Prop := ∀ o ∈ off, satOfBits o = false

/-! ## §1 — the betweenness predicate and THE CUBE-CONVEXITY LEMMA
(Block2 §5's `LitBetween`/`termSat_inter`, restated inline so the heavy Block2 import
is not needed; the proof is Block2's verbatim) -/

/-- The pointwise-between predicate: `o` sits between `p` and `q` positionwise —
every wire of `o` agrees with `p` or with `q` (the per-wire check of piece 3). -/
inductive Btwn : List Bool → List Bool → List Bool → Prop where
  | nil : Btwn [] [] []
  | cons {a b c : Bool} {as bs cs : List Bool} :
      (c = a ∨ c = b) → Btwn as bs cs → Btwn (a :: as) (b :: bs) (c :: cs)

/-- THE CUBE-CONVEXITY LEMMA: a cube covering two points covers every point between
them — the co-cube's points are all inside any cube containing both endpoints. -/
theorem covers_inter : ∀ (t : List Lit) {q q' o : List Bool},
    covers t q = true → covers t q' = true → Btwn q q' o → covers t o = true := by
  intro t
  induction t with
  | nil =>
    intro q q' o h1 _ h
    cases h with
    | nil => rfl
    | cons _ _ => simp [covers, termSat] at h1
  | cons l ts ih =>
    intro q q' o h1 h2 h
    cases h with
    | nil => simp [covers, termSat] at h1
    | cons hc h' =>
      simp only [covers, termSat] at h1 h2 ⊢
      simp at h1 h2
      obtain ⟨hl1, ht1⟩ := h1
      obtain ⟨hl2, ht2⟩ := h2
      rcases hc with rfl | rfl
      · simp [hl1]
        exact ih ht1 ht2 h'
      · simp [hl2]
        exact ih ht1 ht2 h'

/-! ## §2 — the mass bookkeeping (List foldl sums over the core) -/

/-- The weight a cube picks up from the core: the sum of the weights of the core
points it covers. -/
def wtLoad (t : List Lit) (core : List (List Bool)) (wt : List Bool → Nat) : Nat :=
  core.foldl (fun acc a => acc + if covers t a = true then wt a else 0) 0

/-- The certificate's total mass W. -/
def wtMass (core : List (List Bool)) (wt : List Bool → Nat) : Nat :=
  core.foldl (fun acc a => acc + wt a) 0

/-- The mass the DNF actually fires on: each core point counted once
(the integrand reads `dnfVal terms a` directly — the pipeline's err form). -/
def coveredMass (terms : List (List Lit)) (core : List (List Bool)) (wt : List Bool → Nat) : Nat :=
  core.foldl (fun acc a => acc + if dnfVal terms a = true then wt a else 0) 0

/-- The DNF's cons step: `dnfVal (t :: ts) a = termSat t a || dnfVal ts a`. -/
theorem dnfVal_cons (t : List Lit) (ts : List (List Lit)) (a : List Bool) :
    dnfVal (t :: ts) a = (termSat t a || dnfVal ts a) := by
  simp [dnfVal]

/-- foldl sums agree when the integrands agree on the list's members. -/
theorem foldl_add_congr {α : Type} {f g : α → Nat} (l : List α)
    (h : ∀ a ∈ l, f a = g a) : ∀ (n : Nat),
    l.foldl (fun acc a => acc + f a) n = l.foldl (fun acc a => acc + g a) n := by
  induction l with
  | nil => intro _; rfl
  | cons x tl ih =>
    intro n
    rw [List.foldl_cons, List.foldl_cons, h x (by simp),
      ih (fun a ha => h a (List.mem_cons_of_mem x ha)) (n + g x)]

/-- A foldl sum from a nonzero start is the start plus the sum from 0. -/
theorem foldl_add_start {α : Type} (f : α → Nat) (l : List α) : ∀ (n : Nat),
    l.foldl (fun acc a => acc + f a) n = n + l.foldl (fun acc a => acc + f a) 0 := by
  induction l with
  | nil => intro _; rfl
  | cons x tl ih =>
    intro n
    rw [List.foldl_cons, List.foldl_cons, ih (n + f x), ih (0 + f x)]
    simp
    omega

/-- foldl sums respect pointwise ≤ of the integrands. -/
theorem foldl_add_le {α : Type} {f g : α → Nat} (l : List α)
    (h : ∀ a ∈ l, f a ≤ g a) : ∀ (n : Nat),
    l.foldl (fun acc a => acc + f a) n ≤ l.foldl (fun acc a => acc + g a) n := by
  induction l with
  | nil => intro n; exact Nat.le_refl n
  | cons x tl ih =>
    intro n
    rw [List.foldl_cons, List.foldl_cons,
      foldl_add_start f tl (n + f x), foldl_add_start g tl (n + g x)]
    have hx : f x ≤ g x := h x (by simp)
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem x ha)) 0
    omega

/-- foldl sums distribute over a pointwise-sum integrand. -/
theorem foldl_add_add {α : Type} (f g : α → Nat) (l : List α) :
    l.foldl (fun acc a => acc + (f a + g a)) 0
      = l.foldl (fun acc a => acc + f a) 0 + l.foldl (fun acc a => acc + g a) 0 := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
      foldl_add_start (fun a => f a + g a) tl (0 + (f x + g x)),
      foldl_add_start f tl (0 + f x), foldl_add_start g tl (0 + g x), ih]
    omega

/-- A foldl count integrand is the filter's length. -/
theorem foldl_count_eq_filter_length {α : Type} (p : α → Bool) (l : List α) :
    l.foldl (fun acc a => acc + if p a = true then 1 else 0) 0 = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x tl ih =>
    cases hp : p x with
    | true =>
      rw [List.foldl_cons, hp, List.filter_cons_of_pos hp,
        foldl_add_start (fun a => if p a = true then 1 else 0) tl
          (0 + if true = true then 1 else 0), ih]
      simp
      omega
    | false =>
      rw [List.foldl_cons, List.filter_cons_of_neg (by simp [hp]),
        foldl_add_start (fun a => if p a = true then 1 else 0) tl
          (0 + if p x = true then 1 else 0), ih]
      simp [hp]

/-- A foldl sum of an integrand bounded by 1 is at most the list's length. -/
theorem foldl_le_length {α : Type} (f : α → Nat) (l : List α)
    (hf : ∀ a ∈ l, f a ≤ 1) : l.foldl (fun acc a => acc + f a) 0 ≤ l.length := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    rw [List.foldl_cons, foldl_add_start f tl (0 + f x), List.length_cons]
    have h1 : f x ≤ 1 := hf x (by simp)
    have h2 := ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
    omega

/-- A foldl whose integrand is 0 on every member accumulates 0. -/
theorem foldl_add_zero {α : Type} (l : List α) :
    l.foldl (fun acc _a => acc + 0) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons _x tl ih =>
    rw [List.foldl_cons, foldl_add_start (fun _ => (0 : Nat)) tl (0 + 0), ih]

/-- THE COVERED-MASS BOUND: the mass a term-list's DNF fires on is at most the sum of
the terms' individual loads (each core point counted once on the left, with
multiplicity on the right). -/
theorem coveredMass_le_sum (core : List (List Bool)) (wt : List Bool → Nat) :
    ∀ (terms : List (List Lit)) (n : Nat), coveredMass terms core wt
      ≤ terms.foldl (fun acc t => acc + wtLoad t core wt) n := by
  intro terms
  induction terms with
  | nil =>
    intro n
    have hc0 : coveredMass [] core wt = 0 := by
      simp only [coveredMass, dnfVal, List.any_nil]
      show core.foldl (fun acc a => acc + 0) 0 = 0
      exact foldl_add_zero core
    rw [hc0]
    exact Nat.zero_le _
  | cons t ts ih =>
    intro n
    have hpoint : ∀ a ∈ core, (if dnfVal (t :: ts) a = true then wt a else 0)
        ≤ (if covers t a = true then wt a else 0)
          + (if dnfVal ts a = true then wt a else 0) := by
      intro a _
      rw [dnfVal_cons]
      simp only [covers]
      by_cases h1 : termSat t a = true <;> by_cases h2 : dnfVal ts a = true <;>
        simp [h1, h2]
    have hstep : coveredMass (t :: ts) core wt
        ≤ wtLoad t core wt + coveredMass ts core wt := by
      have h1 := foldl_add_le core hpoint 0
      rw [foldl_add_add (fun a => if covers t a = true then wt a else 0)
        (fun a => if dnfVal ts a = true then wt a else 0) core] at h1
      exact h1
    rw [List.foldl_cons, foldl_add_start (fun u => wtLoad u core wt) ts (n + wtLoad t core wt)]
    have h0 := ih 0
    omega

/-! ## §3 — THE COUNTING LEMMA, form (a): the direct ≤ 1-per-admissible-term hypothesis -/

/-- THE WEAK-DUALITY COUNTING LEMMA (piece 4, form (a)): the certificate's core is all
ON, every ADMISSIBLE term covers weight ≤ 1, the term list has length s and consists of
admissible terms (the resistance clause: a correct DNF's terms avoid the OFF set), and
the mass W exceeds s — then the s-term DNF errs on some core point:
`dnfVal terms a ≠ satOfBits a` (the core point is ON, so an unfired point is the err). -/
theorem weak_dual_counting (core off : List (List Bool)) (wt : List Bool → Nat)
    (terms : List (List Lit)) (s : Nat)
    (hadm : ∀ t ∈ terms, admissible t off = true)
    (hload : ∀ t : List Lit, admissible t off = true → wtLoad t core wt ≤ 1)
    (hon : ∀ a ∈ core, satOfBits a = true)
    (hlen : terms.length = s) (hmass : s < wtMass core wt) :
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
  have hcap : terms.foldl (fun acc t => acc + wtLoad t core wt) 0 ≤ terms.length := by
    refine foldl_le_length (fun t => wtLoad t core wt) terms ?_
    intro t ht
    exact hload t (hadm t ht)
  omega

/-! ## §4 — the pairwise-witness form (b): the load lemma's data shape (piece 3) -/

/-- From a filter of length ≥ 2 over a Nodup core: two DISTINCT covered core points. -/
theorem two_distinct_covered (core : List (List Bool)) (t : List Lit) (hn : core.Nodup)
    (h2 : 2 ≤ (core.filter (fun a => covers t a)).length) :
    ∃ p q : List Bool, p ∈ core ∧ q ∈ core ∧ covers t p = true ∧ covers t q = true ∧ p ≠ q := by
  have hf : (core.filter (fun a => covers t a)).Nodup := hn.filter (fun a => covers t a)
  cases h : core.filter (fun a => covers t a) with
  | nil =>
    rw [h] at h2
    simp at h2
  | cons x rest =>
    rw [h] at hf h2
    have hxr : x ∉ rest := (List.nodup_cons.mp hf).1
    have hne : rest ≠ [] := by
      intro h0
      rw [h0] at h2
      simp at h2
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil rest hne
    have hx1 : x ∈ core.filter (fun a => covers t a) := by
      rw [h]; exact List.mem_cons_self
    have hb1 : b ∈ core.filter (fun a => covers t a) := by
      rw [h]; exact List.mem_cons_of_mem x hb
    refine ⟨x, b, (List.mem_filter.mp hx1).1, (List.mem_filter.mp hb1).1,
      (List.mem_filter.mp hx1).2, (List.mem_filter.mp hb1).2, ?_⟩
    intro hxb
    rw [hxb] at hxr
    exact hxr hb

/-- THE PAIR-EXCLUSION (piece 3's per-triple content): a term covering two DISTINCT
core points that bracket an OFF point errs there, so it is NOT admissible — hence an
admissible term covers at most one core point value. -/
theorem covers_at_most_one_of_pairs (core off : List (List Bool)) (t : List Lit)
    (hpair : ∀ p ∈ core, ∀ q ∈ core, p ≠ q → ∃ o ∈ off, Btwn p q o)
    (hadm : admissible t off = true)
    (p : List Bool) (hp : p ∈ core) (hcovp : covers t p = true)
    (q : List Bool) (hq : q ∈ core) (hcovq : covers t q = true) : p = q := by
  by_contra hne
  obtain ⟨o, ho, hbt⟩ := hpair p hp q hq hne
  have hcovo : covers t o = true := covers_inter t hcovp hcovq hbt
  have hany : off.any (fun x => covers t x) = true := List.any_eq_true.mpr ⟨o, ho, hcovo⟩
  have hcontra : admissible t off = false := by
    simp only [admissible, hany, Bool.not_true]
  rw [hcontra] at hadm
  exact Bool.noConfusion hadm

/-- THE LOAD LEMMA, the pairwise-witness form (b → the ≤ 1 form): with the pair
witnesses for every distinct pair of the Nodup core and weight ≤ 1 per core point,
every admissible term covers weight ≤ 1. -/
theorem wtLoad_le_one_of_pairs (core off : List (List Bool)) (wt : List Bool → Nat) (t : List Lit)
    (hn : core.Nodup) (hw1 : ∀ a ∈ core, wt a ≤ 1)
    (hpair : ∀ p ∈ core, ∀ q ∈ core, p ≠ q → ∃ o ∈ off, Btwn p q o)
    (hadm : admissible t off = true) : wtLoad t core wt ≤ 1 := by
  have hcount : core.foldl (fun acc a => acc + if covers t a = true then 1 else 0) 0
      = (core.filter (fun a => covers t a)).length :=
    foldl_count_eq_filter_length (fun a => covers t a) core
  have hle : wtLoad t core wt
      ≤ core.foldl (fun acc a => acc + if covers t a = true then 1 else 0) 0 := by
    refine foldl_add_le core (fun a ha => ?_) 0
    by_cases hc : covers t a = true
    · simp [hc]
      have hw := hw1 a ha
      omega
    · simp [hc]
  by_contra hgt
  have h2 : 2 ≤ (core.filter (fun a => covers t a)).length := by omega
  obtain ⟨p, q, hpc, hqc, hcovp, hcovq, hpq⟩ := two_distinct_covered core t hn h2
  rw [covers_at_most_one_of_pairs core off t hpair hadm p hpc hcovp q hqc hcovq] at hpq
  exact hpq rfl

/-! ## §5 — THE PIPELINE'S REUSABLE CORE: the pairwise-witness form → the err form -/

/-- THE WEAK-DUALITY ERR LEMMA (piece 4 in the pipeline's data shape): the certificate's
core is all ON, Nodup, weight ≤ 1 per point; every distinct core pair has an explicit
OFF witness inside its co-cube (piece 3's triples, per-wire checked at the instance);
the terms form an s-term admissible DNF (the resistance clause); the mass W > s. Then
the DNF errs on some core point: `dnfVal terms a ≠ satOfBits a`. -/
theorem weak_dual_err (core off : List (List Bool)) (wt : List Bool → Nat) (s : Nat)
    (hon : ∀ a ∈ core, satOfBits a = true)
    (hn : core.Nodup) (hw1 : ∀ a ∈ core, wt a ≤ 1)
    (hpair : ∀ p ∈ core, ∀ q ∈ core, p ≠ q → ∃ o ∈ off, Btwn p q o)
    (terms : List (List Lit)) (hlen : terms.length = s)
    (hadm : ∀ t ∈ terms, admissible t off = true)
    (hmass : s < wtMass core wt) :
    ∃ a ∈ core, dnfVal terms a ≠ satOfBits a :=
  weak_dual_counting core off wt terms s hadm
    (fun t hadm' => wtLoad_le_one_of_pairs core off wt t hn hw1 hpair hadm') hon hlen hmass

/-- THE POLARITY GLUE (the resistance clause's content, proven once): a DNF correct on
the whole certificate (the core plus the OFF set) consists of admissible terms only —
a term covering an OFF member would fire there, saying TRUE on an OFF point. -/
theorem admissible_of_correct (off core : List (List Bool)) (hoff : AllOff off)
    (terms : List (List Lit))
    (hcorrect : ∀ a ∈ core ++ off, dnfVal terms a = satOfBits a) (t : List Lit)
    (ht : t ∈ terms) : admissible t off = true := by
  by_contra hna
  have hany : off.any (fun x => covers t x) = true := by
    cases h : off.any (fun x => covers t x) with
    | true => rfl
    | false =>
      exfalso
      have : admissible t off = true := by simp only [admissible, h, Bool.not_false]
      exact hna this
  obtain ⟨o, ho, hcov⟩ := List.any_eq_true.mp hany
  have hdnf : dnfVal terms o = true := List.any_eq_true.mpr ⟨t, ht, hcov⟩
  have := hcorrect o (List.mem_append.mpr (Or.inr ho))
  rw [hdnf, hoff o ho] at this
  exact Bool.noConfusion this

/-! ## §6 — the instance scaffolding: the certificate shape the harness's output fills -/

/-- THE WEAK-DUAL CERTIFICATE (the pipeline's explicit, kernel-checkable data):
the core is all ON, Nodup, weight ≤ 1 per point; every distinct core pair carries an
OFF witness inside its co-cube (the harness's pair-witness triples); the mass W > s.
The instance additionally carries the OFF-side consistency datum `AllOff off` and the
DNF's admissibility (via `admissible_of_correct`); neither enters the counting chain. -/
def WeakDualCert (off core : List (List Bool)) (wt : List Bool → Nat) (s : Nat) : Prop :=
  (∀ a ∈ core, satOfBits a = true) ∧
  core.Nodup ∧
  (∀ a ∈ core, wt a ≤ 1) ∧
  (∀ p ∈ core, ∀ q ∈ core, p ≠ q → ∃ o ∈ off, Btwn p q o) ∧
  s < wtMass core wt

/-- THE PACKAGING: a certificate + an s-term admissible DNF → the err on the core.
At the instances the certificate is DATA (the sweep rows' sep lists + the harness
triples), and this lemma turns it into the receipt. -/
theorem weak_dual_err_of_cert (off core : List (List Bool)) (wt : List Bool → Nat) (s : Nat)
    (hcert : WeakDualCert off core wt s) (terms : List (List Lit)) (hlen : terms.length = s)
    (hadm : ∀ t ∈ terms, admissible t off = true) :
    ∃ a ∈ core, dnfVal terms a ≠ satOfBits a :=
  weak_dual_err core off wt s hcert.1 hcert.2.1 hcert.2.2.1 hcert.2.2.2.1 terms hlen hadm
    hcert.2.2.2.2

end WeakDual
