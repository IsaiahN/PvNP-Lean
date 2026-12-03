import LeanReceipts.Block5
import Mathlib.Tactic

/-!
# B5C — THE CORRECTED INVARIANT'S STEP ARGUMENT: the formalization
## the corrected invariant's step argument, guided by the banked paper-form
(record/data/trackinvc_step_paper_form.md)

SCOPE: toy-invariant work only — the toy encoding's certificate algebra
(satOfBits / dnfVal / termSat / Lit / covers over fixed-width Bool lists).
NOT a complexity claim. There is NO P = NP and NO P != NP claim of any kind
here or downstream. Every model, frame and conjecture below is a FILTER —
an instrument for reading the receipts and the sweep, never a claim about
SAT.

WHAT THIS FILE BANKS (the honest first session's work):

1. **E(rest), the errs-set** (`errsSet`): the points of cert where an
   s-term DNF tail disagrees with the labels — the paper-form §2's
   `E(rest) = {a in cert | dnfVal rest a <> satOfBits a}`, verbatim, with
   both membership directions.
2. **THE RESISTANCE TRANSFER'S MECHANICAL HALF, PROVEN:**
   `errsSet_nonempty` — rung s's resistance clause restated pointwise: the
   errs-set of an s-term DNF on a resisting certificate is never empty.
   Beyond it, `resistsC_extend`: the rung-(s+1) resistance clause for
   `cert ++ [p]` FOLLOWS from rung s's clause plus the F-pair
   misclassification of p — condition F (`defPairF`) is exactly the
   interface between the old resistance and the new one.
3. **THE STEP, STATED AND CLOSED GIVEN THE SELECTION:** `trackInvC_step`
   concludes the ACTUAL `Closure.TrackInvC (s + 1)`. The separation half
   rides Block4's kernel-checked machinery (`Step.offSeparated_of_ne`
   derives p's OFF-separation from mere `p ∉ cert`;
   `Step.sep_extend_last` lifts it across the append). The resistance half
   rides `resistsC_extend`. THE UNPROVEN CONTENT is isolated as the named
   sorry `trackInvC_step_exists` — the selection argument (Route B). The
   batch re-cut (the A-set grows by MORE than one point per rung —
   paper-form §2; never silently assume the one-point shape) is stated as
   `trackInvC_step_batch`, whose wiring closes the same way.
4. **ROUTE B'S DATA PREDICATE (FILTER, no proof obligations):**
   `TowerBallShape` — the ON skeleton's tower-family membership plus the
   OFF-ball's 0.77–0.80 density band — and `TowerEnters` (the central
   conjecture's shape: the entering point is an OFF point from the ball
   adjacent to the tower's new tip).

**No P vs NP claim anywhere.**
-/

set_option maxHeartbeats 100000000

namespace B5C

open Closure Step

/-! ### The corrected invariant, certificate level -/

/-- The resistance clause of `Closure.TrackInvC` for a FIXED certificate —
its third conjunct, verbatim (the def reads
`∃ n cert, (uniform) ∧ MutuallySep cert ∧ (this)`). -/
def ResistsC (cert : List (List Bool)) (s : Nat) : Prop :=
  ∀ terms : List (List Lit), terms.length = s →
    ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a

/-- The certificate-level body of `Closure.TrackInvC`: the def binds `n`
and `cert` existentially; this is that body with the witnesses taken as
parameters, verbatim. -/
def CertInvC (s : Nat) (n : Nat) (cert : List (List Bool)) : Prop :=
  (∀ a ∈ cert, a.length = n) ∧ MutuallySep cert ∧ ResistsC cert s

/-- The bridge between `Closure.TrackInvC` and its body: the corrected
invariant IS an existentially quantified `CertInvC` (definitional). -/
theorem trackInvC_iff_body {s : Nat} :
    TrackInvC s ↔ ∃ (n : Nat) (cert : List (List Bool)), CertInvC s n cert :=
  Iff.rfl

/-! ### Condition F: the pair (t, rest) against cert -/

/-- A term-list DEFEATS the certificate when it classifies every point of
cert correctly — the pointwise negation of the resistance clause. -/
def defeats (cert : List (List Bool)) (terms : List (List Lit)) : Prop :=
  ∀ a ∈ cert, dnfVal terms a = satOfBits a

/-- **THE ERRS-SET** `E(rest)` of the DNF tail `rest` on the certificate
`cert`: the points of cert where rest's DNF value disagrees with the
point's label — the paper-form §2's
`E(rest) = {a in cert | dnfVal rest a <> satOfBits a}`, verbatim. -/
def errsSet (rest : List (List Lit)) (cert : List (List Bool)) : List (List Bool) :=
  cert.filter (fun a => dnfVal rest a != satOfBits a)

/-- **CONDITION F, one-line form** (the paper-form's (F)): the new term
`t` label-covers the errs-set of `rest` on `cert` — at every point where
`rest` errs, `t` takes exactly the point's label. -/
def coversE (t : List Lit) (rest : List (List Lit)) (cert : List (List Bool)) : Prop :=
  ∀ a ∈ errsSet rest cert, termSat t a = satOfBits a

/-- **defPairF — CONDITION F** on the pair `(t, rest)` against `cert` at
rung `s`: `rest` has exactly `s` terms, and `(t :: rest)` DEFEATS `cert`.

This carries the paper-form's characterization "the pair (rest, t) defeats
the certificate iff the new term t label-covers rest's errs-set E(rest) on
cert" at full strength, with the iff made exact by `defeats_cons_iff`
below: a defeating pair label-covers `E(rest)` (`defPairF_coversE`,
proven), and conversely a label-covering pair whose side conditions hold —
no over-coverage on the FALSE points where rest was already correct, and
no unrepairable OFF-err in `E(rest)` (a point where rest says TRUE over a
FALSE label cannot be repaired by ANY term; `coversE_defeats_of_noOver`)
— defeats cert. The one-line (F) is the repairable-errs half; `defPairF`
quantifies over exactly the pairs the step's entering point must
misclassify. -/
def defPairF (cert : List (List Bool)) (s : Nat) (t : List Lit)
    (rest : List (List Lit)) : Prop :=
  rest.length = s ∧ defeats cert (t :: rest)

/-- The cons-shape of a DNF's value: `dnfVal (t :: rest) a` is the new
term's value OR the tail's. -/
theorem dnfVal_cons (t : List Lit) (rest : List (List Lit)) (a : List Bool) :
    dnfVal (t :: rest) a = (termSat t a || dnfVal rest a) := by
  simp only [dnfVal, List.any_cons]

/-- Errs-set membership, forward: a cert point that rest errs on IS in
`E(rest)`. -/
theorem mem_errsSet {cert : List (List Bool)} {rest : List (List Lit)} {a : List Bool}
    (ha : a ∈ cert) (herr : dnfVal rest a ≠ satOfBits a) : a ∈ errsSet rest cert := by
  refine List.mem_filter.mpr ⟨ha, ?_⟩
  show (dnfVal rest a != satOfBits a) = true
  cases hb : dnfVal rest a <;> cases hc : satOfBits a
  · rw [hb, hc] at herr; exact absurd rfl herr
  · rfl
  · rfl
  · rw [hb, hc] at herr; exact absurd rfl herr

/-- Errs-set membership, backward: a point of `E(rest)` is a cert point
where rest errs. -/
theorem errsSet_mem {cert : List (List Bool)} {rest : List (List Lit)} {a : List Bool}
    (h : a ∈ errsSet rest cert) : a ∈ cert ∧ dnfVal rest a ≠ satOfBits a := by
  have hmem := List.mem_filter.mp h
  refine ⟨hmem.1, fun he => ?_⟩
  have hpb : (dnfVal rest a != satOfBits a) = true := hmem.2
  rw [he] at hpb
  cases hc : satOfBits a <;> rw [hc] at hpb <;> exact absurd hpb (by simp)

/-- **THE F-CHARACTERIZATION** (the paper-form's condition (F), made
exact): the (s+1)-term DNF `t :: rest` defeats cert iff, at every point of
cert, either `t` alone already carries the point's label (the ON side of
the label-cover), or `t` is refused there and `rest` was already correct
(the FALSE side: no over-coverage). Read through `E(rest)`: clause (i) `t`
label-covers the repairable errs-points of `E(rest)` — the paper-form's
one-line (F); clause (ii) `t` over-covers no FALSE point of cert outside
`E(rest)`; clause (iii) no point of `E(rest)` is an unrepairable OFF-err
(rest TRUE over a FALSE label — no term can repair it, so a defeating
pair cannot exist when one occurs). -/
theorem defeats_cons_iff (cert : List (List Bool)) (t : List Lit) (rest : List (List Lit)) :
    defeats cert (t :: rest) ↔
      ∀ a ∈ cert, (termSat t a = true ∧ satOfBits a = true) ∨
                  (termSat t a = false ∧ dnfVal rest a = satOfBits a) := by
  constructor
  · intro h a ha
    have hpt : (termSat t a || dnfVal rest a) = satOfBits a := by
      have h0 := h a ha
      rwa [dnfVal_cons] at h0
    cases hs : satOfBits a
    · cases ht : termSat t a
      · rw [ht, hs] at hpt
        simp only [Bool.false_or] at hpt
        exact Or.inr ⟨rfl, hpt⟩
      · rw [ht, hs] at hpt
        simp at hpt
    · cases ht : termSat t a
      · rw [ht, hs] at hpt
        simp only [Bool.false_or] at hpt
        exact Or.inr ⟨rfl, hpt⟩
      · exact Or.inl ⟨rfl, rfl⟩
  · intro h a ha
    have hpt := h a ha
    rw [dnfVal_cons]
    rcases hpt with ⟨ht, hs⟩ | ⟨ht, hd⟩
    · rw [ht, hs]
      rfl
    · rw [ht]
      simp only [Bool.false_or]
      exact hd

/-- **CONDITION F, forward direction (PROVEN):** a pair satisfying
`defPairF` label-covers the errs-set — the paper-form's one-line (F) is a
consequence of the pair's defeating cert. -/
theorem defPairF_coversE {cert : List (List Bool)} {s : Nat} {t : List Lit}
    {rest : List (List Lit)} (h : defPairF cert s t rest) : coversE t rest cert := by
  have hdef : defeats cert (t :: rest) := h.2
  intro a ha
  obtain ⟨hac, herr⟩ := errsSet_mem ha
  rcases (defeats_cons_iff cert t rest).mp hdef a hac with ⟨ht, hs⟩ | ⟨ht, hd⟩
  · rw [ht, hs]
  · exact absurd hd herr

/-- **CONDITION F, converse direction (PROVEN, with the exact side
clauses):** if `t` label-covers `E(rest)`, over-covers no FALSE point of
cert where `rest` was already correct, and `E(rest)` carries no
unrepairable OFF-err, then `(t :: rest)` defeats cert — i.e. the pair
satisfies `defPairF`'s second component. With `defPairF_coversE` this
banks both directions of the paper-form's "defeats iff label-covers",
with the two side clauses the one-line (F) glosses made explicit. -/
theorem coversE_defeats_of_noOver {cert : List (List Bool)} {t : List Lit}
    {rest : List (List Lit)}
    (hcov : coversE t rest cert)
    (hno : ∀ a ∈ cert, satOfBits a = false → dnfVal rest a = false → termSat t a = false)
    (hun : ∀ a ∈ errsSet rest cert, satOfBits a = true) :
    defeats cert (t :: rest) := by
  intro a ha
  rw [dnfVal_cons]
  by_cases hmemE : a ∈ errsSet rest cert
  · have hlab : termSat t a = satOfBits a := hcov a hmemE
    have hT : satOfBits a = true := hun a hmemE
    rw [hlab, hT]
    rfl
  · have hcorr : dnfVal rest a = satOfBits a := by
      by_cases heq : dnfVal rest a = satOfBits a
      · exact heq
      · exact absurd (mem_errsSet ha heq) hmemE
    rw [hcorr]
    cases hl : satOfBits a
    · have h0 : termSat t a = false := hno a ha hl (hcorr.trans hl)
      rw [h0]
      rfl
    · cases ht : termSat t a <;> rfl

/-! ### The resistance transfer's mechanical half -/

/-- The constructive dichotomy the transfer runs on: a term-list either
defeats cert or cert witnesses an error on it (no classical choice — the
witness is found along cert's spine). -/
theorem defeats_or_witness (cert : List (List Bool)) (terms : List (List Lit)) :
    defeats cert terms ∨ ∃ a ∈ cert, dnfVal terms a ≠ satOfBits a := by
  unfold defeats
  induction cert with
  | nil => exact Or.inl fun a ha => by simp at ha
  | cons c cs ih =>
    by_cases h : dnfVal terms c = satOfBits c
    · rcases ih with hcor | ⟨a, ha, hne⟩
      · refine Or.inl fun b hb => ?_
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact h
        · exact hcor b hb'
      · exact Or.inr ⟨a, by simp [ha], hne⟩
    · exact Or.inr ⟨c, by simp, h⟩

/-- **THE KEY LEMMA (the resistance-transfer's mechanical half, PROVEN):**
if the certificate cert resists every s-term DNF (the TrackInvC
resistance clause at s), then for every s-term `rest`, `E(rest)` is
NONEMPTY — the resistance clause restated pointwise: the errs-point the
clause hands over is exactly a member of `errsSet rest cert`. -/
theorem errsSet_nonempty (cert : List (List Bool)) (s : Nat)
    (hres : ResistsC cert s) (rest : List (List Lit)) (hlen : rest.length = s) :
    errsSet rest cert ≠ [] := by
  intro hnil
  obtain ⟨a, ha, herr⟩ := hres rest hlen
  have hmem : a ∈ errsSet rest cert := mem_errsSet ha herr
  rw [hnil] at hmem
  simp at hmem

/-- **THE RESISTANCE TRANSFER (PROVEN):** rung s's resistance clause for
cert plus the F-pair misclassification of p lift to rung s+1's clause for
`cert ++ [p]`. Writing the (s+1)-term DNF as `t :: rest`: either it does
NOT defeat cert — then the old certificate witnesses an error
(`defeats_or_witness`) — or it does, i.e. `(t, rest)` is an (F)-pair, and
the hypothesis `hF` (the selection's load) makes p the witness. The
transfer's ONLY open input is `hF`; exhibiting a p satisfying it is the
named sorry `trackInvC_step_exists` below.

HONEST PIN: `hres` is carried for the statement's shape but is NOT
consumed by the transfer — the dichotomy holds unconditionally. The old
clause's real content is banked separately as `errsSet_nonempty` (every
errs-set of an s-term DNF on a resisting cert is nonempty); the transfer
is the bridge that turns a misclassifying p into the rung-(s+1) clause. -/
theorem resistsC_extend (cert : List (List Bool)) (s : Nat) (p : List Bool)
    (hres : ResistsC cert s)
    (hF : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p) :
    ResistsC (cert ++ [p]) (s + 1) := by
  unfold ResistsC
  intro terms hterms
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, terms = t :: rest := by
    cases terms with
    | nil => simp at hterms
    | cons t ts => exact ⟨t, ts, rfl⟩
  have hrest : rest.length = s := by
    simp only [List.length_cons] at hterms
    omega
  rcases defeats_or_witness cert (t :: rest) with hcor | ⟨a, ha, hne⟩
  · refine ⟨p, by simp, ?_⟩
    exact hF t rest hrest ⟨hrest, hcor⟩
  · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-! ### The step: closed given the selection -/

/-- **THE ONE-POINT STEP (CLOSED given the selection):** the extended
certificate `cert ++ [p]` carries `CertInvC (s+1) n`.
- (Uniformity) from cert's clause plus `hplen` — the paper-form §4's
  datum (every entering point has length n in the data); it is exactly
  what the uniformity clause needs of the new point.
- (Separation, C1) FREE: `Step.offSeparated_of_ne` derives p's
  OFF-separation from every `b ∈ cert` from mere `p ∉ cert` (distinct
  Bool-lists differ at some index), and `Step.sep_extend_last` lifts it
  across the append — the kernel-checked Block4 wiring, reused verbatim.
- (Resistance, C2-side) `resistsC_extend` above.
The dual-mass half (C3) is not even needed here: `CertInvC` carries no
mass clause (the banked pin — `Closure.certHyps_of_mem` /
`Closure.hext_of_mem` show it is trivially satisfiable for any distinct
point). -/
theorem certInvC_extend (cert : List (List Bool)) (s : Nat) (n : Nat) (p : List Bool)
    (hcert : CertInvC s n cert) (hp : p ∉ cert) (hplen : p.length = n)
    (hF : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p) :
    CertInvC (s + 1) n (cert ++ [p]) := by
  refine ⟨?_, ?_, resistsC_extend cert s p hcert.2.2 hF⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · rw [List.mem_singleton] at ha
      rw [ha]
      exact hplen
  · refine Step.sep_extend_last cert hcert.2.1 p (fun b hb => ?_)
    refine Step.offSeparated_of_ne (fun he => ?_)
    apply hp
    rw [he]
    exact hb

/-- **THE STEP THEOREM** in `Closure.TrackInvC`'s own terms: the
conclusion is the corrected invariant at rung s+1, with witnesses n and
`cert ++ [p]`. (`Closure.TrackInvC` binds n and cert existentially, so
the step is stated at the certificate level via `CertInvC` — TrackInvC's
body verbatim — and concludes the ACTUAL `Closure.TrackInvC (s + 1)`.)
Everything closes except the selection hypothesis `hF`, whose
exhibition is the named sorry below. -/
theorem trackInvC_step (cert : List (List Bool)) (s : Nat) (n : Nat) (p : List Bool)
    (hcert : CertInvC s n cert) (hp : p ∉ cert) (hplen : p.length = n)
    (hF : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p) :
    TrackInvC (s + 1) :=
  ⟨n, cert ++ [p], certInvC_extend cert s n p hcert hp hplen hF⟩

/-! ### THE NAMED SORRY: the selection argument (Route B's load) -/

/-- **THE STEP'S REMAINING OBLIGATION — the selection argument. STATED,
NOT PROVEN.** Given a rung-s certificate, exhibit the entering point p:
  (i)   `p ∉ cert` (feeds C1, which is free), and
  (ii)  `p.length = n` (the uniformity datum; paper-form §4: every
        entering point has length n in the data), and
  (iii) p misclassifies EVERY (F)-pair: for every `(t, rest)` with
        `rest.length = s` and `defPairF cert s t rest`, the point p errs
        on `t :: rest`.

THE EXACT LIFTING OBLIGATION (why nothing banked carries this): rung s's
resistance clause guarantees each errs-set `E(rest)` is nonempty
(`errsSet_nonempty`, PROVEN above) — strictly weaker than (iii). The new
point must WITNESS the (s+1)-term DNFs that REPAIR their own errs-set:
the (F)-pairs are exactly the pairs whose new term label-covers `E(rest)`
(`defPairF_coversE`, PROVEN) — and the old certificate's guarantee says
nothing about them, since every clause of the old invariant (uniformity,
separation, resistance) is a statement about s-term DNFs, and nothing in
`Step.ExtConcls` (C1 separation, C2 label, C3 dual mass — the dual-mass
half trivially satisfiable via `Closure.certHyps_of_mem` /
`Closure.hext_of_mem`) sees `E(rest)`.

ROUTE B (the strongest route; the paper-form §3 verdict): p is an OFF
point from the ball adjacent to the tower's new tip (`TowerBallShape` /
`TowerEnters` below); the forcing: a term that repairs the tower's new
tip leaves a free bit that lands in the ball, so the repairing term errs
on the ball and the ball-avoiding term mismatches the tip.

THE BATCH RE-CUT (paper-form §2, stated — do NOT silently assume the
one-point shape): the data's A-set grows by MORE than one point per rung
(105 → 123 → 129 → 144 → 148 → 151), so the honest extension is a batch;
the batch-shaped step is `trackInvC_step_batch` below, whose wiring
closes and whose (iii) is the batch form "some batch point errs on every
(F)-pair". Intermediates of an iterated one-point step need NOT resist
(s+1)-DNFs, so iteration needs a strengthened intermediate invariant —
the batch lemma is the honest shape. -/
theorem trackInvC_step_exists (cert : List (List Bool)) (s : Nat) (n : Nat)
    (hcert : CertInvC s n cert) :
    ∃ p : List Bool, p ∉ cert ∧ p.length = n ∧
      ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
        defPairF cert s t rest → dnfVal (t :: rest) p ≠ satOfBits p := by
  -- THE NAMED SORRY: the selection argument (Route B). The remainder is
  -- exactly (i) ∧ (ii) ∧ (iii) above: exhibit one fresh, length-n point
  -- misclassifying every (F)-pair — the F-pair misclassification must be
  -- EXHIBITED for the given cert (Route B: an OFF point from the ball
  -- adjacent to the tower's new tip); no banked clause lifts the
  -- single-point misclassification from the (F)-pairs' definition to an
  -- existence. Empirically guided by the run-383 salvage's WITNESS rows
  -- (s = 14..19, the tower + OFF-ball supports); the falsifiers F1–F6 of
  -- the paper-form §5 pre-register its failure modes.
  sorry

/-! ### The batch re-cut (the honest multi-point shape) -/

/-- The BATCH extension's data (the honest shape for the multi-point
rung growth): every batch point is fresh and of length n; the batch is
internally OFF-separated; and it is OFF-separated from cert. -/
def BatchNew (cert : List (List Bool)) (n : Nat) (batch : List (List Bool)) : Prop :=
  (∀ p ∈ batch, p.length = n ∧ p ∉ cert) ∧
  (∀ p ∈ batch, ∀ q ∈ batch, p ≠ q → offSeparated p q) ∧
  (∀ p ∈ batch, ∀ b ∈ cert, offSeparated p b)

/-- The batch bridge for the mutual separation: internal batch separation
plus cross-separation extends cert's across `cert ++ batch`. -/
theorem mutuallySep_append_batch (cert : List (List Bool)) (hsep : MutuallySep cert)
    (batch : List (List Bool))
    (hcross : ∀ p ∈ batch, ∀ b ∈ cert, offSeparated p b)
    (hmut : ∀ p ∈ batch, ∀ q ∈ batch, p ≠ q → offSeparated p q) :
    MutuallySep (cert ++ batch) := by
  intro a ha b hb hab
  rw [List.mem_append] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hsep a ha b hb hab
  · exact offSeparated_symm (hcross b hb a ha)
  · exact hcross a ha b hb
  · exact hmut a ha b hb hab

/-- **THE BATCH STEP (CLOSED given the batch selection):** the same
wiring as the one-point step, extended across a batch — uniformity from
`BatchNew`'s length clause, separation via `mutuallySep_append_batch`,
resistance via the same dichotomy with the batch-F condition. -/
theorem certInvC_extend_batch (cert : List (List Bool)) (s : Nat) (n : Nat)
    (batch : List (List Bool))
    (hcert : CertInvC s n cert) (hbat : BatchNew cert n batch)
    (hF : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → ∃ p ∈ batch, dnfVal (t :: rest) p ≠ satOfBits p) :
    CertInvC (s + 1) n (cert ++ batch) := by
  refine ⟨?_, mutuallySep_append_batch cert hcert.2.1 batch hbat.2.2 hbat.2.1, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hcert.1 a ha
    · exact (hbat.1 a ha).1
  · unfold ResistsC
    intro terms hterms
    obtain ⟨t, rest, rfl⟩ : ∃ t rest, terms = t :: rest := by
      cases terms with
      | nil => simp at hterms
      | cons t ts => exact ⟨t, ts, rfl⟩
    have hrest : rest.length = s := by
      simp only [List.length_cons] at hterms
      omega
    rcases defeats_or_witness cert (t :: rest) with hcor | ⟨a, ha, hne⟩
    · obtain ⟨p, hp, hne⟩ := hF t rest hrest ⟨hrest, hcor⟩
      exact ⟨p, List.mem_append.mpr (Or.inr hp), hne⟩
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hne⟩

/-- The batch step in `Closure.TrackInvC`'s own terms. -/
theorem trackInvC_step_batch (cert : List (List Bool)) (s : Nat) (n : Nat)
    (batch : List (List Bool))
    (hcert : CertInvC s n cert) (hbat : BatchNew cert n batch)
    (hF : ∀ (t : List Lit) (rest : List (List Lit)), rest.length = s →
      defPairF cert s t rest → ∃ p ∈ batch, dnfVal (t :: rest) p ≠ satOfBits p) :
    TrackInvC (s + 1) :=
  ⟨n, cert ++ batch, certInvC_extend_batch cert s n batch hcert hbat hF⟩

/-! ### Route B's data predicate (FILTER — no proof obligations) -/

/-- The alternating tower head (FILTER): a Bool list whose first `2 * k`
bits are the alternation `true, false, true, false, …` — the observed ON
skeleton's family (`1010100000000000`, `1010101010000000`,
`1010101010100100`, `1010101010101000`, …: tower prefixes with tail
decorations, n = 16). -/
def IsTowerPoint (a : List Bool) (k : Nat) : Prop :=
  ∀ i : Nat, i < 2 * k → a[i]? = some (i % 2 == 0)

/-- The ON skeleton's tower-family membership (FILTER): the certificate
carries an ON point of the tower family. -/
def TowerSkeleton (cert : List (List Bool)) : Prop :=
  ∃ a ∈ cert, satOfBits a = true ∧ ∃ k : Nat, IsTowerPoint a k

/-- The OFF-ball's density band (FILTER; the falsifier F3 key): the OFF
points — `satOfBits = false` — make up between 77% and 80% of the
certificate (the observed off / A_size band 0.77–0.80). -/
def OffBallBand (cert : List (List Bool)) : Prop :=
  77 * cert.length ≤ 100 * (cert.filter (fun a => satOfBits a == false)).length ∧
    100 * (cert.filter (fun a => satOfBits a == false)).length ≤ 80 * cert.length

/-- **ROUTE B'S DATA PREDICATE — the tower + OFF-ball shape** (FILTER;
NOT a theorem, NOT a claim about SAT — a reading instrument keyed to the
falsifiers F3/F4 of the paper-form §5): the ON skeleton's tower-family
membership plus the OFF-ball's density band. The paper-form's central
conjecture reads the sweep through this filter: the (s+1)-rung's entering
point is an OFF point from the ball adjacent to the tower's new tip (per
the data: OFF grows every rung, ON grows +1). -/
def TowerBallShape (cert : List (List Bool)) : Prop :=
  TowerSkeleton cert ∧ OffBallBand cert

/-- Ball-adjacency (FILTER): p agrees with the tower point a on the
tower's `2 * k` alternating head bits — p sits in the ball around that
tower at depth k. -/
def BallAdj (p a : List Bool) (k : Nat) : Prop :=
  ∀ i : Nat, i < 2 * k → p[i]? = a[i]?

/-- The central conjecture's shape (FILTER): the entering point p is an
OFF point, of the right length, from the ball adjacent to a tower point
of the certificate. -/
def TowerEnters (cert : List (List Bool)) (n : Nat) (p : List Bool) : Prop :=
  p ∉ cert ∧ p.length = n ∧ satOfBits p = false ∧
    ∃ a ∈ cert, satOfBits a = true ∧ ∃ k : Nat, IsTowerPoint a k ∧ BallAdj p a k

end B5C
