import LeanReceipts.Statement
import LeanReceipts.ApexPacking

/-!
# WFamilyDefs — THE WINDOW-FAMILY INDUCTION'S SKELETON (the terminal item's staged defs)

The (n,s)-grid induction's formal object, staged as the census-generator mint's
sibling: the recursive def + the structural invariants + the STEP, with ZERO
kernel decides and ZERO transcription (the base datums stay owned by their
landed modules — nothing is copied here).

THE FIVE-LINE HEADER (the full design doc: watson_wfamily_induction.md):
- DECIDES: this module's landing decides the induction's step SHAPE — the
  certificate-lift route (the load bound b and the total W carry structurally;
  the value partition carries through the ONE named slot) vs the DNF-reduction
  route. Landed: the certificate-lift route is PROVED (wcert_pad_step,
  kills_pad_step) hypothesis-complete in exactly the corpus's slot.
- HOURS: one pass (census 40 min — scripts/wfam_census.py; this module + compile
  iterations ~2 h; docs 40 min).
- PRIOR CASE: B5QCensusGen (the recursive def + structural invariants, zero
  decides); ApexPacking (the hypothesis-complete PackingCert/WCert pattern —
  this module's step bundle is that pattern at the spine level); Q-L1's
  measured sweep (the lift's ground truth, n'=9..20, all-kill).
- ANALOGUE: the assembly line's gauge-carrier: each station (n-rung) stamps the
  unit with the SAME gauge as the previous station's output (b and W carried
  unchanged; the value slot = the paint that must survive each trip — the
  corpus's Q11 names the batch where the paint flakes).
- LIMIT: per-cell cost is constant (the scan's DP ≤ 2^|OFF| states; the Lean
  step is structural); the skeleton proves the CERTIFICATE side only — the
  value slot is named, not assumed, and the census MEASURED it false at the
  B5Q n=8 bases (the F-class flip: the honest scoping vindicated).

THE IH'S DEPENDENCY (named, not assumed — the corpus's verdicts fill it):
- the BASE slot: the certified cells that are WCert-shaped — the census's
  arbitration: the ladder strata A5w/A6w/A7w/Cert5w (M_raw = 1, mass s·1 < W);
  the four B5Q windows (6s2/6s3/8s3/8s2) are the COVERAGE-form family (M_raw
  2 and 7 — not packing roots), a second IH family whose shape awaits Q2's
  report.
- the VALUE slot (`PadSlotAll` below): satOfBits(p ++ zeros(d+1)) =
  satOfBits(p ++ zeros d) at every depth — Q-L1 MEASURED it true for the
  packing roots at d = 1..12; Q-L3's thread (Q5LiftProbe) proves it for the
  successful-decode class; Q11's width-flip obstruction REFUTES it for
  F-poisoned sources (the census: the B5Q n=8 windows fail the slot at every
  d ≥ 1).

THE STRUCTURE (the induction's statement's shape):
- the generator `genWindow base d` = the padding descent's iterate (the
  (n₀+d, s) cell's datum on the s-spine rooted at the certified (n₀, s) cell);
- the carried bundle `WCertAt d on off wts n b` (the IH's formal content):
  the uniform widths, the value partition, the load-bound scan, the total W;
- the STEP `wcert_pad_step`: the bundle carries from d to d+1 given ONLY the
  one-step value slot (hypothesis-complete in exactly that slot);
- the BASE `cert_spine`'s zero case = the landed corpus certificate;
- the ∀-FORM `kills_spine`: the kill at EVERY depth — the induction's
  conclusion over the (n,s) grid's covered region (the union of the spines
  rooted at the corpus's WCert cells).

DECIDE-COST MAP (before the first compile — the discipline): every def and
every theorem in this module: 0 kernel decides (structural inductions, simp
over defuns, omega on length arithmetic; the by_cases are on Bool/Nat
decidables). The audit at the bottom: #print axioms only. Target profile:
[propext, Quot.sound]-class (the landed norm); NO sorryAx; no new
Classical.choice.

NO P=NP OR P!=NP CLAIM. Filters are never verdicts; the kernel is the arbiter.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### 0. THE PADDING STEP (the descent's mechanics) -/

/-- The replicate-append identity (the padding's arithmetic substrate; one
helper for the zeros-tail and the any-lift alike). -/
theorem replicate_append_one {α : Type} (d : Nat) (a : α) :
    List.replicate d a ++ [a] = List.replicate (d + 1) a := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have h1 : List.replicate (d + 2) a = a :: List.replicate (d + 1) a := rfl
      have h2 : List.replicate (d + 1) a = a :: List.replicate d a := rfl
      rw [h1, h2, List.cons_append]
      rw [ih]
      rfl

/-- The point's zero-padding step: one false coordinate appended (the new,
least-significant coordinate — the corpus's lift convention x ++ zeros(n'-8)). -/
def padPt (p : List Bool) : List Bool := p ++ [false]

/-- The family's one-step padding. -/
def padFam (pts : List (List Bool)) : List (List Bool) := pts.map padPt

/-- The depth-d padding (the descent's iterate). -/
def padFamD : Nat → List (List Bool) → List (List Bool)
  | 0, pts => pts
  | d + 1, pts => padFam (padFamD d pts)

/-- The term's any-lift (the certificate's side of the descent). -/
def liftTermD (d : Nat) (t : List Lit) : List Lit := t ++ List.replicate d Lit.any

/-- THE WINDOW-FAMILY GENERATOR: the (n₀+d, s) cell's datum = the base datum
at the certified cell (n₀, s) descended d padding steps along the s-spine.
The (n,s) reading: the cell (n₀+d, s) of the spine rooted at the corpus's
certified base. NOTHING is transcribed here — the bases stay owned by their
landed modules (the census's arbitration names them). -/
def genWindow (base : List (List Bool)) (d : Nat) : List (List Bool) :=
  padFamD d base

/-- The generator's step equation (the proofs' interface). -/
theorem genWindow_succ (base : List (List Bool)) (d : Nat) :
    genWindow base (d + 1) = padFam (genWindow base d) := rfl

/-- The zeros-append identity (the slot's chase's substrate). -/
theorem zeros_append_one (d : Nat) : zeros d ++ [false] = zeros (d + 1) := by
  rw [zeros, zeros]; exact replicate_append_one d false

/-- The padded point's appendix form: (p ++ zeros d) ++ [false] = p ++ zeros (d+1)
— the single-step slot's exact shape at depth d. -/
theorem append_zeros_succ (p : List Bool) (d : Nat) :
    (p ++ zeros d) ++ [false] = p ++ zeros (d + 1) := by
  rw [List.append_assoc, zeros_append_one]

/-! ### 1. THE STRUCTURAL INVARIANTS (zero decides) -/

/-- THE SIZE INVARIANCE: the datum's point count is constant along the spine
(the Q-L1 measured law, structural). -/
theorem padFamD_length (pts : List (List Bool)) (d : Nat) :
    (padFamD d pts).length = pts.length := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [padFamD, padFam, List.length_map]
      exact ih

theorem genWindow_length (base : List (List Bool)) (d : Nat) :
    (genWindow base d).length = base.length := padFamD_length base d

/-- THE WIDTH CARRY: the datum's points are uniform at n₀ + d. -/
theorem padFamD_width (pts : List (List Bool)) (n0 : Nat)
    (h : ∀ p ∈ pts, p.length = n0) :
    ∀ (d : Nat) (p : List Bool), p ∈ padFamD d pts → p.length = n0 + d := by
  intro d p hp
  induction d generalizing p with
  | zero =>
      simp only [padFamD] at hp
      rw [h p hp]
      omega
  | succ d ih =>
      simp only [padFamD, padFam, List.mem_map] at hp
      obtain ⟨q, hq, hex⟩ := hp
      rw [← hex]
      simp only [padPt, List.length_append, List.length_cons, List.length_nil]
      rw [ih q hq]
      omega

/-- THE D0-PROVENANCE SHAPE: every generated point is a base point plus the
zero-tail (the Q1 census's D0 class, as a theorem). -/
theorem padFamD_pt_append (pts : List (List Bool)) (d : Nat) (x : List Bool)
    (hx : x ∈ padFamD d pts) : ∃ p ∈ pts, x = p ++ zeros d := by
  induction d generalizing x with
  | zero =>
      simp only [padFamD] at hx
      exact ⟨x, hx, by simp [zeros]⟩
  | succ d ih =>
      simp only [padFamD, padFam, List.mem_map] at hx
      obtain ⟨y, hy, hex⟩ := hx
      obtain ⟨p, hp, hy2⟩ := ih y hy
      refine ⟨p, hp, ?_⟩
      rw [← hex, hy2]
      show (p ++ zeros d) ++ [false] = p ++ zeros (d + 1)
      rw [append_zeros_succ]

/-- THE EMBEDDING: the depth-d datum sits inside the depth-(d+1) datum under
the padding step (the corpus's accretion shape — the census's CHECK 4). -/
theorem padFamD_embed (pts : List (List Bool)) (d : Nat) (x : List Bool)
    (hx : x ∈ padFamD d pts) : padPt x ∈ padFamD (d + 1) pts := by
  simp only [padFamD, padFam, List.mem_map]
  exact ⟨x, hx, rfl⟩

/-! ### 2. THE TERM-LIFT'S COVERAGE IDENTITY (the certificate side) -/

/-- THE SPLIT AT ONE APPENDED COORDINATE: the term/point concatenations split
at the boundary when the head lengths align (the descent's pointwise mechanics;
the Q-L3 thread's landed core). -/
theorem termSat_append_one (t1 t2 : List Lit) (a : List Bool) (b : Bool)
    (h : t1.length = a.length) :
    termSat (t1 ++ t2) (a ++ [b]) = (termSat t1 a && termSat t2 [b]) := by
  induction a generalizing t1 with
  | nil =>
      cases t1 with
      | nil =>
          rw [List.nil_append, List.nil_append,
            show termSat [] [] = true from rfl, Bool.true_and]
      | cons l ls =>
          simp only [List.length_cons, List.length_nil] at h
          omega
  | cons c as ih =>
      cases t1 with
      | nil =>
          simp only [List.length_cons, List.length_nil] at h
          omega
      | cons l ls =>
          have hlen : ls.length = as.length := by
            simp only [List.length_cons] at h
            omega
          show termSat (l :: (ls ++ t2)) (c :: (as ++ [b]))
              = (termSat (l :: ls) (c :: as) && termSat t2 [b])
          show (litSat l c && termSat (ls ++ t2) (as ++ [b]))
              = ((litSat l c && termSat ls as) && termSat t2 [b])
          rw [ih ls hlen]
          exact (Bool.and_assoc (litSat l c) (termSat ls as) (termSat t2 [b])).symm

/-- The all-any term covers the all-false point (the lift's tail identity). -/
theorem termSat_replicate_any_zeros (d : Nat) :
    termSat (List.replicate d Lit.any) (zeros d) = true := by
  induction d with
  | zero => rfl
  | succ d ih =>
      have h1 : List.replicate (d + 1) Lit.any = Lit.any :: List.replicate d Lit.any := rfl
      have h2 : zeros (d + 1) = false :: zeros d := rfl
      rw [h1, h2]
      simp [termSat, litSat, ih]

/-- THE TERM-LIFT IDENTITY (unconditional): the any-lifted term's firing on the
zero-padded point equals the original term's firing on the original point. -/
theorem termSat_lift_any (t : List Lit) (a : List Bool) (d : Nat) :
    termSat (t ++ List.replicate d Lit.any) (a ++ zeros d) = termSat t a := by
  by_cases hlen : t.length = a.length
  · induction d with
    | zero => simp [zeros]
    | succ d ih =>
        have e1 : t ++ List.replicate (d + 1) Lit.any
            = (t ++ List.replicate d Lit.any) ++ [Lit.any] := by
          rw [List.append_assoc, ← replicate_append_one d Lit.any]
        have e2 : a ++ zeros (d + 1) = (a ++ zeros d) ++ [false] := by
          rw [List.append_assoc, ← zeros_append_one]
        rw [e1, e2, termSat_append_one (t ++ List.replicate d Lit.any) [Lit.any]
          (a ++ zeros d) false]
        · rw [ih]; simp [termSat, litSat]
        · simp only [List.length_append, List.length_replicate, zeros_length]
          omega
  · have hf1 : termSat t a = false := termSat_len_ne t a hlen
    have hf2 : termSat (t ++ List.replicate d Lit.any) (a ++ zeros d) = false := by
      apply termSat_len_ne
      simp only [List.length_append, List.length_replicate, zeros_length]
      omega
    rw [hf2, hf1]

/-- The pointwise any-extension (the DNF-lift's substrate). -/
theorem any_congr_pt {α : Type} (p q : α → Bool) (h : ∀ x, p x = q x) :
    ∀ l : List α, l.any p = l.any q := by
  intro l
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.any_cons, h a, ih]

/-- THE DNF-LIFT IDENTITY (unconditional): the lifted s-term DNF's value on a
padded point equals the original DNF's value on the original point — the
descent's certificate side, measured by Q-L1, here structural. -/
theorem dnfVal_lift (terms : List (List Lit)) (a : List Bool) (d : Nat) :
    dnfVal (terms.map (liftTermD d)) (a ++ zeros d) = dnfVal terms a := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
      simp only [dnfVal, List.map_cons, List.any_cons, liftTermD, termSat_lift_any,
        List.any_map]
      have hpt : ∀ x : List Lit,
          ((fun w => termSat w (a ++ zeros d)) ∘ liftTermD d) x = termSat x a := by
        intro x
        simp only [Function.comp_apply, liftTermD, termSat_lift_any]
      rw [any_congr_pt _ _ hpt ts]

/-- The lifted DNF's correctness transfers given the value slot (the
contrapositive half of the descent). -/
theorem correct_liftDNF (terms : List (List Lit)) (a : List Bool) (d : Nat)
    (hval : satOfBits (a ++ zeros d) = satOfBits a)
    (hcorr : dnfVal terms a = satOfBits a) :
    dnfVal (terms.map (liftTermD d)) (a ++ zeros d) = satOfBits (a ++ zeros d) := by
  rw [dnfVal_lift, hcorr, hval]

/-! ### 3. THE LOAD-BOUND CARRY (the scan's structural half) -/

/-- The zip-map bridge (the family-map's foldl form). -/
theorem zip_map_fst (on : List (List Bool)) (wts : List Nat) (f : List Bool → List Bool)
    (h : wts.length = on.length) :
    (on.map f).zip wts = (on.zip wts).map (fun pr => (f pr.1, pr.2)) := by
  induction on generalizing wts with
  | nil =>
      cases wts with
      | nil => simp
      | cons w ws =>
          simp only [List.length_cons, List.length_nil] at h
          omega
  | cons a as ih =>
      cases wts with
      | nil =>
          simp only [List.length_cons, List.length_nil] at h
          omega
      | cons w ws =>
          have hlen : ws.length = as.length := by
            simp only [List.length_cons] at h
            omega
          simp only [List.map_cons, List.zip_cons_cons, ih ws hlen]

/-- The foldl-over-map bridge. -/
theorem foldl_map_pair (l : List (List Bool × Nat)) (g : List Bool × Nat → List Bool × Nat)
    (step : List Bool × Nat → Nat) :
    ∀ acc, (l.map g).foldl (fun a pr => a + step pr) acc
      = l.foldl (fun a pr => a + step (g pr)) acc := by
  intro acc
  induction l generalizing acc with
  | nil => rfl
  | cons pr rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      exact ih (acc + step (g pr))

/-- The load over a mapped family, as a foldl over the base pairs. -/
theorem loadG_map_pts (on : List (List Bool)) (wts : List Nat) (f : List Bool → List Bool)
    (t : List Lit) (h : wts.length = on.length) :
    loadG (on.map f) wts t
      = (on.zip wts).foldl
          (fun a pr => a + (if termSat t (f pr.1) then pr.2 else 0)) 0 := by
  unfold loadG
  rw [zip_map_fst on wts f h, foldl_map_pair]

/-- THE SPLIT AT THE BOUNDARY: a width-(n+1) term's firing on a padded point
splits into the restriction's firing and the tail's firing. -/
theorem termSat_pad_split (t : List Lit) (a : List Bool) (n : Nat)
    (htl : t.length = n + 1) (hal : a.length = n) :
    termSat t (padPt a) = (termSat (t.take n) a && termSat (t.drop n) [false]) := by
  have hsplit : t.take n ++ t.drop n = t := List.take_append_drop n t
  have h1 : (t.take n).length = a.length := by
    simp only [List.length_take]
    rw [hal]
    omega
  have h2 : (t.drop n).length = 1 := by
    simp only [List.length_drop]; omega
  have h : termSat (t.take n ++ t.drop n) (a ++ [false])
      = (termSat (t.take n) a && termSat (t.drop n) [false]) :=
    termSat_append_one (t.take n) (t.drop n) a false h1
  rw [hsplit] at h
  show termSat t (a ++ [false])
      = (termSat (t.take n) a && termSat (t.drop n) [false])
  exact h

/-- THE LOAD-BOUND CARRY (the scan's single step, structural): the padded
family's load under any width-(n+1) term is at most the restricted term's
base load. The tail-refusing case is handled in the step (the load is zero). -/
theorem loadG_padFam_le (on : List (List Bool)) (wts : List Nat) (n : Nat)
    (h : wts.length = on.length) (hlen : ∀ p ∈ on, p.length = n)
    (t : List Lit) (htl : t.length = n + 1) :
    loadG (padFam on) wts t ≤ loadG on wts (t.take n) := by
  simp only [padFam]
  rw [loadG_map_pts on wts padPt t h]
  unfold loadG
  apply foldl_le_of_pointwise
  intro pr
  by_cases halen : pr.1.length = n
  · by_cases hf : termSat t (padPt pr.1) = true
    · rw [termSat_pad_split t pr.1 n htl halen, Bool.and_eq_true] at hf
      obtain ⟨hf2, hf3⟩ := hf
      simp [hf2, hf3, termSat_pad_split t pr.1 n htl halen]
    · simp [hf]
  · have hf : termSat t (padPt pr.1) = false := by
      refine termSat_len_ne t (padPt pr.1) ?_
      simp only [padPt, List.length_append, List.length_cons, List.length_nil]
      omega
    simp [hf]

/-- The pointwise map-extension (the wtSum carry's substrate). -/
theorem map_ext {α : Type} {β : Type} (f g : α → β) (he : ∀ x, f x = g x) :
    ∀ l : List α, l.map f = l.map g := by
  intro l
  induction l with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, he a, ih]

/-- THE TOTAL-WEIGHT CARRY: W is constant along the spine. -/
theorem wtSumG_padFam (on : List (List Bool)) (wts : List Nat)
    (h : wts.length = on.length) : wtSumG (padFam on) wts = wtSumG on wts := by
  unfold wtSumG padFam
  rw [zip_map_fst on wts padPt h, List.map_map]
  exact congrArg (fun l : List Nat => l.sum)
    (map_ext (Prod.snd ∘ fun pr => (padPt pr.1, pr.2)) Prod.snd
      (fun pr => rfl) (on.zip wts))

/-! ### 4. THE INDUCTION'S STEP (hypothesis-complete in exactly ONE slot) -/

/-- **THE WINDOW-FAMILY INDUCTION'S STEP (THE SKELETON'S CROWN):** the padding
descent carries the certificate bundle from width n to width n+1 — the widths,
the value partition, the load bound b, and the total W all carry; the ONLY
hypothesis beyond the base bundle is the one-step VALUE SLOT (`hslot`: the
zero-padding preserves the datum's values) — THE CORPUS'S Q-VERDICT FORM,
named not assumed (Q-L1 measured it for the packing roots; Q11's width-flip
refutes it for F-poisoned sources; the census measured both). -/
theorem wcert_pad_step (on off : List (List Bool)) (wts : List Nat) (n b : Nat)
    (hlen : ∀ p ∈ on, p.length = n) (holen : ∀ o ∈ off, o.length = n)
    (hwts : wts.length = on.length)
    (hslot : ∀ p ∈ on ++ off, satOfBits (padPt p) = satOfBits p)
    (hon : ∀ p ∈ on, satOfBits p = true) (hoffsat : ∀ o ∈ off, satOfBits o = false)
    (hscan : ∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG on wts t ≤ b) :
    (∀ p ∈ padFam on, p.length = n + 1) ∧
    (∀ o ∈ padFam off, o.length = n + 1) ∧
    (∀ p ∈ padFam on, satOfBits p = true) ∧
    (∀ o ∈ padFam off, satOfBits o = false) ∧
    (∀ t : List Lit, t.length = n + 1 → (∀ o ∈ padFam off, termSat t o = false) →
      loadG (padFam on) wts t ≤ b) ∧
    (wtSumG (padFam on) wts = wtSumG on wts) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, wtSumG_padFam on wts hwts⟩
  · intro p hp
    simp only [padFam, List.mem_map] at hp
    obtain ⟨q, hq, hex⟩ := hp
    rw [← hex]
    simp only [padPt, List.length_append, List.length_cons, List.length_nil,
      hlen q hq]
  · intro o ho
    simp only [padFam, List.mem_map] at ho
    obtain ⟨q, hq, hex⟩ := ho
    rw [← hex]
    simp only [padPt, List.length_append, List.length_cons, List.length_nil,
      holen q hq]
  · intro p hp
    simp only [padFam, List.mem_map] at hp
    obtain ⟨q, hq, hex⟩ := hp
    rw [← hex, hslot q (List.mem_append.mpr (Or.inl hq)), hon q hq]
  · intro o ho
    simp only [padFam, List.mem_map] at ho
    obtain ⟨q, hq, hex⟩ := ho
    rw [← hex, hslot q (List.mem_append.mpr (Or.inr hq)), hoffsat q hq]
  · intro t htl havoid
    by_cases htail : termSat (t.drop n) [false]
    · -- the tail covers: the restriction is OFF-avoiding; the load carry applies
      have hlen' : (t.take n).length = n := by
        simp only [List.length_take]; omega
      have havoid' : ∀ o ∈ off, termSat (t.take n) o = false := by
        intro o ho
        have hmo : padPt o ∈ padFam off := List.mem_map.mpr ⟨o, ho, rfl⟩
        have H : termSat t (padPt o) = false := havoid _ hmo
        rw [termSat_pad_split t o n htl (holen o ho), htail] at H
        simpa using H
      exact Nat.le_trans (loadG_padFam_le on wts n hwts hlen t htl)
        (hscan (t.take n) hlen' havoid')
    · -- the tail refuses: no padded point fires — the load is zero
      simp at htail
      have hzero : loadG (padFam on) wts t = 0 := by
        simp only [padFam]
        rw [loadG_map_pts on wts padPt t hwts]
        exact foldl_zero_of_pointwise
          (fun pr => if termSat t (padPt pr.1) then pr.2 else 0) (on.zip wts)
          (by
            intro pr _
            have hf : termSat t (padPt pr.1) = false := by
              by_cases halen : pr.1.length = n
              · rw [termSat_pad_split t pr.1 n htl halen, htail]; simp
              · refine termSat_len_ne t (padPt pr.1) ?_
                simp only [padPt, List.length_append, List.length_cons,
                  List.length_nil]
                omega
            simp [hf])
      rw [hzero]
      exact Nat.zero_le b

/-- THE KILL-CARRY (the step at the kills level): the kit's `kills` composed
with the padded certificate — the padded datum kills every s-term DNF at
width n+1, given the base kill and the one-step value slot. -/
theorem kills_pad_step (on off : List (List Bool)) (wts : List Nat) (n b s : Nat)
    (hlen : ∀ p ∈ on, p.length = n) (holen : ∀ o ∈ off, o.length = n)
    (hwts : wts.length = on.length)
    (hslot : ∀ p ∈ on ++ off, satOfBits (padPt p) = satOfBits p)
    (hon : ∀ p ∈ on, satOfBits p = true) (hoffsat : ∀ o ∈ off, satOfBits o = false)
    (hscan : ∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG on wts t ≤ b)
    (hwt : s * b < wtSumG on wts)
    (terms : List (List Lit)) (hcount : terms.length = s) :
    ¬ ∀ a ∈ padFam on ++ padFam off, dnfVal terms a == satOfBits a := by
  obtain ⟨L, LO, V, W, S, T⟩ := wcert_pad_step on off wts n b hlen holen hwts hslot
    hon hoffsat hscan
  refine kills (n + 1) (padFam on) wts (padFam off) b L V W S terms s hcount ?_
  rw [T]
  exact hwt

/-! ### 5. THE SLOT, THE SPINE, AND THE ∀-FORM (the induction's statement) -/

/-- **THE CORPUS'S VERDICT SLOT (named, not assumed):** the zero-padding
preserves the datum's values at EVERY depth. Q-L1 measured it TRUE for the
packing roots at d = 1..12 (all-kill); Q-L3's thread (Q5LiftProbe) proves it
for the successful-decode class; Q11's width-flip obstruction REFUTES it for
F-poisoned sources — and the census (scripts/wfam_census.py) measured the
B5Q n=8 windows FAILING it at every d ≥ 1. The induction's proof consumes
this slot exactly; the corpus's verdicts fill it. -/
def PadSlotAll (base : List (List Bool)) : Prop :=
  ∀ (d : Nat) (p : List Bool), p ∈ base →
    satOfBits (p ++ zeros (d + 1)) = satOfBits (p ++ zeros d)

/-- **THE SPINE'S CARRIED BUNDLE (the IH's formal content):** at depth d the
datum is width-uniform at n+d, value-partitioned, load-bounded by the SAME b,
and carries the SAME total W. -/
def WCertAt (d : Nat) (on off : List (List Bool)) (wts : List Nat) (n b : Nat) : Prop :=
  (∀ p ∈ padFamD d on, p.length = n + d) ∧
  (∀ o ∈ padFamD d off, o.length = n + d) ∧
  (∀ p ∈ padFamD d on, satOfBits p = true) ∧
  (∀ o ∈ padFamD d off, satOfBits o = false) ∧
  (∀ t : List Lit, t.length = n + d → (∀ o ∈ padFamD d off, termSat t o = false) →
    loadG (padFamD d on) wts t ≤ b) ∧
  (wtSumG (padFamD d on) wts = wtSumG on wts)

/-- **THE INDUCTION (the spine carry):** the bundle holds at every depth —
THE BASE = the corpus's certified cell (the census's packing roots: the
ladder strata A5w/A6w/A7w/Cert5w, each with b = 1 and mass s·1 < W);
THE IH = the bundle at d; THE STEP = `wcert_pad_step` applied at the depth-d
datum with the slot's depth-d instance. -/
theorem cert_spine (on off : List (List Bool)) (wts : List Nat) (n b : Nat)
    (hlen : ∀ p ∈ on, p.length = n) (holen : ∀ o ∈ off, o.length = n)
    (hwts : wts.length = on.length)
    (hon : ∀ p ∈ on, satOfBits p = true) (hoffsat : ∀ o ∈ off, satOfBits o = false)
    (hscan : ∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG on wts t ≤ b)
    (hslot : PadSlotAll (on ++ off))
    (d : Nat) : WCertAt d on off wts n b := by
  induction d with
  | zero =>
      refine ⟨?_, ?_, hon, hoffsat, hscan, rfl⟩
      · intro p hp
        simp only [padFamD] at hp
        rw [hlen p hp]
        omega
      · intro o ho
        simp only [padFamD] at ho
        rw [holen o ho]
        omega
  | succ d ih =>
      obtain ⟨L, LO, V, W, S, T⟩ := ih
      have hwts' : wts.length = (padFamD d on).length := by
        rw [padFamD_length]; exact hwts
      -- the slot's depth-d instance
      have hslotd : ∀ x ∈ padFamD d on ++ padFamD d off,
          satOfBits (padPt x) = satOfBits x := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨p, hp, hex⟩ := padFamD_pt_append on d x hx
          rw [hex]
          show satOfBits ((p ++ zeros d) ++ [false]) = satOfBits (p ++ zeros d)
          rw [append_zeros_succ]
          exact hslot d p (List.mem_append.mpr (Or.inl hp))
        · obtain ⟨p, hp, hex⟩ := padFamD_pt_append off d x hx
          rw [hex]
          show satOfBits ((p ++ zeros d) ++ [false]) = satOfBits (p ++ zeros d)
          rw [append_zeros_succ]
          exact hslot d p (List.mem_append.mpr (Or.inr hp))
      obtain ⟨L1, LO1, V1, W1, S1, T1⟩ :=
        wcert_pad_step (padFamD d on) (padFamD d off) wts (n + d) b L LO hwts'
          hslotd V W S
      simp only [WCertAt, padFamD]
      exact ⟨L1, LO1, V1, W1, S1, T1.trans T⟩

/-- **THE WINDOW-FAMILY INDUCTION'S ∀-FORM (the statement's shape):** the
s-spine rooted at the certified base cell (n₀, s) carries the kill at EVERY
depth d — the cell (n₀+d, s) is covered. THE IH'S CONTENT = the corpus's
Q-answers' forms: the base certificate (the census's packing roots) and the
value slot (Q-L1 measured / Q-L3 provable / Q11 refutable). The covered grid
= the union of the spines rooted at the corpus's WCert cells; the corpus's
verdicts extend the root set and fill the slot. -/
theorem kills_spine (on off : List (List Bool)) (wts : List Nat) (n b s : Nat)
    (hlen : ∀ p ∈ on, p.length = n) (holen : ∀ o ∈ off, o.length = n)
    (hwts : wts.length = on.length)
    (hon : ∀ p ∈ on, satOfBits p = true) (hoffsat : ∀ o ∈ off, satOfBits o = false)
    (hscan : ∀ t : List Lit, t.length = n → (∀ o ∈ off, termSat t o = false) →
      loadG on wts t ≤ b)
    (hwt : s * b < wtSumG on wts)
    (hslot : PadSlotAll (on ++ off))
    (d : Nat) (terms : List (List Lit)) (hcount : terms.length = s) :
    ¬ ∀ a ∈ padFamD d on ++ padFamD d off, dnfVal terms a == satOfBits a := by
  obtain ⟨L, LO, V, W, S, T⟩ := cert_spine on off wts n b hlen holen hwts hon
    hoffsat hscan hslot d
  refine kills (n + d) (padFamD d on) wts (padFamD d off) b L V W S terms s hcount ?_
  rw [T]
  exact hwt

/-! ### THE AXIOM AUDIT (the discipline: every new theorem audited) -/

#print axioms replicate_append_one
#print axioms map_ext
#print axioms any_congr_pt
#print axioms padFamD_length
#print axioms padFamD_width
#print axioms padFamD_pt_append
#print axioms padFamD_embed
#print axioms termSat_append_one
#print axioms termSat_replicate_any_zeros
#print axioms termSat_lift_any
#print axioms dnfVal_lift
#print axioms correct_liftDNF
#print axioms zip_map_fst
#print axioms foldl_map_pair
#print axioms loadG_map_pts
#print axioms termSat_pad_split
#print axioms loadG_padFam_le
#print axioms wtSumG_padFam
#print axioms wcert_pad_step
#print axioms kills_pad_step
#print axioms cert_spine
#print axioms kills_spine
