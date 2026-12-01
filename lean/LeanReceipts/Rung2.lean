import LeanReceipts.Statement

/-!
# RUNG TWO: the 5-point antichecker vs 2-term DNFs - the DUAL certificate, proven

The dual certificate: the uniform measure on the 3 ON points (M = 1: every subcube
avoiding the OFF points covers at most one ON point; total mass 3 > 2). A 2-term DNF
correct on A5 would be a 2-cover of the ON points - covering at most 2. Contradiction.

The proof structure: `stepSat` (the per-position fact) + `geo_gen` (the recursion on
the tails over the pointwise triple-relation `Pointwise3` - no hypothesis threading,
one induction) applied three times to the concrete pairs; then the 8-case pigeonhole:
with three ON points in two cubes some cube covers two, the geometry puts an OFF point
inside it, the DNF misclassifies the OFF point.
-/

/-- The pointwise triple-relation: at every position, if the two covering points agree
then the OFF point carries that common bit. -/
inductive Pointwise3 : List Bool → List Bool → List Bool → Prop
  | nil : Pointwise3 [] [] []
  | cons {bp bq br : Bool} {p' q' r' : List Bool} :
      (bp = bq → br = bp) → Pointwise3 p' q' r' →
      Pointwise3 (bp :: p') (bq :: q') (br :: r')

/-- The two pointwise-proof helpers (term-level, no tactic blocks in the corollaries). -/
theorem p3_ne {bp bq br : Bool} (hne : bp ≠ bq) : bp = bq → br = bp :=
  fun hcon => absurd hcon hne
theorem p3_eq {bp br : Bool} (he : br = bp) : bp = bp → br = bp := fun _ => he


/-- The per-position fact: a literal satisfied by both p and q is satisfied by r,
whenever r carries the common bit at every agreement position. -/
theorem stepSat (l : Lit) (bp bq br : Bool)
    (h1 : litSat l bp = true) (h2 : litSat l bq = true)
    (hgeo : bp = bq → br = bp) : litSat l br = true := by
  cases l with
  | any => simp [litSat]
  | zero =>
    cases bp with
    | false =>
      cases bq with
      | false => have hg := hgeo rfl; simp [litSat, hg]
      | true => simp [litSat] at h2
    | true => simp [litSat] at h1
  | one =>
    cases bp with
    | false => simp [litSat] at h1
    | true =>
      cases bq with
      | false => simp [litSat] at h2
      | true => have hg := hgeo rfl; simp [litSat, hg]

/-- The geometry recursion: a cube covering both p and q covers every r that carries
the common bit at each agreement position (with matching lengths). -/
theorem geo_gen (c : List Lit) : ∀ (p q r : List Bool),
    termSat c p = true → termSat c q = true → p.length = r.length →
    Pointwise3 p q r →
    termSat c r = true := by
  induction c with
  | nil =>
    intro p q r h1 h2 hL h
    cases p with
    | cons bp p' => simp [termSat] at h1
    | nil =>
      cases r with
      | cons br r' =>
        simp only [List.length_cons, List.length_nil] at hL
        omega
      | nil => exact h1
  | cons l c' ih =>
    intro p q r h1 h2 hL h
    cases p with
    | nil => simp [termSat] at h1
    | cons bp p' =>
      cases q with
      | nil => simp [termSat] at h2
      | cons bq q' =>
        cases r with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hL
          omega
        | cons br r' =>
          simp only [termSat, Bool.and_eq_true] at h1 h2 ⊢
          cases h with
          | cons hg ht =>
            have hlen : p'.length = r'.length := by
              have h2' : p'.length + 1 = r'.length + 1 := hL
              omega
            exact ⟨stepSat l bp bq br h1.1 h2.1 hg, ih p' q' r' h1.2 h2.2 hlen ht⟩

/-- GEOMETRY (pair a / NOT-FALSE): a cube covering both contains FALSE. -/
theorem geo_a_nf (c : List Lit)
    (h1 : termSat c [false, true, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, false, false, false, false, false, false] = true) :
    termSat c [false, false, false, false, false, false, false, false] = true :=
  geo_gen c [false, true, false, false, false, false, false, false] [true, false, false, false, false, false, false, false] [false, false, false, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a / a2): a cube covering both contains FALSE. -/
theorem geo_a_a2 (c : List Lit)
    (h1 : termSat c [false, true, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, true, false, false, true, false, false] = true) :
    termSat c [false, false, false, false, false, false, false, false] = true :=
  geo_gen c [false, true, false, false, false, false, false, false] [true, false, true, false, false, true, false, false] [false, false, false, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair NOT-FALSE / a2): a cube covering both contains OFF2. -/
theorem geo_nf_a2 (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, true, false, false, true, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, false] [true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro hcon; simp at hcon) (Pointwise3.cons (by intro _; rfl) (Pointwise3.cons (by intro _; rfl) (Pointwise3.nil)))))))))

/-- The five A5 membership facts (the points written as in A5's definition). -/
theorem a5_a_mem : false :: true :: List.replicate 6 false ∈ A5 := by simp [A5]
theorem a5_false_mem : List.replicate 8 false ∈ A5 := by simp [A5]
theorem a5_nf_mem : true :: List.replicate 7 false ∈ A5 := by simp [A5]
theorem a5_off2_mem : true :: false :: true :: List.replicate 5 false ∈ A5 := by simp [A5]
theorem a5_a2_mem : true :: false :: true :: false :: false :: true :: List.replicate 2 false ∈ A5 := by simp [A5]

/-- dnf_split: a DNF correct on an ON point covers it from one of its two cubes. -/
theorem dnf_split (p1 p2 : List Lit) (s : List Bool)
    (hcorr : Correct2 p1 p2) (hmem : s ∈ A5) (hs : satOfBits s = true) :
    termSat p1 s = true ∨ termSat p2 s = true := by
  have hx := hcorr s hmem
  rw [hs] at hx
  simp only [dnfVal, List.any_cons, List.any_nil] at hx
  cases hb : termSat p1 s with
  | true => exact Or.inl rfl
  | false =>
    simp only [hb, Bool.false_or] at hx
    cases hb2 : termSat p2 s with
    | true => exact Or.inr rfl
    | false => simp [hb2] at hx

/-- The err on the FALSE point: the DNF says true where the label is false. -/
theorem false_err (p1 p2 : List Lit)
    (hcov : dnfVal [p1, p2] [false, false, false, false, false, false, false, false] = true)
    (hcorr : Correct2 p1 p2) : False := by
  have h := hcorr [false, false, false, false, false, false, false, false] a5_false_mem
  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h

/-- The err on the OFF2 point. -/
theorem off2_err (p1 p2 : List Lit)
    (hcov : dnfVal [p1, p2] [true, false, true, false, false, false, false, false] = true)
    (hcorr : Correct2 p1 p2) : False := by
  have h := hcorr [true, false, true, false, false, false, false, false] a5_off2_mem
  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h

/-- The 8-case pigeonhole: three ON points in two cubes - some cube covers two of them,
the geometry puts an OFF point inside that cube, the DNF misclassifies the OFF point. -/
theorem rung2_false (p1 p2 : List Lit) (hcorr : Correct2 p1 p2) : False := by
  have hon1 := dnf_split p1 p2 [false, true, false, false, false, false, false, false] hcorr a5_a_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon2 := dnf_split p1 p2 [true, false, false, false, false, false, false, false] hcorr a5_nf_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon3 := dnf_split p1 p2 [true, false, true, false, false, true, false, false] hcorr a5_a2_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  cases hon1 with
  | inl h11 =>
    cases hon2 with
    | inl h12 =>
      have geo := geo_a_nf p1 h11 h12
      exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr h12 =>
      cases hon3 with
      | inl h13 =>
        have geo := geo_a_a2 p1 h11 h13
        exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr h13 =>
        have geo := geo_nf_a2 p2 h12 h13
        exact off2_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
  | inr h11 =>
    cases hon2 with
    | inl h12 =>
      cases hon3 with
      | inl h13 =>
        have geo := geo_nf_a2 p1 h12 h13
        exact off2_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr h13 =>
        have geo := geo_a_a2 p2 h11 h13
        exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr h12 =>
      have geo := geo_a_nf p2 h11 h12
      exact false_err p1 p2 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr

/-- THE RUNG-TWO RECEIPT: no 2-term DNF is correct on A5. -/
theorem receipt_rung2 : ReceiptRung2 := fun p1 p2 _ _ hc => rung2_false p1 p2 hc
