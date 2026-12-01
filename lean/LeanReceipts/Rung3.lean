import LeanReceipts.Rung2

/-!
# RUNG THREE: the 6-point antichecker A6 vs 3-term DNFs - the dual certificate, proven

A6 = A5 plus a3 = '10101000' (the record's run-189 extraction: the deterministic
restart-0 greedy at s=3; the previous step's 5-point set still admitted the 3-cover
['01******', '100*****', '101001**'] - the a3 point breaks it). The dual certificate:
the uniform measure on the 4 ON points, M = 1 (every subcube avoiding the two OFF
points covers at most one ON point - the complete 6,113-admissible-cube scan), the
total mass 4 > 3 - no 3-cover by weak duality.

The proof reuses rung two's machinery verbatim: geo_gen (Rung2.lean) gives the three
NEW pairwise geometry lemmas (the three rung-two pairs are imported); dnf_split3 is
dnf_split's three-cube form; the pigeonhole: 4 ON points in 3 cubes - some cube covers
two of them, the geometry puts an OFF point inside it, the DNF misclassifies it.
-/

/-- GEOMETRY (pair a / a3): a cube covering both contains FALSE. -/
theorem geo_a_a3 (c : List Lit)
    (h1 : termSat c [false, true, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, true, false, true, false, false, false] = true) :
    termSat c [false, false, false, false, false, false, false, false] = true :=
  geo_gen c [false, true, false, false, false, false, false, false] [true, false, true, false, true, false, false, false] [false, false, false, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair NOT-FALSE / a3): a cube covering both contains OFF2. -/
theorem geo_nf_a3 (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, true, false, true, false, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, false] [true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a2 / a3): a cube covering both contains OFF2. -/
theorem geo_a2_a3 (c : List Lit)
    (h1 : termSat c [true, false, true, false, false, true, false, false] = true)
    (h2 : termSat c [true, false, true, false, true, false, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, true, false, false, true, false, false] [true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- The six A6 membership facts (the points written as in A6's definition). -/
theorem a6_a_mem : false :: true :: List.replicate 6 false ∈ A6 := by simp [A6]
theorem a6_false_mem : List.replicate 8 false ∈ A6 := by simp [A6]
theorem a6_nf_mem : true :: List.replicate 7 false ∈ A6 := by simp [A6]
theorem a6_off2_mem : true :: false :: true :: List.replicate 5 false ∈ A6 := by simp [A6]
theorem a6_a2_mem : true :: false :: true :: false :: false :: true :: List.replicate 2 false ∈ A6 := by simp [A6]
theorem a6_a3_mem : true :: false :: true :: false :: true :: List.replicate 3 false ∈ A6 := by simp [A6]

/-- dnf_split3: a DNF correct on an ON point covers it from one of its three cubes. -/
theorem dnf_split3 (p1 p2 p3 : List Lit) (s : List Bool)
    (hcorr : Correct3 p1 p2 p3) (hmem : s ∈ A6) (hs : satOfBits s = true) :
    termSat p1 s = true ∨ termSat p2 s = true ∨ termSat p3 s = true := by
  have hx := hcorr s hmem
  rw [hs] at hx
  simp only [dnfVal, List.any_cons, List.any_nil] at hx
  cases hb1 : termSat p1 s with
  | true => exact Or.inl rfl
  | false =>
    simp only [hb1, Bool.false_or] at hx
    cases hb2 : termSat p2 s with
    | true => exact Or.inr (Or.inl rfl)
    | false =>
      simp only [hb2, Bool.false_or] at hx
      cases hb3 : termSat p3 s with
      | true => exact Or.inr (Or.inr rfl)
      | false => simp [hb3] at hx

/-- The err on the FALSE point (the 3-term DNF). -/
theorem false3_err (p1 p2 p3 : List Lit)
    (hcov : dnfVal [p1, p2, p3] [false, false, false, false, false, false, false, false] = true)
    (hcorr : Correct3 p1 p2 p3) : False := by
  have h := hcorr [false, false, false, false, false, false, false, false] a6_false_mem
  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h

/-- The err on the OFF2 point (the 3-term DNF). -/
theorem off23_err (p1 p2 p3 : List Lit)
    (hcov : dnfVal [p1, p2, p3] [true, false, true, false, false, false, false, false] = true)
    (hcorr : Correct3 p1 p2 p3) : False := by
  have h := hcorr [true, false, true, false, false, false, false, false] a6_off2_mem
  simp [hcov, satOfBits, parseLen, parseLenF, satF, evalF] at h

/-- The pigeonhole: 4 ON points in 3 cubes - some cube covers two of them; the
geometry puts an OFF point inside that cube; the DNF misclassifies the OFF point.
The case tree is generated (every assignment of the four points to the three cubes
hits a shared cube before the fourth assignment completes). -/
theorem rung3_false (p1 p2 p3 : List Lit) (hcorr : Correct3 p1 p2 p3) : False := by
  have hon1 := dnf_split3 p1 p2 p3 [false, true, false, false, false, false, false, false] hcorr a6_a_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon2 := dnf_split3 p1 p2 p3 [true, false, false, false, false, false, false, false] hcorr a6_nf_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon3 := dnf_split3 p1 p2 p3 [true, false, true, false, false, true, false, false] hcorr a6_a2_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon4 := dnf_split3 p1 p2 p3 [true, false, true, false, true, false, false, false] hcorr a6_a3_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  cases hon1 with
  | inl h00 =>
    cases hon2 with
    | inl h10 =>
      have geo := geo_a_nf p1 h00 h10
      exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr r1 =>
      cases r1 with
      | inl h11 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_a_a2 p1 h00 h20
          exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr r2 =>
          cases r2 with
          | inl h21 =>
            have geo := geo_nf_a2 p2 h11 h21
            exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr h22 =>
            cases hon4 with
            | inl h30 =>
              have geo := geo_a_a3 p1 h00 h30
              exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr r3 =>
              cases r3 with
              | inl h31 =>
                have geo := geo_nf_a3 p2 h11 h31
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h32 =>
                have geo := geo_a2_a3 p3 h22 h32
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr h12 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_a_a2 p1 h00 h20
          exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr r2 =>
          cases r2 with
          | inl h21 =>
            cases hon4 with
            | inl h30 =>
              have geo := geo_a_a3 p1 h00 h30
              exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr r3 =>
              cases r3 with
              | inl h31 =>
                have geo := geo_a2_a3 p2 h21 h31
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h32 =>
                have geo := geo_nf_a3 p3 h12 h32
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr h22 =>
            have geo := geo_nf_a2 p3 h12 h22
            exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
  | inr r0 =>
    cases r0 with
    | inl h01 =>
      cases hon2 with
      | inl h10 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_nf_a2 p1 h10 h20
          exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr r2 =>
          cases r2 with
          | inl h21 =>
            have geo := geo_a_a2 p2 h01 h21
            exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr h22 =>
            cases hon4 with
            | inl h30 =>
              have geo := geo_nf_a3 p1 h10 h30
              exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr r3 =>
              cases r3 with
              | inl h31 =>
                have geo := geo_a_a3 p2 h01 h31
                exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h32 =>
                have geo := geo_a2_a3 p3 h22 h32
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr r1 =>
        cases r1 with
        | inl h11 =>
          have geo := geo_a_nf p2 h01 h11
          exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr h12 =>
          cases hon3 with
          | inl h20 =>
            cases hon4 with
            | inl h30 =>
              have geo := geo_a2_a3 p1 h20 h30
              exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr r3 =>
              cases r3 with
              | inl h31 =>
                have geo := geo_a_a3 p2 h01 h31
                exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h32 =>
                have geo := geo_nf_a3 p3 h12 h32
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr r2 =>
            cases r2 with
            | inl h21 =>
              have geo := geo_a_a2 p2 h01 h21
              exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h22 =>
              have geo := geo_nf_a2 p3 h12 h22
              exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr h02 =>
      cases hon2 with
      | inl h10 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_nf_a2 p1 h10 h20
          exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr r2 =>
          cases r2 with
          | inl h21 =>
            cases hon4 with
            | inl h30 =>
              have geo := geo_nf_a3 p1 h10 h30
              exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr r3 =>
              cases r3 with
              | inl h31 =>
                have geo := geo_a2_a3 p2 h21 h31
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h32 =>
                have geo := geo_a_a3 p3 h02 h32
                exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr h22 =>
            have geo := geo_a_a2 p3 h02 h22
            exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr r1 =>
        cases r1 with
        | inl h11 =>
          cases hon3 with
          | inl h20 =>
            cases hon4 with
            | inl h30 =>
              have geo := geo_a2_a3 p1 h20 h30
              exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr r3 =>
              cases r3 with
              | inl h31 =>
                have geo := geo_nf_a3 p2 h11 h31
                exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h32 =>
                have geo := geo_a_a3 p3 h02 h32
                exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr r2 =>
            cases r2 with
            | inl h21 =>
              have geo := geo_nf_a2 p2 h11 h21
              exact off23_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h22 =>
              have geo := geo_a_a2 p3 h02 h22
              exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr h12 =>
          have geo := geo_a_nf p3 h02 h12
          exact false3_err p1 p2 p3 (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr

/-- THE RUNG-THREE RECEIPT: no 3-term DNF is correct on A6. -/
theorem receipt_rung3 : ReceiptRung3 := fun p1 p2 p3 _ _ _ hc => rung3_false p1 p2 p3 hc
