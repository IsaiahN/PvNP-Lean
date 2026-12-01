import LeanReceipts.Rung4

/-!
# RUNG FIVE: the certificate subset vs 5-term DNFs - the dual certificate, proven

From run 191's LP certificate: nu* = 6 > 5 - six ON points pairwise non-co-coverable
(every subcube covering two contains an OFF point). The Move-2 weight sequence stays
integral: 3, 4, 5, 6 - the certificate at rung s is (s+1) mutually OFF-separated ON
points. The pigeonhole: 6 points in 5 cubes forces a shared cube; the geometry puts an
OFF point inside it; the DNF errs. The tree is generated (6 points, 5 cubes).
-/

/-- GEOMETRY (pair c1 / b): a cube covering both contains fls. -/
theorem geo_c1_b (c : List Lit)
    (h1 : termSat c [false, true, true, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, false, false, false, false, false, true] = true) :
    termSat c [false, false, false, false, false, false, false, false] = true :=
  geo_gen c [false, true, true, false, false, false, false, false] [true, false, false, false, false, false, false, true] [false, false, false, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair c1 / e): a cube covering both contains o2. -/
theorem geo_c1_e (c : List Lit)
    (h1 : termSat c [false, true, true, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, true, false, false, true, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [false, true, true, false, false, false, false, false] [true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair c1 / a3): a cube covering both contains o2. -/
theorem geo_c1_a3 (c : List Lit)
    (h1 : termSat c [false, true, true, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, true, false, true, false, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [false, true, true, false, false, false, false, false] [true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair c1 / a4): a cube covering both contains o6. -/
theorem geo_c1_a4 (c : List Lit)
    (h1 : termSat c [false, true, true, false, false, false, false, false] = true)
    (h2 : termSat c [true, true, true, false, false, false, true, false] = true) :
    termSat c [true, true, true, false, false, false, false, false] = true :=
  geo_gen c [false, true, true, false, false, false, false, false] [true, true, true, false, false, false, true, false] [true, true, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair c1 / f): a cube covering both contains o6. -/
theorem geo_c1_f (c : List Lit)
    (h1 : termSat c [false, true, true, false, false, false, false, false] = true)
    (h2 : termSat c [true, true, true, false, true, true, false, false] = true) :
    termSat c [true, true, true, false, false, false, false, false] = true :=
  geo_gen c [false, true, true, false, false, false, false, false] [true, true, true, false, true, true, false, false] [true, true, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair b / e): a cube covering both contains o2. -/
theorem geo_b_e (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, true] = true)
    (h2 : termSat c [true, false, true, false, false, true, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, true] [true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair b / f): a cube covering both contains o2. -/
theorem geo_b_f (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, true] = true)
    (h2 : termSat c [true, true, true, false, true, true, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, true] [true, true, true, false, true, true, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair e / a3): a cube covering both contains o2. -/
theorem geo_e_a3 (c : List Lit)
    (h1 : termSat c [true, false, true, false, false, true, false, false] = true)
    (h2 : termSat c [true, false, true, false, true, false, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, true, false, false, true, false, false] [true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair e / a4): a cube covering both contains o2. -/
theorem geo_e_a4 (c : List Lit)
    (h1 : termSat c [true, false, true, false, false, true, false, false] = true)
    (h2 : termSat c [true, true, true, false, false, false, true, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, true, false, false, true, false, false] [true, true, true, false, false, false, true, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair e / f): a cube covering both contains o11. -/
theorem geo_e_f (c : List Lit)
    (h1 : termSat c [true, false, true, false, false, true, false, false] = true)
    (h2 : termSat c [true, true, true, false, true, true, false, false] = true) :
    termSat c [true, false, true, false, true, true, false, false] = true :=
  geo_gen c [true, false, true, false, false, true, false, false] [true, true, true, false, true, true, false, false] [true, false, true, false, true, true, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a3 / f): a cube covering both contains o11. -/
theorem geo_a3_f (c : List Lit)
    (h1 : termSat c [true, false, true, false, true, false, false, false] = true)
    (h2 : termSat c [true, true, true, false, true, true, false, false] = true) :
    termSat c [true, false, true, false, true, true, false, false] = true :=
  geo_gen c [true, false, true, false, true, false, false, false] [true, true, true, false, true, true, false, false] [true, false, true, false, true, true, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a4 / f): a cube covering both contains o6. -/
theorem geo_a4_f (c : List Lit)
    (h1 : termSat c [true, true, true, false, false, false, true, false] = true)
    (h2 : termSat c [true, true, true, false, true, true, false, false] = true) :
    termSat c [true, true, true, false, false, false, false, false] = true :=
  geo_gen c [true, true, true, false, false, false, true, false] [true, true, true, false, true, true, false, false] [true, true, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- The certificate-subset membership facts (the points written as in A8's definition). -/
theorem a8_c1_mem : false :: true :: true :: false :: false :: false :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_b_mem : true :: false :: false :: false :: false :: false :: false :: true :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_e_mem : true :: false :: true :: false :: false :: true :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_a3_mem : true :: false :: true :: false :: true :: false :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_a4_mem : true :: true :: true :: false :: false :: false :: true :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_f_mem : true :: true :: true :: false :: true :: true :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_fls_mem : false :: false :: false :: false :: false :: false :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_o11_mem : true :: false :: true :: false :: true :: true :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_o2_mem : true :: false :: true :: false :: false :: false :: false :: false :: [] ∈ Cert5 := by simp [Cert5]
theorem a8_o6_mem : true :: true :: true :: false :: false :: false :: false :: false :: [] ∈ Cert5 := by simp [Cert5]

/-- dnf_split5: a DNF correct on an ON point covers it from one of its five cubes. -/
theorem dnf_split5 (p1 p2 p3 p4 p5 : List Lit) (s : List Bool)
    (hcorr : Correct5 p1 p2 p3 p4 p5) (hmem : s ∈ Cert5) (hs : satOfBits s = true) :
    termSat p1 s = true ∨ termSat p2 s = true ∨ termSat p3 s = true ∨ termSat p4 s = true ∨ termSat p5 s = true := by
  have hx := hcorr s hmem
  rw [hs] at hx
  simp only [dnfVal, List.any_cons, List.any_nil] at hx
  cases hb1 : termSat p1 s with
  | true => exact (Or.inl rfl)
  | false =>
    simp only [hb1, Bool.false_or] at hx
    cases hb2 : termSat p2 s with
    | true => exact Or.inr ((Or.inl rfl))
    | false =>
      simp only [hb2, Bool.false_or] at hx
      cases hb3 : termSat p3 s with
      | true => exact Or.inr (Or.inr ((Or.inl rfl)))
      | false =>
        simp only [hb3, Bool.false_or] at hx
        cases hb4 : termSat p4 s with
        | true => exact Or.inr (Or.inr (Or.inr ((Or.inl rfl))))
        | false =>
          simp only [hb4, Bool.false_or] at hx
          cases hb5 : termSat p5 s with
          | true => exact Or.inr (Or.inr (Or.inr ((Or.inr rfl))))
          | false => simp [hb5] at hx
/-- The err on any OFF point of A8 (the 5-term DNF says true where the label is false). -/
theorem err5 (p1 p2 p3 p4 p5 : List Lit) (s : List Bool)
    (hs : satOfBits s = false) (hmem : s ∈ Cert5)
    (hcov : dnfVal [p1, p2, p3, p4, p5] s = true)
    (hcorr : Correct5 p1 p2 p3 p4 p5) : False := by
  have h := hcorr s hmem
  rw [hs] at h
  simp [hcov] at h

/-- The OFF labels of the certificate subset. -/
theorem a8_fls_false : satOfBits [false, false, false, false, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a8_o11_false : satOfBits [true, false, true, false, true, true, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a8_o2_false : satOfBits [true, false, true, false, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a8_o6_false : satOfBits [true, true, true, false, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- The pigeonhole: 6 certified ON points in 5 cubes - some cube covers two of them,
the geometry puts an OFF point inside that cube, the DNF errs on it. Generated. -/
theorem rung5_false (p1 p2 p3 p4 p5 : List Lit) (hcorr : Correct5 p1 p2 p3 p4 p5) : False := by
  have hon1 := dnf_split5 p1 p2 p3 p4 p5 [false, true, true, false, false, false, false, false] hcorr a8_c1_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon2 := dnf_split5 p1 p2 p3 p4 p5 [true, false, false, false, false, false, false, true] hcorr a8_b_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon3 := dnf_split5 p1 p2 p3 p4 p5 [true, false, true, false, false, true, false, false] hcorr a8_e_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon4 := dnf_split5 p1 p2 p3 p4 p5 [true, false, true, false, true, false, false, false] hcorr a8_a3_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon5 := dnf_split5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, true, false] hcorr a8_a4_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon6 := dnf_split5 p1 p2 p3 p4 p5 [true, true, true, false, true, true, false, false] hcorr a8_f_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  cases hon1 with
  | inl h00 =>
    cases hon2 with
    | inl h10 =>
      have geo := geo_c1_b p1 h00 h10
      exact err5 p1 p2 p3 p4 p5 [false, false, false, false, false, false, false, false] a8_fls_false a8_fls_mem
          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr t10 =>
      cases t10 with
      | inl h11 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_c1_e p1 h00 h20
          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t20 =>
          cases t20 with
          | inl h21 =>
            have geo := geo_b_e p2 h11 h21
            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t21 =>
            cases t21 with
            | inl h22 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_c1_a3 p1 h00 h30
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_b_a3 p2 h11 h31
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_e_a3 p3 h22 h32
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t32 =>
                    cases t32 with
                    | inl h33 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_a3_a4 p4 h33 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h34 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_a3_a4 p5 h34 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t22 =>
              cases t22 with
              | inl h23 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_c1_a3 p1 h00 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_b_a3 p2 h11 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_e_a4 p4 h23 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        have geo := geo_e_a3 p4 h23 h33
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_c1_a4 p1 h00 h40
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_b_a4 p2 h11 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_e_a4 p4 h23 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_a3_a4 p5 h34 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h24 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_c1_a3 p1 h00 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_b_a3 p2 h11 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_e_a4 p5 h24 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_c1_a4 p1 h00 h40
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_b_a4 p2 h11 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_a3_a4 p4 h33 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_e_a4 p5 h24 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        have geo := geo_e_a3 p5 h24 h34
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr t11 =>
        cases t11 with
        | inl h12 =>
          cases hon3 with
          | inl h20 =>
            have geo := geo_c1_e p1 h00 h20
            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t20 =>
            cases t20 with
            | inl h21 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_c1_a3 p1 h00 h30
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_e_a3 p2 h21 h31
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_b_a3 p3 h12 h32
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t32 =>
                    cases t32 with
                    | inl h33 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_a3_a4 p4 h33 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h34 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_a3_a4 p5 h34 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t21 =>
              cases t21 with
              | inl h22 =>
                have geo := geo_b_e p3 h12 h22
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t22 =>
                cases t22 with
                | inl h23 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_c1_a3 p1 h00 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_e_a4 p4 h23 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_b_a3 p3 h12 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          have geo := geo_e_a3 p4 h23 h33
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_c1_a4 p1 h00 h40
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_b_a4 p3 h12 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_e_a4 p4 h23 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_a3_a4 p5 h34 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h24 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_c1_a3 p1 h00 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_e_a4 p5 h24 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_b_a3 p3 h12 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_c1_a4 p1 h00 h40
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_b_a4 p3 h12 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_a3_a4 p4 h33 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_e_a4 p5 h24 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          have geo := geo_e_a3 p5 h24 h34
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t12 =>
          cases t12 with
          | inl h13 =>
            cases hon3 with
            | inl h20 =>
              have geo := geo_c1_e p1 h00 h20
              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_c1_a3 p1 h00 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_e_a3 p2 h21 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_b_a4 p4 h13 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        have geo := geo_b_a3 p4 h13 h33
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_c1_a4 p1 h00 h40
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_e_a4 p2 h21 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_b_a4 p4 h13 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_a3_a4 p5 h34 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_c1_a3 p1 h00 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_b_a4 p4 h13 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_e_a3 p3 h22 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          have geo := geo_b_a3 p4 h13 h33
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_c1_a4 p1 h00 h40
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_e_a4 p3 h22 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_b_a4 p4 h13 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_a3_a4 p5 h34 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t22 =>
                  cases t22 with
                  | inl h23 =>
                    have geo := geo_b_e p4 h13 h23
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h24 =>
                    cases hon4 with
                    | inl h30 =>
                      have geo := geo_c1_a3 p1 h00 h30
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_c1_a4 p1 h00 h40
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_a3_a4 p2 h31 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_b_a4 p4 h13 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_e_a4 p5 h24 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_c1_a4 p1 h00 h40
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_a3_a4 p3 h32 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_b_a4 p4 h13 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_e_a4 p5 h24 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_b_a3 p4 h13 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_e_a3 p5 h24 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr h14 =>
            cases hon3 with
            | inl h20 =>
              have geo := geo_c1_e p1 h00 h20
              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_c1_a3 p1 h00 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_e_a3 p2 h21 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_b_a4 p5 h14 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_c1_a4 p1 h00 h40
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_e_a4 p2 h21 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_a3_a4 p4 h33 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_b_a4 p5 h14 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        have geo := geo_b_a3 p5 h14 h34
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_c1_a3 p1 h00 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_c1_a4 p1 h00 h40
                        exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_b_a4 p5 h14 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_e_a3 p3 h22 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_c1_a4 p1 h00 h40
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_e_a4 p3 h22 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_a3_a4 p4 h33 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_b_a4 p5 h14 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          have geo := geo_b_a3 p5 h14 h34
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t22 =>
                  cases t22 with
                  | inl h23 =>
                    cases hon4 with
                    | inl h30 =>
                      have geo := geo_c1_a3 p1 h00 h30
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_c1_a4 p1 h00 h40
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_a3_a4 p2 h31 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_e_a4 p4 h23 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_b_a4 p5 h14 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_c1_a4 p1 h00 h40
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_c1_f p1 h00 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_a3_a4 p3 h32 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_e_a4 p4 h23 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_b_a4 p5 h14 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_e_a3 p4 h23 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_b_a3 p5 h14 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h24 =>
                    have geo := geo_b_e p5 h14 h24
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
  | inr t00 =>
    cases t00 with
    | inl h01 =>
      cases hon2 with
      | inl h10 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_b_e p1 h10 h20
          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t20 =>
          cases t20 with
          | inl h21 =>
            have geo := geo_c1_e p2 h01 h21
            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t21 =>
            cases t21 with
            | inl h22 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_b_a3 p1 h10 h30
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_c1_a3 p2 h01 h31
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_e_a3 p3 h22 h32
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t32 =>
                    cases t32 with
                    | inl h33 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_a3_a4 p4 h33 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h34 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_a3_a4 p5 h34 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t22 =>
              cases t22 with
              | inl h23 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_b_a3 p1 h10 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_c1_a3 p2 h01 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_e_a4 p4 h23 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        have geo := geo_e_a3 p4 h23 h33
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_b_a4 p1 h10 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_c1_a4 p2 h01 h41
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_e_a4 p4 h23 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_a3_a4 p5 h34 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h24 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_b_a3 p1 h10 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_c1_a3 p2 h01 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_e_a4 p5 h24 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_b_a4 p1 h10 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_c1_a4 p2 h01 h41
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_a3_a4 p4 h33 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_e_a4 p5 h24 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        have geo := geo_e_a3 p5 h24 h34
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr t10 =>
        cases t10 with
        | inl h11 =>
          have geo := geo_c1_b p2 h01 h11
          exact err5 p1 p2 p3 p4 p5 [false, false, false, false, false, false, false, false] a8_fls_false a8_fls_mem
              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t11 =>
          cases t11 with
          | inl h12 =>
            cases hon3 with
            | inl h20 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_e_a3 p1 h20 h30
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_c1_a3 p2 h01 h31
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_b_a3 p3 h12 h32
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t32 =>
                    cases t32 with
                    | inl h33 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_a3_a4 p4 h33 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h34 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_a3_a4 p5 h34 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                have geo := geo_c1_e p2 h01 h21
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  have geo := geo_b_e p3 h12 h22
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t22 =>
                  cases t22 with
                  | inl h23 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_e_a4 p4 h23 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_c1_a3 p2 h01 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_b_a3 p3 h12 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_e_a3 p4 h23 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_c1_a4 p2 h01 h41
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_b_a4 p3 h12 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_e_a4 p4 h23 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_a3_a4 p5 h34 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h24 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_e_a4 p5 h24 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_c1_a3 p2 h01 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_b_a3 p3 h12 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_c1_a4 p2 h01 h41
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_b_a4 p3 h12 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_a3_a4 p4 h33 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_e_a4 p5 h24 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_e_a3 p5 h24 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t12 =>
            cases t12 with
            | inl h13 =>
              cases hon3 with
              | inl h20 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_e_a3 p1 h20 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_c1_a3 p2 h01 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_b_a4 p4 h13 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        have geo := geo_b_a3 p4 h13 h33
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_e_a4 p1 h20 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_c1_a4 p2 h01 h41
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_b_a4 p4 h13 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_a3_a4 p5 h34 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t20 =>
                cases t20 with
                | inl h21 =>
                  have geo := geo_c1_e p2 h01 h21
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t21 =>
                  cases t21 with
                  | inl h22 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_b_a4 p4 h13 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_c1_a3 p2 h01 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_e_a3 p3 h22 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_b_a3 p4 h13 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_c1_a4 p2 h01 h41
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_e_a4 p3 h22 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_b_a4 p4 h13 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_a3_a4 p5 h34 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t22 =>
                    cases t22 with
                    | inl h23 =>
                      have geo := geo_b_e p4 h13 h23
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h24 =>
                      cases hon4 with
                      | inl h30 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_a3_a4 p1 h30 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_c1_a4 p2 h01 h41
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_b_a4 p4 h13 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_e_a4 p5 h24 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t30 =>
                        cases t30 with
                        | inl h31 =>
                          have geo := geo_c1_a3 p2 h01 h31
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t31 =>
                          cases t31 with
                          | inl h32 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_c1_a4 p2 h01 h41
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_a3_a4 p3 h32 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_b_a4 p4 h13 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_e_a4 p5 h24 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t32 =>
                            cases t32 with
                            | inl h33 =>
                              have geo := geo_b_a3 p4 h13 h33
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h34 =>
                              have geo := geo_e_a3 p5 h24 h34
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h14 =>
              cases hon3 with
              | inl h20 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_e_a3 p1 h20 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_c1_a3 p2 h01 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_b_a4 p5 h14 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_e_a4 p1 h20 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_c1_a4 p2 h01 h41
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_a3_a4 p4 h33 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_b_a4 p5 h14 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        have geo := geo_b_a3 p5 h14 h34
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t20 =>
                cases t20 with
                | inl h21 =>
                  have geo := geo_c1_e p2 h01 h21
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t21 =>
                  cases t21 with
                  | inl h22 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_c1_a4 p2 h01 h41
                          exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_b_a4 p5 h14 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_c1_a3 p2 h01 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_e_a3 p3 h22 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_c1_a4 p2 h01 h41
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_e_a4 p3 h22 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_a3_a4 p4 h33 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_b_a4 p5 h14 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_b_a3 p5 h14 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t22 =>
                    cases t22 with
                    | inl h23 =>
                      cases hon4 with
                      | inl h30 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_a3_a4 p1 h30 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_c1_a4 p2 h01 h41
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_e_a4 p4 h23 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_b_a4 p5 h14 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t30 =>
                        cases t30 with
                        | inl h31 =>
                          have geo := geo_c1_a3 p2 h01 h31
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t31 =>
                          cases t31 with
                          | inl h32 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_c1_f p2 h01 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_c1_a4 p2 h01 h41
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_a3_a4 p3 h32 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_e_a4 p4 h23 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_b_a4 p5 h14 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t32 =>
                            cases t32 with
                            | inl h33 =>
                              have geo := geo_e_a3 p4 h23 h33
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h34 =>
                              have geo := geo_b_a3 p5 h14 h34
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h24 =>
                      have geo := geo_b_e p5 h14 h24
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr t01 =>
      cases t01 with
      | inl h02 =>
        cases hon2 with
        | inl h10 =>
          cases hon3 with
          | inl h20 =>
            have geo := geo_b_e p1 h10 h20
            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t20 =>
            cases t20 with
            | inl h21 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_b_a3 p1 h10 h30
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_e_a3 p2 h21 h31
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_c1_a3 p3 h02 h32
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t32 =>
                    cases t32 with
                    | inl h33 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_a3_a4 p4 h33 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h34 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_a3_a4 p5 h34 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t21 =>
              cases t21 with
              | inl h22 =>
                have geo := geo_c1_e p3 h02 h22
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t22 =>
                cases t22 with
                | inl h23 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_b_a3 p1 h10 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_e_a4 p4 h23 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_c1_a3 p3 h02 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          have geo := geo_e_a3 p4 h23 h33
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_b_a4 p1 h10 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_c1_a4 p3 h02 h42
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_e_a4 p4 h23 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_a3_a4 p5 h34 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h24 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_b_a3 p1 h10 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_e_a4 p5 h24 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_c1_a3 p3 h02 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_b_a4 p1 h10 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_c1_a4 p3 h02 h42
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_a3_a4 p4 h33 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_e_a4 p5 h24 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          have geo := geo_e_a3 p5 h24 h34
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t10 =>
          cases t10 with
          | inl h11 =>
            cases hon3 with
            | inl h20 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_e_a3 p1 h20 h30
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_b_a3 p2 h11 h31
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_c1_a3 p3 h02 h32
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t32 =>
                    cases t32 with
                    | inl h33 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_a3_a4 p4 h33 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h34 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_a3_a4 p5 h34 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                have geo := geo_b_e p2 h11 h21
                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  have geo := geo_c1_e p3 h02 h22
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t22 =>
                  cases t22 with
                  | inl h23 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_e_a4 p4 h23 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_b_a3 p2 h11 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_c1_a3 p3 h02 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_e_a3 p4 h23 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_b_a4 p2 h11 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_c1_a4 p3 h02 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_e_a4 p4 h23 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_a3_a4 p5 h34 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h24 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_e_a4 p5 h24 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_b_a3 p2 h11 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_c1_a3 p3 h02 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_b_a4 p2 h11 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_c1_a4 p3 h02 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_a3_a4 p4 h33 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_e_a4 p5 h24 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_e_a3 p5 h24 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t11 =>
            cases t11 with
            | inl h12 =>
              have geo := geo_c1_b p3 h02 h12
              exact err5 p1 p2 p3 p4 p5 [false, false, false, false, false, false, false, false] a8_fls_false a8_fls_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t12 =>
              cases t12 with
              | inl h13 =>
                cases hon3 with
                | inl h20 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_e_a3 p1 h20 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_b_a4 p4 h13 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_c1_a3 p3 h02 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          have geo := geo_b_a3 p4 h13 h33
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_e_a4 p1 h20 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_c1_a4 p3 h02 h42
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_b_a4 p4 h13 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_a3_a4 p5 h34 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t20 =>
                  cases t20 with
                  | inl h21 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_b_a4 p4 h13 h43
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_e_a3 p2 h21 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_c1_a3 p3 h02 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_b_a3 p4 h13 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_e_a4 p2 h21 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_c1_a4 p3 h02 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_b_a4 p4 h13 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_a3_a4 p5 h34 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t21 =>
                    cases t21 with
                    | inl h22 =>
                      have geo := geo_c1_e p3 h02 h22
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t22 =>
                      cases t22 with
                      | inl h23 =>
                        have geo := geo_b_e p4 h13 h23
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h24 =>
                        cases hon4 with
                        | inl h30 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_a3_a4 p1 h30 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_c1_a4 p3 h02 h42
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_b_a4 p4 h13 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_e_a4 p5 h24 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t30 =>
                          cases t30 with
                          | inl h31 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_a3_a4 p2 h31 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_c1_a4 p3 h02 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_b_a4 p4 h13 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_e_a4 p5 h24 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t31 =>
                            cases t31 with
                            | inl h32 =>
                              have geo := geo_c1_a3 p3 h02 h32
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t32 =>
                              cases t32 with
                              | inl h33 =>
                                have geo := geo_b_a3 p4 h13 h33
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h34 =>
                                have geo := geo_e_a3 p5 h24 h34
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h14 =>
                cases hon3 with
                | inl h20 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_e_a3 p1 h20 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_b_a4 p5 h14 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_c1_a3 p3 h02 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_e_a4 p1 h20 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_c1_a4 p3 h02 h42
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_a3_a4 p4 h33 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_b_a4 p5 h14 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          have geo := geo_b_a3 p5 h14 h34
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t20 =>
                  cases t20 with
                  | inl h21 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_c1_a4 p3 h02 h42
                            exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_b_a4 p5 h14 h44
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_e_a3 p2 h21 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_c1_a3 p3 h02 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_e_a4 p2 h21 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_c1_a4 p3 h02 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_a3_a4 p4 h33 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_b_a4 p5 h14 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_b_a3 p5 h14 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t21 =>
                    cases t21 with
                    | inl h22 =>
                      have geo := geo_c1_e p3 h02 h22
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t22 =>
                      cases t22 with
                      | inl h23 =>
                        cases hon4 with
                        | inl h30 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_a3_a4 p1 h30 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_c1_a4 p3 h02 h42
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_e_a4 p4 h23 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_b_a4 p5 h14 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t30 =>
                          cases t30 with
                          | inl h31 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_c1_f p3 h02 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_a3_a4 p2 h31 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_c1_a4 p3 h02 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_e_a4 p4 h23 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_b_a4 p5 h14 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t31 =>
                            cases t31 with
                            | inl h32 =>
                              have geo := geo_c1_a3 p3 h02 h32
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t32 =>
                              cases t32 with
                              | inl h33 =>
                                have geo := geo_e_a3 p4 h23 h33
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h34 =>
                                have geo := geo_b_a3 p5 h14 h34
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h24 =>
                        have geo := geo_b_e p5 h14 h24
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr t02 =>
        cases t02 with
        | inl h03 =>
          cases hon2 with
          | inl h10 =>
            cases hon3 with
            | inl h20 =>
              have geo := geo_b_e p1 h10 h20
              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_b_a3 p1 h10 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_e_a3 p2 h21 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_c1_a4 p4 h03 h43
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        have geo := geo_c1_a3 p4 h03 h33
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_b_a4 p1 h10 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_e_a4 p2 h21 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_c1_a4 p4 h03 h43
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_a3_a4 p5 h34 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_b_a3 p1 h10 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_c1_a4 p4 h03 h43
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_e_a3 p3 h22 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          have geo := geo_c1_a3 p4 h03 h33
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_b_a4 p1 h10 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_e_a4 p3 h22 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_c1_a4 p4 h03 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_a3_a4 p5 h34 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t22 =>
                  cases t22 with
                  | inl h23 =>
                    have geo := geo_c1_e p4 h03 h23
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h24 =>
                    cases hon4 with
                    | inl h30 =>
                      have geo := geo_b_a3 p1 h10 h30
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_b_a4 p1 h10 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_a3_a4 p2 h31 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_c1_a4 p4 h03 h43
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_e_a4 p5 h24 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_b_a4 p1 h10 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_a3_a4 p3 h32 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_c1_a4 p4 h03 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_e_a4 p5 h24 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_c1_a3 p4 h03 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_e_a3 p5 h24 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t10 =>
            cases t10 with
            | inl h11 =>
              cases hon3 with
              | inl h20 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_e_a3 p1 h20 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_b_a3 p2 h11 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_c1_a4 p4 h03 h43
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        have geo := geo_c1_a3 p4 h03 h33
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_e_a4 p1 h20 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_b_a4 p2 h11 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_c1_a4 p4 h03 h43
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_a3_a4 p5 h34 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t20 =>
                cases t20 with
                | inl h21 =>
                  have geo := geo_b_e p2 h11 h21
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t21 =>
                  cases t21 with
                  | inl h22 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_c1_a4 p4 h03 h43
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_b_a3 p2 h11 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_e_a3 p3 h22 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_c1_a3 p4 h03 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_b_a4 p2 h11 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_e_a4 p3 h22 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_c1_a4 p4 h03 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_a3_a4 p5 h34 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t22 =>
                    cases t22 with
                    | inl h23 =>
                      have geo := geo_c1_e p4 h03 h23
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h24 =>
                      cases hon4 with
                      | inl h30 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_a3_a4 p1 h30 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_b_a4 p2 h11 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_c1_a4 p4 h03 h43
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_e_a4 p5 h24 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t30 =>
                        cases t30 with
                        | inl h31 =>
                          have geo := geo_b_a3 p2 h11 h31
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t31 =>
                          cases t31 with
                          | inl h32 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_b_a4 p2 h11 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_a3_a4 p3 h32 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_c1_a4 p4 h03 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_e_a4 p5 h24 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t32 =>
                            cases t32 with
                            | inl h33 =>
                              have geo := geo_c1_a3 p4 h03 h33
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h34 =>
                              have geo := geo_e_a3 p5 h24 h34
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t11 =>
              cases t11 with
              | inl h12 =>
                cases hon3 with
                | inl h20 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_e_a3 p1 h20 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_c1_a4 p4 h03 h43
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_b_a3 p3 h12 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          have geo := geo_c1_a3 p4 h03 h33
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_e_a4 p1 h20 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_b_a4 p3 h12 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_c1_a4 p4 h03 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_a3_a4 p5 h34 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t20 =>
                  cases t20 with
                  | inl h21 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              have geo := geo_c1_a4 p4 h03 h43
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a4_f p5 h44 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_e_a3 p2 h21 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_b_a3 p3 h12 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_c1_a3 p4 h03 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_a3_f p5 h34 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_e_a4 p2 h21 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_b_a4 p3 h12 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_c1_a4 p4 h03 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_a3_a4 p5 h34 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t21 =>
                    cases t21 with
                    | inl h22 =>
                      have geo := geo_b_e p3 h12 h22
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t22 =>
                      cases t22 with
                      | inl h23 =>
                        have geo := geo_c1_e p4 h03 h23
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h24 =>
                        cases hon4 with
                        | inl h30 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_a3_a4 p1 h30 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_b_a4 p3 h12 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_c1_a4 p4 h03 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_e_a4 p5 h24 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t30 =>
                          cases t30 with
                          | inl h31 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_e_f p5 h24 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_a3_a4 p2 h31 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_b_a4 p3 h12 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_c1_a4 p4 h03 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_e_a4 p5 h24 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t31 =>
                            cases t31 with
                            | inl h32 =>
                              have geo := geo_b_a3 p3 h12 h32
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t32 =>
                              cases t32 with
                              | inl h33 =>
                                have geo := geo_c1_a3 p4 h03 h33
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h34 =>
                                have geo := geo_e_a3 p5 h24 h34
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t12 =>
                cases t12 with
                | inl h13 =>
                  have geo := geo_c1_b p4 h03 h13
                  exact err5 p1 p2 p3 p4 p5 [false, false, false, false, false, false, false, false] a8_fls_false a8_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h14 =>
                  cases hon3 with
                  | inl h20 =>
                    cases hon4 with
                    | inl h30 =>
                      have geo := geo_e_a3 p1 h20 h30
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_e_a4 p1 h20 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_a3_a4 p2 h31 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_c1_a4 p4 h03 h43
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_b_a4 p5 h14 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_e_a4 p1 h20 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_a3_a4 p3 h32 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_c1_a4 p4 h03 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_b_a4 p5 h14 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_c1_a3 p4 h03 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_b_a3 p5 h14 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t20 =>
                    cases t20 with
                    | inl h21 =>
                      cases hon4 with
                      | inl h30 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_a3_a4 p1 h30 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_e_a4 p2 h21 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_c1_a4 p4 h03 h43
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_b_a4 p5 h14 h44
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t30 =>
                        cases t30 with
                        | inl h31 =>
                          have geo := geo_e_a3 p2 h21 h31
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t31 =>
                          cases t31 with
                          | inl h32 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_e_a4 p2 h21 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_a3_a4 p3 h32 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_c1_a4 p4 h03 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_b_a4 p5 h14 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t32 =>
                            cases t32 with
                            | inl h33 =>
                              have geo := geo_c1_a3 p4 h03 h33
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h34 =>
                              have geo := geo_b_a3 p5 h14 h34
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t21 =>
                      cases t21 with
                      | inl h22 =>
                        cases hon4 with
                        | inl h30 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_a3_a4 p1 h30 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_e_a4 p3 h22 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_c1_a4 p4 h03 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_b_a4 p5 h14 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t30 =>
                          cases t30 with
                          | inl h31 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_c1_f p4 h03 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_b_f p5 h14 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_a3_a4 p2 h31 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_e_a4 p3 h22 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_c1_a4 p4 h03 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_b_a4 p5 h14 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t31 =>
                            cases t31 with
                            | inl h32 =>
                              have geo := geo_e_a3 p3 h22 h32
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t32 =>
                              cases t32 with
                              | inl h33 =>
                                have geo := geo_c1_a3 p4 h03 h33
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h34 =>
                                have geo := geo_b_a3 p5 h14 h34
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t22 =>
                        cases t22 with
                        | inl h23 =>
                          have geo := geo_c1_e p4 h03 h23
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h24 =>
                          have geo := geo_b_e p5 h14 h24
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr h04 =>
          cases hon2 with
          | inl h10 =>
            cases hon3 with
            | inl h20 =>
              have geo := geo_b_e p1 h10 h20
              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_b_a3 p1 h10 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_e_a3 p2 h21 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_c1_a4 p5 h04 h44
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_b_a4 p1 h10 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_e_a4 p2 h21 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_a3_a4 p4 h33 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_c1_a4 p5 h04 h44
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        have geo := geo_c1_a3 p5 h04 h34
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_b_a3 p1 h10 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_b_a4 p1 h10 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_c1_a4 p5 h04 h44
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_e_a3 p3 h22 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_b_a4 p1 h10 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_e_a4 p3 h22 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_a3_a4 p4 h33 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_c1_a4 p5 h04 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          have geo := geo_c1_a3 p5 h04 h34
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t22 =>
                  cases t22 with
                  | inl h23 =>
                    cases hon4 with
                    | inl h30 =>
                      have geo := geo_b_a3 p1 h10 h30
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_b_a4 p1 h10 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_a3_a4 p2 h31 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_e_a4 p4 h23 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_c1_a4 p5 h04 h44
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_b_a4 p1 h10 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_b_f p1 h10 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_a3_a4 p3 h32 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_e_a4 p4 h23 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_c1_a4 p5 h04 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_e_a3 p4 h23 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_c1_a3 p5 h04 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h24 =>
                    have geo := geo_c1_e p5 h04 h24
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t10 =>
            cases t10 with
            | inl h11 =>
              cases hon3 with
              | inl h20 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_e_a3 p1 h20 h30
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    have geo := geo_b_a3 p2 h11 h31
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_a3_a4 p3 h32 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_c1_a4 p5 h04 h44
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t32 =>
                      cases t32 with
                      | inl h33 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_e_a4 p1 h20 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_b_a4 p2 h11 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_a3_a4 p4 h33 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_c1_a4 p5 h04 h44
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h34 =>
                        have geo := geo_c1_a3 p5 h04 h34
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t20 =>
                cases t20 with
                | inl h21 =>
                  have geo := geo_b_e p2 h11 h21
                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t21 =>
                  cases t21 with
                  | inl h22 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_b_a4 p2 h11 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_e_a4 p3 h22 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_c1_a4 p5 h04 h44
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_b_a3 p2 h11 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_e_a3 p3 h22 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_b_a4 p2 h11 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_e_a4 p3 h22 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_a3_a4 p4 h33 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_c1_a4 p5 h04 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_c1_a3 p5 h04 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t22 =>
                    cases t22 with
                    | inl h23 =>
                      cases hon4 with
                      | inl h30 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_a3_a4 p1 h30 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_b_a4 p2 h11 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_e_a4 p4 h23 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_c1_a4 p5 h04 h44
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t30 =>
                        cases t30 with
                        | inl h31 =>
                          have geo := geo_b_a3 p2 h11 h31
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t31 =>
                          cases t31 with
                          | inl h32 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_b_f p2 h11 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_b_a4 p2 h11 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_a3_a4 p3 h32 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_e_a4 p4 h23 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_c1_a4 p5 h04 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t32 =>
                            cases t32 with
                            | inl h33 =>
                              have geo := geo_e_a3 p4 h23 h33
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h34 =>
                              have geo := geo_c1_a3 p5 h04 h34
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h24 =>
                      have geo := geo_c1_e p5 h04 h24
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t11 =>
              cases t11 with
              | inl h12 =>
                cases hon3 with
                | inl h20 =>
                  cases hon4 with
                  | inl h30 =>
                    have geo := geo_e_a3 p1 h20 h30
                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_e_a4 p1 h20 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_a3_a4 p2 h31 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_c1_a4 p5 h04 h44
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_b_a3 p3 h12 h32
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t32 =>
                        cases t32 with
                        | inl h33 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_e_a4 p1 h20 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_b_a4 p3 h12 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_a3_a4 p4 h33 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_c1_a4 p5 h04 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h34 =>
                          have geo := geo_c1_a3 p5 h04 h34
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t20 =>
                  cases t20 with
                  | inl h21 =>
                    cases hon4 with
                    | inl h30 =>
                      cases hon5 with
                      | inl h40 =>
                        have geo := geo_a3_a4 p1 h30 h40
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t40 =>
                        cases t40 with
                        | inl h41 =>
                          have geo := geo_e_a4 p2 h21 h41
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t41 =>
                          cases t41 with
                          | inl h42 =>
                            have geo := geo_b_a4 p3 h12 h42
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t42 =>
                            cases t42 with
                            | inl h43 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a4_f p4 h43 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h44 =>
                              have geo := geo_c1_a4 p5 h04 h44
                              exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        have geo := geo_e_a3 p2 h21 h31
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          have geo := geo_b_a3 p3 h12 h32
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_a3_f p4 h33 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_e_a4 p2 h21 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_b_a4 p3 h12 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_a3_a4 p4 h33 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_c1_a4 p5 h04 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_c1_a3 p5 h04 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t21 =>
                    cases t21 with
                    | inl h22 =>
                      have geo := geo_b_e p3 h12 h22
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t22 =>
                      cases t22 with
                      | inl h23 =>
                        cases hon4 with
                        | inl h30 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_a3_a4 p1 h30 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_b_a4 p3 h12 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_e_a4 p4 h23 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_c1_a4 p5 h04 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t30 =>
                          cases t30 with
                          | inl h31 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_b_f p3 h12 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_e_f p4 h23 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_a3_a4 p2 h31 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_b_a4 p3 h12 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_e_a4 p4 h23 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_c1_a4 p5 h04 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t31 =>
                            cases t31 with
                            | inl h32 =>
                              have geo := geo_b_a3 p3 h12 h32
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t32 =>
                              cases t32 with
                              | inl h33 =>
                                have geo := geo_e_a3 p4 h23 h33
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h34 =>
                                have geo := geo_c1_a3 p5 h04 h34
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h24 =>
                        have geo := geo_c1_e p5 h04 h24
                        exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t12 =>
                cases t12 with
                | inl h13 =>
                  cases hon3 with
                  | inl h20 =>
                    cases hon4 with
                    | inl h30 =>
                      have geo := geo_e_a3 p1 h20 h30
                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t30 =>
                      cases t30 with
                      | inl h31 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_e_a4 p1 h20 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_a3_a4 p2 h31 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_b_a4 p4 h13 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_c1_a4 p5 h04 h44
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t31 =>
                        cases t31 with
                        | inl h32 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_e_a4 p1 h20 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_e_f p1 h20 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_a3_a4 p3 h32 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_b_a4 p4 h13 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_c1_a4 p5 h04 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t32 =>
                          cases t32 with
                          | inl h33 =>
                            have geo := geo_b_a3 p4 h13 h33
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr h34 =>
                            have geo := geo_c1_a3 p5 h04 h34
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t20 =>
                    cases t20 with
                    | inl h21 =>
                      cases hon4 with
                      | inl h30 =>
                        cases hon5 with
                        | inl h40 =>
                          have geo := geo_a3_a4 p1 h30 h40
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t40 =>
                          cases t40 with
                          | inl h41 =>
                            have geo := geo_e_a4 p2 h21 h41
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t41 =>
                            cases t41 with
                            | inl h42 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a4_f p3 h42 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t42 =>
                              cases t42 with
                              | inl h43 =>
                                have geo := geo_b_a4 p4 h13 h43
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h44 =>
                                have geo := geo_c1_a4 p5 h04 h44
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t30 =>
                        cases t30 with
                        | inl h31 =>
                          have geo := geo_e_a3 p2 h21 h31
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t31 =>
                          cases t31 with
                          | inl h32 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_e_f p2 h21 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_a3_f p3 h32 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_e_a4 p2 h21 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_a3_a4 p3 h32 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_b_a4 p4 h13 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_c1_a4 p5 h04 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t32 =>
                            cases t32 with
                            | inl h33 =>
                              have geo := geo_b_a3 p4 h13 h33
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr h34 =>
                              have geo := geo_c1_a3 p5 h04 h34
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t21 =>
                      cases t21 with
                      | inl h22 =>
                        cases hon4 with
                        | inl h30 =>
                          cases hon5 with
                          | inl h40 =>
                            have geo := geo_a3_a4 p1 h30 h40
                            exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t40 =>
                            cases t40 with
                            | inl h41 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a3_f p1 h30 h50
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a4_f p2 h41 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t41 =>
                              cases t41 with
                              | inl h42 =>
                                have geo := geo_e_a4 p3 h22 h42
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t42 =>
                                cases t42 with
                                | inl h43 =>
                                  have geo := geo_b_a4 p4 h13 h43
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr h44 =>
                                  have geo := geo_c1_a4 p5 h04 h44
                                  exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr t30 =>
                          cases t30 with
                          | inl h31 =>
                            cases hon5 with
                            | inl h40 =>
                              cases hon6 with
                              | inl h50 =>
                                have geo := geo_a4_f p1 h40 h50
                                exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t50 =>
                                cases t50 with
                                | inl h51 =>
                                  have geo := geo_a3_f p2 h31 h51
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t51 =>
                                  cases t51 with
                                  | inl h52 =>
                                    have geo := geo_e_f p3 h22 h52
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, true, true, false, false] a8_o11_false a8_o11_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr t52 =>
                                    cases t52 with
                                    | inl h53 =>
                                      have geo := geo_b_f p4 h13 h53
                                      exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                    | inr h54 =>
                                      have geo := geo_c1_f p5 h04 h54
                                      exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t40 =>
                              cases t40 with
                              | inl h41 =>
                                have geo := geo_a3_a4 p2 h31 h41
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr t41 =>
                                cases t41 with
                                | inl h42 =>
                                  have geo := geo_e_a4 p3 h22 h42
                                  exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                | inr t42 =>
                                  cases t42 with
                                  | inl h43 =>
                                    have geo := geo_b_a4 p4 h13 h43
                                    exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                                  | inr h44 =>
                                    have geo := geo_c1_a4 p5 h04 h44
                                    exact err5 p1 p2 p3 p4 p5 [true, true, true, false, false, false, false, false] a8_o6_false a8_o6_mem
                                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                          | inr t31 =>
                            cases t31 with
                            | inl h32 =>
                              have geo := geo_e_a3 p3 h22 h32
                              exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                            | inr t32 =>
                              cases t32 with
                              | inl h33 =>
                                have geo := geo_b_a3 p4 h13 h33
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                              | inr h34 =>
                                have geo := geo_c1_a3 p5 h04 h34
                                exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t22 =>
                        cases t22 with
                        | inl h23 =>
                          have geo := geo_b_e p4 h13 h23
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h24 =>
                          have geo := geo_c1_e p5 h04 h24
                          exact err5 p1 p2 p3 p4 p5 [true, false, true, false, false, false, false, false] a8_o2_false a8_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h14 =>
                  have geo := geo_c1_b p5 h04 h14
                  exact err5 p1 p2 p3 p4 p5 [false, false, false, false, false, false, false, false] a8_fls_false a8_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr

/-- THE RUNG-FIVE RECEIPT: no 5-term DNF is correct on A8. -/
theorem receipt_rung5 : ReceiptRung5 :=
  fun p1 p2 p3 p4 p5 _ _ _ _ _ hc => rung5_false p1 p2 p3 p4 p5 hc
