import LeanReceipts.Rung3

/-!
# RUNG FOUR: the 10-point antichecker A7 vs 4-term DNFs - the dual certificate, proven

From run 190's LP certificate: nu* = 5 > 4 - five ON points (a, b='10000001', a2, a3,
a4='11100010') that are PAIRWISE non-co-coverable: every subcube covering two of them
contains one of the five OFF points (FALSE, OFF2='10100000', OFF3='00000100',
OFF4='00001000', OFF5='11000000'). The pigeonhole: 5 points in 4 cubes forces a shared
cube; the geometry puts an OFF point inside it; the DNF errs. The dual weights are
integral (each 1), so the mass argument is exact: 5 > 4.

The machinery: geo_gen (Rung2.lean) for the ten pairwise geometry lemmas; dnf_split4 for
the four-cube cover disjunction; one parameterized err lemma; the generated pigeonhole
tree (5 points, 4 cubes - every assignment hits a shared cube).
-/

/-- GEOMETRY (pair a / b): a cube covering both contains fls. -/
theorem geo_a_b (c : List Lit)
    (h1 : termSat c [false, true, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, false, false, false, false, false, false, true] = true) :
    termSat c [false, false, false, false, false, false, false, false] = true :=
  geo_gen c [false, true, false, false, false, false, false, false] [true, false, false, false, false, false, false, true] [false, false, false, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a / a4): a cube covering both contains o5. -/
theorem geo_a_a4 (c : List Lit)
    (h1 : termSat c [false, true, false, false, false, false, false, false] = true)
    (h2 : termSat c [true, true, true, false, false, false, true, false] = true) :
    termSat c [true, true, false, false, false, false, false, false] = true :=
  geo_gen c [false, true, false, false, false, false, false, false] [true, true, true, false, false, false, true, false] [true, true, false, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair b / a2): a cube covering both contains o2. -/
theorem geo_b_a2 (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, true] = true)
    (h2 : termSat c [true, false, true, false, false, true, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, true] [true, false, true, false, false, true, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair b / a3): a cube covering both contains o2. -/
theorem geo_b_a3 (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, true] = true)
    (h2 : termSat c [true, false, true, false, true, false, false, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, true] [true, false, true, false, true, false, false, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair b / a4): a cube covering both contains o2. -/
theorem geo_b_a4 (c : List Lit)
    (h1 : termSat c [true, false, false, false, false, false, false, true] = true)
    (h2 : termSat c [true, true, true, false, false, false, true, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, false, false, false, false, false, true] [true, true, true, false, false, false, true, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a2 / a4): a cube covering both contains o2. -/
theorem geo_a2_a4 (c : List Lit)
    (h1 : termSat c [true, false, true, false, false, true, false, false] = true)
    (h2 : termSat c [true, true, true, false, false, false, true, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, true, false, false, true, false, false] [true, true, true, false, false, false, true, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- GEOMETRY (pair a3 / a4): a cube covering both contains o2. -/
theorem geo_a3_a4 (c : List Lit)
    (h1 : termSat c [true, false, true, false, true, false, false, false] = true)
    (h2 : termSat c [true, true, true, false, false, false, true, false] = true) :
    termSat c [true, false, true, false, false, false, false, false] = true :=
  geo_gen c [true, false, true, false, true, false, false, false] [true, true, true, false, false, false, true, false] [true, false, true, false, false, false, false, false] h1 h2 (by rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne (fun h => Bool.false_ne_true h.symm)) (Pointwise3.cons (p3_eq rfl) (Pointwise3.cons (p3_ne Bool.false_ne_true) (Pointwise3.cons (p3_eq rfl) (Pointwise3.nil)))))))))

/-- The ten A7 membership facts (the points written as in A7's definition). -/
theorem a7_a_mem : false :: true :: List.replicate 6 false ∈ A7 := by simp [A7]
theorem a7_b_mem : true :: false :: false :: false :: false :: false :: false :: true :: [] ∈ A7 := by simp [A7]
theorem a7_a2_mem : true :: false :: true :: false :: false :: true :: List.replicate 2 false ∈ A7 := by simp [A7]
theorem a7_a3_mem : true :: false :: true :: false :: true :: List.replicate 3 false ∈ A7 := by simp [A7]
theorem a7_a4_mem : true :: true :: true :: false :: false :: false :: true :: false :: [] ∈ A7 := by simp [A7]
theorem a7_fls_mem : List.replicate 8 false ∈ A7 := by simp [A7]
theorem a7_o2_mem : true :: false :: true :: List.replicate 5 false ∈ A7 := by simp [A7]
theorem a7_o3_mem : false :: false :: false :: true :: List.replicate 4 false ∈ A7 := by simp [A7]
theorem a7_o4_mem : false :: false :: false :: false :: true :: List.replicate 3 false ∈ A7 := by simp [A7]
theorem a7_o5_mem : true :: true :: List.replicate 6 false ∈ A7 := by simp [A7]

/-- dnf_split4: a DNF correct on an ON point covers it from one of its four cubes. -/
theorem dnf_split4 (p1 p2 p3 p4 : List Lit) (s : List Bool)
    (hcorr : Correct4 p1 p2 p3 p4) (hmem : s ∈ A7) (hs : satOfBits s = true) :
    termSat p1 s = true ∨ termSat p2 s = true ∨ termSat p3 s = true ∨ termSat p4 s = true := by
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
      | true => exact Or.inr (Or.inr (Or.inl rfl))
      | false =>
        simp only [hb3, Bool.false_or] at hx
        cases hb4 : termSat p4 s with
        | true => exact Or.inr (Or.inr (Or.inr rfl))
        | false => simp [hb4] at hx

/-- The err on any OFF point of A7 (the 4-term DNF says true where the label is false). -/
theorem err4 (p1 p2 p3 p4 : List Lit) (s : List Bool)
    (hs : satOfBits s = false) (hmem : s ∈ A7)
    (hcov : dnfVal [p1, p2, p3, p4] s = true)
    (hcorr : Correct4 p1 p2 p3 p4) : False := by
  have h := hcorr s hmem
  rw [hs] at h
  simp [hcov] at h

/-- The err helper hypotheses: the five OFF labels. -/
theorem a7_fls_false : satOfBits [false, false, false, false, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a7_o2_false : satOfBits [true, false, true, false, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a7_o3_false : satOfBits [false, false, false, true, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a7_o4_false : satOfBits [false, false, false, false, true, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]
theorem a7_o5_false : satOfBits [true, true, false, false, false, false, false, false] = false :=
  by simp [satOfBits, parseLen, parseLenF, satF, evalF]

/-- The pigeonhole: 5 certified ON points in 4 cubes - some cube covers two of them,
the geometry puts an OFF point inside that cube, the DNF errs on it. The case tree is
generated (every assignment of the five points to the four cubes hits a shared cube). -/
theorem rung4_false (p1 p2 p3 p4 : List Lit) (hcorr : Correct4 p1 p2 p3 p4) : False := by
  have hon1 := dnf_split4 p1 p2 p3 p4 [false, true, false, false, false, false, false, false] hcorr a7_a_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon2 := dnf_split4 p1 p2 p3 p4 [true, false, false, false, false, false, false, true] hcorr a7_b_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon3 := dnf_split4 p1 p2 p3 p4 [true, false, true, false, false, true, false, false] hcorr a7_a2_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon4 := dnf_split4 p1 p2 p3 p4 [true, false, true, false, true, false, false, false] hcorr a7_a3_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  have hon5 := dnf_split4 p1 p2 p3 p4 [true, true, true, false, false, false, true, false] hcorr a7_a4_mem
      (by simp [satOfBits, parseLen, parseLenF, satF, evalF])
  cases hon1 with
  | inl h00 =>
    cases hon2 with
    | inl h10 =>
      have geo := geo_a_b p1 h00 h10
      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr t10 =>
      cases t10 with
      | inl h11 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_a_a2 p1 h00 h20
          exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t20 =>
          cases t20 with
          | inl h21 =>
            have geo := geo_b_a2 p2 h11 h21
            exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t21 =>
            cases t21 with
            | inl h22 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a_a3 p1 h00 h30
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_b_a3 p2 h11 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_a2_a3 p3 h22 h32
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a_a4 p1 h00 h40
                      exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_b_a4 p2 h11 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a2_a4 p3 h22 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a3_a4 p4 h33 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h23 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a_a3 p1 h00 h30
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_b_a3 p2 h11 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a_a4 p1 h00 h40
                      exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_b_a4 p2 h11 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a3_a4 p3 h32 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a2_a4 p4 h23 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    have geo := geo_a2_a3 p4 h23 h33
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr t11 =>
        cases t11 with
        | inl h12 =>
          cases hon3 with
          | inl h20 =>
            have geo := geo_a_a2 p1 h00 h20
            exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t20 =>
            cases t20 with
            | inl h21 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a_a3 p1 h00 h30
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a2_a3 p2 h21 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_b_a3 p3 h12 h32
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a_a4 p1 h00 h40
                      exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a2_a4 p2 h21 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_b_a4 p3 h12 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a3_a4 p4 h33 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t21 =>
              cases t21 with
              | inl h22 =>
                have geo := geo_b_a2 p3 h12 h22
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h23 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_a_a3 p1 h00 h30
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a_a4 p1 h00 h40
                      exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a3_a4 p2 h31 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_b_a4 p3 h12 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a2_a4 p4 h23 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      have geo := geo_b_a3 p3 h12 h32
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h33 =>
                      have geo := geo_a2_a3 p4 h23 h33
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr h13 =>
          cases hon3 with
          | inl h20 =>
            have geo := geo_a_a2 p1 h00 h20
            exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t20 =>
            cases t20 with
            | inl h21 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a_a3 p1 h00 h30
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a2_a3 p2 h21 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a_a4 p1 h00 h40
                      exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a2_a4 p2 h21 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a3_a4 p3 h32 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_b_a4 p4 h13 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    have geo := geo_b_a3 p4 h13 h33
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t21 =>
              cases t21 with
              | inl h22 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_a_a3 p1 h00 h30
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a_a4 p1 h00 h40
                      exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a3_a4 p2 h31 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a2_a4 p3 h22 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_b_a4 p4 h13 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      have geo := geo_a2_a3 p3 h22 h32
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h33 =>
                      have geo := geo_b_a3 p4 h13 h33
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h23 =>
                have geo := geo_b_a2 p4 h13 h23
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
  | inr t00 =>
    cases t00 with
    | inl h01 =>
      cases hon2 with
      | inl h10 =>
        cases hon3 with
        | inl h20 =>
          have geo := geo_b_a2 p1 h10 h20
          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t20 =>
          cases t20 with
          | inl h21 =>
            have geo := geo_a_a2 p2 h01 h21
            exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t21 =>
            cases t21 with
            | inl h22 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_b_a3 p1 h10 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a_a3 p2 h01 h31
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_a2_a3 p3 h22 h32
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_b_a4 p1 h10 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a_a4 p2 h01 h41
                        exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a2_a4 p3 h22 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a3_a4 p4 h33 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h23 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_b_a3 p1 h10 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a_a3 p2 h01 h31
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_b_a4 p1 h10 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a_a4 p2 h01 h41
                        exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a3_a4 p3 h32 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a2_a4 p4 h23 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    have geo := geo_a2_a3 p4 h23 h33
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr t10 =>
        cases t10 with
        | inl h11 =>
          have geo := geo_a_b p2 h01 h11
          exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t11 =>
          cases t11 with
          | inl h12 =>
            cases hon3 with
            | inl h20 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a2_a3 p1 h20 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a_a3 p2 h01 h31
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_b_a3 p3 h12 h32
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a2_a4 p1 h20 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a_a4 p2 h01 h41
                        exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_b_a4 p3 h12 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a3_a4 p4 h33 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                have geo := geo_a_a2 p2 h01 h21
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  have geo := geo_b_a2 p3 h12 h22
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h23 =>
                  cases hon4 with
                  | inl h30 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a3_a4 p1 h30 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a_a4 p2 h01 h41
                        exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_b_a4 p3 h12 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a2_a4 p4 h23 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      have geo := geo_a_a3 p2 h01 h31
                      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_b_a3 p3 h12 h32
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h33 =>
                        have geo := geo_a2_a3 p4 h23 h33
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr h13 =>
            cases hon3 with
            | inl h20 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a2_a3 p1 h20 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a_a3 p2 h01 h31
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a2_a4 p1 h20 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a_a4 p2 h01 h41
                        exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a3_a4 p3 h32 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_b_a4 p4 h13 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    have geo := geo_b_a3 p4 h13 h33
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                have geo := geo_a_a2 p2 h01 h21
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  cases hon4 with
                  | inl h30 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a3_a4 p1 h30 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a_a4 p2 h01 h41
                        exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a2_a4 p3 h22 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_b_a4 p4 h13 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      have geo := geo_a_a3 p2 h01 h31
                      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_a2_a3 p3 h22 h32
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h33 =>
                        have geo := geo_b_a3 p4 h13 h33
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h23 =>
                  have geo := geo_b_a2 p4 h13 h23
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
    | inr t01 =>
      cases t01 with
      | inl h02 =>
        cases hon2 with
        | inl h10 =>
          cases hon3 with
          | inl h20 =>
            have geo := geo_b_a2 p1 h10 h20
            exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t20 =>
            cases t20 with
            | inl h21 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_b_a3 p1 h10 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a2_a3 p2 h21 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_a_a3 p3 h02 h32
                    exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_b_a4 p1 h10 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a2_a4 p2 h21 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a_a4 p3 h02 h42
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a3_a4 p4 h33 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t21 =>
              cases t21 with
              | inl h22 =>
                have geo := geo_a_a2 p3 h02 h22
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h23 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_b_a3 p1 h10 h30
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_b_a4 p1 h10 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a3_a4 p2 h31 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a_a4 p3 h02 h42
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a2_a4 p4 h23 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      have geo := geo_a_a3 p3 h02 h32
                      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h33 =>
                      have geo := geo_a2_a3 p4 h23 h33
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t10 =>
          cases t10 with
          | inl h11 =>
            cases hon3 with
            | inl h20 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a2_a3 p1 h20 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_b_a3 p2 h11 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    have geo := geo_a_a3 p3 h02 h32
                    exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a2_a4 p1 h20 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_b_a4 p2 h11 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a_a4 p3 h02 h42
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a3_a4 p4 h33 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                have geo := geo_b_a2 p2 h11 h21
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  have geo := geo_a_a2 p3 h02 h22
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h23 =>
                  cases hon4 with
                  | inl h30 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a3_a4 p1 h30 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_b_a4 p2 h11 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a_a4 p3 h02 h42
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a2_a4 p4 h23 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      have geo := geo_b_a3 p2 h11 h31
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_a_a3 p3 h02 h32
                        exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h33 =>
                        have geo := geo_a2_a3 p4 h23 h33
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t11 =>
            cases t11 with
            | inl h12 =>
              have geo := geo_a_b p3 h02 h12
              exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h13 =>
              cases hon3 with
              | inl h20 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_a2_a3 p1 h20 h30
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a2_a4 p1 h20 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a3_a4 p2 h31 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a_a4 p3 h02 h42
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_b_a4 p4 h13 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      have geo := geo_a_a3 p3 h02 h32
                      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h33 =>
                      have geo := geo_b_a3 p4 h13 h33
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t20 =>
                cases t20 with
                | inl h21 =>
                  cases hon4 with
                  | inl h30 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a3_a4 p1 h30 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a2_a4 p2 h21 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a_a4 p3 h02 h42
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_b_a4 p4 h13 h43
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      have geo := geo_a2_a3 p2 h21 h31
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_a_a3 p3 h02 h32
                        exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h33 =>
                        have geo := geo_b_a3 p4 h13 h33
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t21 =>
                  cases t21 with
                  | inl h22 =>
                    have geo := geo_a_a2 p3 h02 h22
                    exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h23 =>
                    have geo := geo_b_a2 p4 h13 h23
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
      | inr h03 =>
        cases hon2 with
        | inl h10 =>
          cases hon3 with
          | inl h20 =>
            have geo := geo_b_a2 p1 h10 h20
            exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t20 =>
            cases t20 with
            | inl h21 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_b_a3 p1 h10 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_a2_a3 p2 h21 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_b_a4 p1 h10 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a2_a4 p2 h21 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a3_a4 p3 h32 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a_a4 p4 h03 h43
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    have geo := geo_a_a3 p4 h03 h33
                    exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t21 =>
              cases t21 with
              | inl h22 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_b_a3 p1 h10 h30
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_b_a4 p1 h10 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a3_a4 p2 h31 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a2_a4 p3 h22 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a_a4 p4 h03 h43
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      have geo := geo_a2_a3 p3 h22 h32
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h33 =>
                      have geo := geo_a_a3 p4 h03 h33
                      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr h23 =>
                have geo := geo_a_a2 p4 h03 h23
                exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
        | inr t10 =>
          cases t10 with
          | inl h11 =>
            cases hon3 with
            | inl h20 =>
              cases hon4 with
              | inl h30 =>
                have geo := geo_a2_a3 p1 h20 h30
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t30 =>
                cases t30 with
                | inl h31 =>
                  have geo := geo_b_a3 p2 h11 h31
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t31 =>
                  cases t31 with
                  | inl h32 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a2_a4 p1 h20 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_b_a4 p2 h11 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a3_a4 p3 h32 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a_a4 p4 h03 h43
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h33 =>
                    have geo := geo_a_a3 p4 h03 h33
                    exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr t20 =>
              cases t20 with
              | inl h21 =>
                have geo := geo_b_a2 p2 h11 h21
                exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                    (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t21 =>
                cases t21 with
                | inl h22 =>
                  cases hon4 with
                  | inl h30 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a3_a4 p1 h30 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_b_a4 p2 h11 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_a2_a4 p3 h22 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a_a4 p4 h03 h43
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      have geo := geo_b_a3 p2 h11 h31
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_a2_a3 p3 h22 h32
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h33 =>
                        have geo := geo_a_a3 p4 h03 h33
                        exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr h23 =>
                  have geo := geo_a_a2 p4 h03 h23
                  exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
          | inr t11 =>
            cases t11 with
            | inl h12 =>
              cases hon3 with
              | inl h20 =>
                cases hon4 with
                | inl h30 =>
                  have geo := geo_a2_a3 p1 h20 h30
                  exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                      (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t30 =>
                  cases t30 with
                  | inl h31 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a2_a4 p1 h20 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a3_a4 p2 h31 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_b_a4 p3 h12 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a_a4 p4 h03 h43
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t31 =>
                    cases t31 with
                    | inl h32 =>
                      have geo := geo_b_a3 p3 h12 h32
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr h33 =>
                      have geo := geo_a_a3 p4 h03 h33
                      exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
              | inr t20 =>
                cases t20 with
                | inl h21 =>
                  cases hon4 with
                  | inl h30 =>
                    cases hon5 with
                    | inl h40 =>
                      have geo := geo_a3_a4 p1 h30 h40
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t40 =>
                      cases t40 with
                      | inl h41 =>
                        have geo := geo_a2_a4 p2 h21 h41
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr t41 =>
                        cases t41 with
                        | inl h42 =>
                          have geo := geo_b_a4 p3 h12 h42
                          exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                        | inr h43 =>
                          have geo := geo_a_a4 p4 h03 h43
                          exact err4 p1 p2 p3 p4 [true, true, false, false, false, false, false, false] a7_o5_false a7_o5_mem
                              (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr t30 =>
                    cases t30 with
                    | inl h31 =>
                      have geo := geo_a2_a3 p2 h21 h31
                      exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                          (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                    | inr t31 =>
                      cases t31 with
                      | inl h32 =>
                        have geo := geo_b_a3 p3 h12 h32
                        exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                      | inr h33 =>
                        have geo := geo_a_a3 p4 h03 h33
                        exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                            (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                | inr t21 =>
                  cases t21 with
                  | inl h22 =>
                    have geo := geo_b_a2 p3 h12 h22
                    exact err4 p1 p2 p3 p4 [true, false, true, false, false, false, false, false] a7_o2_false a7_o2_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
                  | inr h23 =>
                    have geo := geo_a_a2 p4 h03 h23
                    exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                        (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr
            | inr h13 =>
              have geo := geo_a_b p4 h03 h13
              exact err4 p1 p2 p3 p4 [false, false, false, false, false, false, false, false] a7_fls_false a7_fls_mem
                  (by simp [dnfVal, List.any_cons, List.any_nil, geo]) hcorr

/-- THE RUNG-FOUR RECEIPT: no 4-term DNF is correct on A7. -/
theorem receipt_rung4 : ReceiptRung4 :=
  fun p1 p2 p3 p4 _ _ _ _ hc => rung4_false p1 p2 p3 p4 hc
