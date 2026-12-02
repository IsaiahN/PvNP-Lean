import LeanReceipts.Rung12w

-- The s=12 WITNESS receipt's assembly (renamed from ScratchS.lean, run 235).

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

def loadSingle (t : List Lit) : Nat :=
  (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0

def coveredW12 (terms : List (List Lit)) : Nat :=
  (wpts12.zip wts12).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem load12_eq_loadSingle (t : List Lit) : load12 t = loadSingle t := rfl

/-! ### The foldl-arithmetic kit (the accumulator-shift, factored into three lemmas).

The single both-accumulator form was the wrong factorization: the omega's counterexamples
showed the induction's ih cannot carry the shifted accumulators directly. The chain:
  (1) foldl_add_acc          - the foldl is LINEAR in the accumulator;
  (2) foldl_acc_mono         - monotone in the accumulator (the same increment-function);
  (3) foldl_le_of_pointwise  - the pointwise domination at the same accumulator;
  (4) foldl_sum_add          - the 0-sum add-identity (for the OR-split's arithmetic). -/

/-- (1) The foldl with a +-increment is linear in the accumulator. -/
theorem foldl_add_acc (f : List Bool × Nat → Nat) :
    ∀ (l : List (List Bool × Nat)) (acc : Nat),
    (l.foldl (fun a pr => a + f pr) acc) = acc + (l.foldl (fun a pr => a + f pr) 0) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons pr rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have h1 := ih (acc + f pr)
    have h2 := ih (0 + f pr)
    omega

/-- (2) Monotone in the accumulator: non-negative increments, the same f. -/
theorem foldl_acc_mono (f : List Bool × Nat → Nat) :
    ∀ (l : List (List Bool × Nat)) (acc acc2 : Nat), acc ≤ acc2 →
    (l.foldl (fun a pr => a + f pr) acc) ≤ (l.foldl (fun a pr => a + f pr) acc2) := by
  intro l
  induction l with
  | nil => intro acc acc2 hle; exact hle
  | cons pr rest ih =>
    intro acc acc2 hle
    simp only [List.foldl_cons]
    exact ih (acc + f pr) (acc2 + f pr) (by omega)

/-- (3) The pointwise domination transfers to the foldl at the same accumulator. -/
theorem foldl_le_of_pointwise (f g : List Bool × Nat → Nat)
    (hpoint : ∀ pr, f pr ≤ g pr) :
    ∀ (l : List (List Bool × Nat)) (acc : Nat),
    (l.foldl (fun a pr => a + f pr) acc) ≤ (l.foldl (fun a pr => a + g pr) acc) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons pr rest ih =>
    intro acc
    simp only [List.foldl_cons]
    have hpr := hpoint pr
    have h1 := ih (acc + f pr)
    exact Nat.le_trans h1 (foldl_acc_mono g rest (acc + f pr) (acc + g pr) (by omega))

/-- (4) The 0-sum add-identity: the foldl of the pointwise sum is the sum of the foldls. -/
theorem foldl_sum_add (f g : List Bool × Nat → Nat) :
    ∀ (l : List (List Bool × Nat)),
    (l.foldl (fun a pr => a + (f pr + g pr)) 0)
      = (l.foldl (fun a pr => a + f pr) 0) + (l.foldl (fun a pr => a + g pr) 0) := by
  intro l
  induction l with
  | nil => simp
  | cons pr rest ih =>
    simp only [List.foldl_cons]
    have h1 := foldl_add_acc f rest (0 + f pr)
    have h2 := foldl_add_acc g rest (0 + g pr)
    have h3 := foldl_add_acc (fun pr => f pr + g pr) rest (0 + (f pr + g pr))
    omega

/-- The pointwise OR-split. -/
theorem or_split (t : List Lit) (rest : List (List Lit)) (pr : List Bool × Nat) :
    (if (termSat t pr.1 || rest.any (fun x => termSat x pr.1)) then pr.2 else 0)
      ≤ (if termSat t pr.1 then pr.2 else 0)
       + (if rest.any (fun x => termSat x pr.1) then pr.2 else 0) := by
  by_cases h1 : termSat t pr.1
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]
  · by_cases h2 : rest.any (fun x => termSat x pr.1)
    · simp [h1, h2]
    · simp [h1, h2]

/-- The covered weight of (t :: rest) is at most load12 t plus the covered weight of rest. -/
theorem covered_split (t : List Lit) (rest : List (List Lit)) :
    coveredW12 (t :: rest) ≤ load12 t + coveredW12 rest := by
  rw [load12_eq_loadSingle]
  unfold coveredW12 loadSingle
  show (wpts12.zip wts12).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (wpts12.zip wts12).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (wpts12.zip wts12).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
  have hpoint : ∀ pr : List Bool × Nat,
      (if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0)
        ≤ (if termSat t pr.1 then pr.2 else 0)
         + (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) := by
    intro pr
    by_cases h1 : termSat t pr.1 <;> by_cases h2 : rest.any (fun t' => termSat t' pr.1) <;> simp [h1, h2]
  have hfold := foldl_le_of_pointwise
    (fun pr => (if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0))
    (fun pr => ((if termSat t pr.1 then pr.2 else 0)
      + (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0)))
    hpoint (wpts12.zip wts12) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (wpts12.zip wts12)
  omega

/-- The foldl with a constantly-false condition adds nothing. -/
theorem foldl_add_if_false (q : List Bool × Nat → Bool)
    (l : List (List Bool × Nat)) (hq : ∀ pr, q pr = false) :
    l.foldl (fun acc pr => acc + if q pr then pr.2 else 0) 0 = 0 := by
  induction l with
  | nil => simp
  | cons pr rest ih =>
    have hz : (if q pr then pr.2 else 0) = 0 := by simp [hq pr]
    simp only [List.foldl_cons, hz, Nat.zero_add]
    exact ih

theorem coveredW12_nil : coveredW12 [] = 0 := by
  unfold coveredW12
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (wpts12.zip wts12)
  intro pr
  simp

/-- THE UNION-BOUND by the terms-induction. -/
theorem covered_le_sum (terms : List (List Lit)) :
    coveredW12 terms ≤ (terms.map load12).sum := by
  induction terms with
  | nil => rw [coveredW12_nil]; simp
  | cons t rest ih =>
    have hsplit := covered_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem termSat_len_ne (t : List Lit) (a : List Bool) (hne : t.length ≠ a.length) :
    termSat t a = false := by
  induction t generalizing a with
  | nil =>
    cases a with
    | nil => exact absurd rfl hne
    | cons b bs => simp [termSat]
  | cons l ls ih =>
    cases a with
    | nil => simp [termSat]
    | cons b bs =>
      have hne2 : ls.length ≠ bs.length := by
        simp only [List.length_cons] at hne
        omega
      simp [termSat, ih bs hne2]

/-! ### The scan-bridging (the load-bound's route, run 207): the corrected allW12 covers
[lo, lo + 2^fuel) contiguously; the 32 chunks cover [0, 65536) = 2^16 >= 3^10 = 59049. -/

theorem allW12_cover (fuel lo : Nat) (h : allW12 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2^fuel → wCheck12 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW12] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2^f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2^f) hb j (by omega) (by omega)

theorem wchunk12_key (k : Nat) (hk : k < 32) : allW12 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk12_0
  | 1 => exact wchunk12_1
  | 2 => exact wchunk12_2
  | 3 => exact wchunk12_3
  | 4 => exact wchunk12_4
  | 5 => exact wchunk12_5
  | 6 => exact wchunk12_6
  | 7 => exact wchunk12_7
  | 8 => exact wchunk12_8
  | 9 => exact wchunk12_9
  | 10 => exact wchunk12_10
  | 11 => exact wchunk12_11
  | 12 => exact wchunk12_12
  | 13 => exact wchunk12_13
  | 14 => exact wchunk12_14
  | 15 => exact wchunk12_15
  | 16 => exact wchunk12_16
  | 17 => exact wchunk12_17
  | 18 => exact wchunk12_18
  | 19 => exact wchunk12_19
  | 20 => exact wchunk12_20
  | 21 => exact wchunk12_21
  | 22 => exact wchunk12_22
  | 23 => exact wchunk12_23
  | 24 => exact wchunk12_24
  | 25 => exact wchunk12_25
  | 26 => exact wchunk12_26
  | 27 => exact wchunk12_27
  | 28 => exact wchunk12_28
  | 29 => exact wchunk12_29
  | 30 => exact wchunk12_30
  | 31 => exact wchunk12_31
  | (k' + 32) => omega

theorem wcheck12_of_lt (j : Nat) (hj : j < 65536) : wCheck12 j = true := by
  have hk : j / 2048 < 32 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW12_cover 11 (2048 * (j / 2048)) (wchunk12_key (j / 2048) hk) j (by omega) (by omega)

theorem digit_mod (m2 d : Nat) (hd : d < 3) : (3 * m2 + d) % 3 = d := by omega
theorem digit_div (m2 d : Nat) (hd : d < 3) : (3 * m2 + d) / 3 = m2 := by omega

theorem patOf_10_bounded (t : List Lit) (hlen : t.length = 10) :
    ∃ j, j < 3^10 ∧ patOf 10 j = t := by
  have gen : ∀ (w : Nat) (t : List Lit), t.length = w → ∃ m, m < 3^w ∧ patOf w m = t := by
    intro w
    induction w with
    | zero =>
      intro t hlen
      cases t with
      | nil => exact ⟨0, by omega, rfl⟩
      | cons a as => simp only [List.length_cons] at hlen; omega
    | succ w ih =>
      intro t hlen
      cases t with
      | nil => rw [List.length_nil] at hlen; omega
      | cons lit rest =>
        have hlen2 : rest.length = w := by
          simp only [List.length_cons] at hlen
          omega
        obtain ⟨m2, hm2b, hm2⟩ := ih rest hlen2
        have hp : 3^(w+1) = 3^w * 3 := by rw [Nat.pow_succ]
        cases lit with
        | zero =>
          refine ⟨3 * m2, by omega, ?_⟩
          have hdm : (3 * m2) % 3 = 0 := digit_mod m2 0 (by omega)
          have hdv : (3 * m2) / 3 = m2 := digit_div m2 0 (by omega)
          have hdm : (3 * m2) % 3 = 0 := digit_mod m2 0 (by omega)
          have hdv : (3 * m2) / 3 = m2 := digit_div m2 0 (by omega)
          rw [patOf, hdm, hdv, hm2]
          rfl
        | one =>
          refine ⟨3 * m2 + 1, by omega, ?_⟩
          simp only [patOf, hm2, digit_mod m2 1 (by omega), digit_div m2 1 (by omega), litOf]
        | any =>
          refine ⟨3 * m2 + 2, by omega, ?_⟩
          simp only [patOf, hm2, digit_mod m2 2 (by omega), digit_div m2 2 (by omega), litOf]
  obtain ⟨j, hjb, hj⟩ := gen 10 t hlen
  exact ⟨j, by omega, hj⟩

/-- THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at most 2. -/
theorem load12_le_2 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ off12, termSat t o = false) : load12 t ≤ 2 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck12_of_lt j (by omega)
  simp only [wCheck12, hj] at hwt
  have hany : off12.any (fun o => termSat t o) = false := by
    cases h : off12.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### THE S=12 ASSEMBLY (run 208): covered = 25, the loads <= 24, the contradiction. -/

/-- The general all-covered fold: if g pr = pr.2 on every pair, the fold is the snd-sum. -/
theorem foldl_eq_map_sum (l : List (List Bool × Nat)) (g : List Bool × Nat → Nat)
    (hg : ∀ pr ∈ l, g pr = pr.2) :
    l.foldl (fun a pr => a + g pr) 0 = (l.map Prod.snd).sum := by
  induction l with
  | nil => simp
  | cons pr rest ih =>
    have h2 : ∀ x ∈ rest, g x = x.2 := by intro x hx; exact hg x (by simp [hx])
    simp only [List.foldl_cons, Nat.zero_add, List.map_cons, List.sum_cons]
    have h1 := hg pr (by simp)
    have hacc := foldl_add_acc g rest (g pr)
    have hrest := ih h2
    omega

theorem zip_mem_fst : ∀ (l : List (List Bool)) (m : List Nat) (pr : List Bool × Nat),
    pr ∈ l.zip m → pr.1 ∈ l := by
  intro l
  induction l with
  | nil => intro m pr h; cases h
  | cons a rest ih =>
    intro m pr h
    cases m with
    | nil => cases h
    | cons b mrest =>
      simp only [List.zip] at h
      rcases List.mem_cons.mp h with heq | htail
      · cases heq; simp
      · exact List.mem_cons_of_mem _ (ih mrest pr htail)

theorem coveredW12_eq_25 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ wpts12.zip wts12, dnfVal terms pr.1 = true) :
    coveredW12 terms = 25 := by
  show (wpts12.zip wts12).foldl
      (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 25
  have hfold := foldl_eq_map_sum (wpts12.zip wts12)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (wpts12.zip wts12).map Prod.snd = wts12 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load12_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load12 t ≤ 2) :
    (terms.map load12).sum ≤ 2 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load12 x ≤ 2 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on12_sat : ∀ wp ∈ wpts12, satOfBits wp = true := by
  have hall : wpts12.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off12_unsat : ∀ o ∈ off12, satOfBits o = false := by
  have hall : off12.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-- THE S=12 CONTRADICTION: no 12-term DNF of length-10 terms is correct on A12w. -/
theorem no_correct_12_dnf (terms : List (List Lit))
    (hcount : terms.length = 12) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ A12w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ off12, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : off12 ⊆ A12w := by decide
      have hmem : o ∈ A12w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off12_unsat o ho] at hbit
      simp at hbit
  have hsum := covered_le_sum terms
  have hle2 : ∀ t ∈ terms, load12 t ≤ 2 := fun t ht =>
    load12_le_2 t (hlen t ht) (hoff t ht)
  have hmap := map_load12_le terms hle2
  have h24 : (terms.map load12).sum ≤ 24 := by omega
  have hon : ∀ wp ∈ wpts12, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : wpts12 ⊆ A12w := by decide
    have hmem : wp ∈ A12w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on12_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have h25 : coveredW12 terms = 25 := coveredW12_eq_25 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst wpts12 wts12 pr hpr))
  omega
