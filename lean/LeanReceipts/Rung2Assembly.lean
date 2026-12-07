import LeanReceipts.Rung2wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung2Assembly — the s=2 receipt: no 2-term DNF is correct on A5w

THE FIRST PER-S SCAN RECEIPT (`no_correct_2_dnf`, the landed `no_correct_12_dnf`'s
s=2 mirror): the scan (Rung2wScan) supplies the load bound; the foldl kit
(Rung12Assembly, landed) supplies the union-bound; the mass contradiction
3 > 2 * 1 closes. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The scan-bridging (the landed allW12_cover route, at w=8) -/

theorem allW2_cover (fuel lo : Nat) (h : allW2 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck2 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW2] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk2_key (k : Nat) (hk : k < 4) : allW2 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk2_0
  | 1 => exact wchunk2_1
  | 2 => exact wchunk2_2
  | 3 => exact wchunk2_3
  | (k' + 4) => omega

theorem wcheck2_of_lt (j : Nat) (hj : j < 8192) : wCheck2 j = true := by
  have hk : j / 2048 < 4 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW2_cover 11 (2048 * (j / 2048)) (wchunk2_key (j / 2048) hk) j (by omega) (by omega)

/-- Every length-8 pattern is enumerated: patOf 8 hits j < 3^8. -/
theorem patOf_8_bounded (t : List Lit) (hlen : t.length = 8) :
    ∃ j, j < 3 ^ 8 ∧ patOf 8 j = t := by
  have gen : ∀ (w : Nat) (t : List Lit), t.length = w → ∃ m, m < 3 ^ w ∧ patOf w m = t := by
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
        have hp : 3 ^ (w + 1) = 3 ^ w * 3 := by rw [Nat.pow_succ]
        cases lit with
        | zero =>
          refine ⟨3 * m2, by omega, ?_⟩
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
  obtain ⟨j, hjb, hj⟩ := gen 8 t hlen
  exact ⟨j, by omega, hj⟩

/-! ### THE LOAD-BOUND (the landed load12_le_2's s=2 mirror): a length-8 term that
errs on no OFF point carries load at most 1. -/

theorem load2_le_1 (t : List Lit) (hlen : t.length = 8)
    (hoff : ∀ o ∈ offPts2, termSat t o = false) : load2 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_8_bounded t hlen
  have hwt := wcheck2_of_lt j (by omega)
  simp only [wCheck2, hj] at hwt
  have hany : offPts2.any (fun o => termSat t o) = false := by
    cases h : offPts2.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=2 mass chain (the landed coveredW12 route, at total 3) -/

/-- The covered weight of a term-list over the weighted ON points (the landed
coveredW12 at s=2). -/
def covered2 (terms : List (List Lit)) : Nat :=
  (onPts2.zip onWts2).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered2_split (t : List Lit) (rest : List (List Lit)) :
    covered2 (t :: rest) ≤ load2 t + covered2 rest := by
  unfold covered2
  show (onPts2.zip onWts2).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts2.zip onWts2).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts2.zip onWts2).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts2.zip onWts2) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts2.zip onWts2)
  omega

theorem covered2_nil : covered2 [] = 0 := by
  unfold covered2
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts2.zip onWts2)
  intro pr
  simp

/-- THE UNION-BOUND at s=2 (the landed covered_le_sum's mirror). -/
theorem covered2_le_sum (terms : List (List Lit)) :
    covered2 terms ≤ (terms.map load2).sum := by
  induction terms with
  | nil => rw [covered2_nil]; simp
  | cons t rest ih =>
    have hsplit := covered2_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered2_eq_3 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts2.zip onWts2, dnfVal terms pr.1 = true) :
    covered2 terms = 3 := by
  show (onPts2.zip onWts2).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 3
  have hfold := foldl_eq_map_sum (onPts2.zip onWts2)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts2.zip onWts2).map Prod.snd = onWts2 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load2_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load2 t ≤ 1) :
    (terms.map load2).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load2 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on2_sat : ∀ wp ∈ onPts2, satOfBits wp = true := by
  have hall : onPts2.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off2_unsat : ∀ o ∈ offPts2, satOfBits o = false := by
  have hall : offPts2.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=2 CONTRADICTION (the landed no_correct_12_dnf's s=2 mirror):
no 2-term DNF of length-8 terms is correct on A5w. -/

theorem no_correct_2_dnf (terms : List (List Lit))
    (hcount : terms.length = 2) (hlen : ∀ t ∈ terms, t.length = 8)
    (hcorr : ∀ a ∈ A5w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts2, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts2 ⊆ A5w := by decide
      have hmem : o ∈ A5w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off2_unsat o ho] at hbit
      simp at hbit
  have hsum := covered2_le_sum terms
  have hle1 : ∀ t ∈ terms, load2 t ≤ 1 := fun t ht =>
    load2_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load2_le terms hle1
  have h2 : (terms.map load2).sum ≤ 2 := by omega
  have hon : ∀ wp ∈ onPts2, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts2 ⊆ A5w := by decide
    have hmem : wp ∈ A5w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on2_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have h3 : covered2 terms = 3 := covered2_eq_3 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts2 onWts2 pr hpr))
  omega
