import LeanReceipts.Rung3wScan
import LeanReceipts.Rung2Assembly

/-!
# Rung3Assembly — the s=3 receipt: no 3-term DNF is correct on A6w

THE PER-S SCAN RECEIPT #3 (`no_correct_3_dnf`, the landed `no_correct_2_dnf`'s
mechanical clone): the scan (Rung3wScan) supplies the load bound; the shared kit
(Rung2Assembly — patOf_8_bounded, digit_mod/div, the foldl lemmas — landed)
supplies the union-bound and the pattern enumeration; the mass contradiction
4 > 3 * 1 closes. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The scan-bridging (the landed allW2_cover route, at s=3) -/

theorem allW3_cover (fuel lo : Nat) (h : allW3 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck3 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW3] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk3_key (k : Nat) (hk : k < 4) : allW3 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk3_0
  | 1 => exact wchunk3_1
  | 2 => exact wchunk3_2
  | 3 => exact wchunk3_3
  | (k' + 4) => omega

theorem wcheck3_of_lt (j : Nat) (hj : j < 8192) : wCheck3 j = true := by
  have hk : j / 2048 < 4 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW3_cover 11 (2048 * (j / 2048)) (wchunk3_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND (the landed load2_le_1's s=3 mirror): a length-8 term that
errs on no OFF point carries load at most 1. -/

theorem load3_le_1 (t : List Lit) (hlen : t.length = 8)
    (hoff : ∀ o ∈ offPts3, termSat t o = false) : load3 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_8_bounded t hlen
  have hwt := wcheck3_of_lt j (by omega)
  simp only [wCheck3, hj] at hwt
  have hany : offPts3.any (fun o => termSat t o) = false := by
    cases h : offPts3.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=3 mass chain (the landed covered2 route, at total 4) -/

/-- The covered weight of a term-list over the weighted ON points (the landed
covered2 at s=3). -/
def covered3 (terms : List (List Lit)) : Nat :=
  (onPts3.zip onWts3).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered3_split (t : List Lit) (rest : List (List Lit)) :
    covered3 (t :: rest) ≤ load3 t + covered3 rest := by
  unfold covered3
  show (onPts3.zip onWts3).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts3.zip onWts3).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts3.zip onWts3).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts3.zip onWts3) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts3.zip onWts3)
  omega

theorem covered3_nil : covered3 [] = 0 := by
  unfold covered3
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts3.zip onWts3)
  intro pr
  simp

/-- THE UNION-BOUND at s=3 (the landed covered2_le_sum's mirror). -/
theorem covered3_le_sum (terms : List (List Lit)) :
    covered3 terms ≤ (terms.map load3).sum := by
  induction terms with
  | nil => rw [covered3_nil]; simp
  | cons t rest ih =>
    have hsplit := covered3_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered3_eq_4 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts3.zip onWts3, dnfVal terms pr.1 = true) :
    covered3 terms = 4 := by
  show (onPts3.zip onWts3).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 4
  have hfold := foldl_eq_map_sum (onPts3.zip onWts3)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts3.zip onWts3).map Prod.snd = onWts3 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load3_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load3 t ≤ 1) :
    (terms.map load3).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load3 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on3_sat : ∀ wp ∈ onPts3, satOfBits wp = true := by
  have hall : onPts3.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off3_unsat : ∀ o ∈ offPts3, satOfBits o = false := by
  have hall : offPts3.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=3 CONTRADICTION (the landed no_correct_2_dnf's s=3 mirror):
no 3-term DNF of length-8 terms is correct on A6w. -/

theorem no_correct_3_dnf (terms : List (List Lit))
    (hcount : terms.length = 3) (hlen : ∀ t ∈ terms, t.length = 8)
    (hcorr : ∀ a ∈ A6w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts3, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts3 ⊆ A6w := by decide
      have hmem : o ∈ A6w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off3_unsat o ho] at hbit
      simp at hbit
  have hsum := covered3_le_sum terms
  have hle1 : ∀ t ∈ terms, load3 t ≤ 1 := fun t ht =>
    load3_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load3_le terms hle1
  have hle3 : (terms.map load3).sum ≤ 3 := by omega
  have hon : ∀ wp ∈ onPts3, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts3 ⊆ A6w := by decide
    have hmem : wp ∈ A6w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on3_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq4 : covered3 terms = 4 := covered3_eq_4 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts3 onWts3 pr hpr))
  omega
