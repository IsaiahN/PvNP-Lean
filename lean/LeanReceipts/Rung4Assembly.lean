import LeanReceipts.Rung4wScan
import LeanReceipts.Rung2Assembly

/-!
# Rung4Assembly — the s=4 receipt: no 4-term DNF is correct on A7w

THE PER-S SCAN RECEIPT #4 (`no_correct_4_dnf`, the landed `no_correct_2_dnf`'s
mechanical clone): the scan (Rung4wScan) supplies the load bound; the shared kit
(Rung2Assembly — patOf_8_bounded, digit_mod/div, the foldl lemmas — landed)
supplies the union-bound and the pattern enumeration; the mass contradiction
5 > 4 * 1 closes. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The scan-bridging (the landed allW2_cover route, at s=4) -/

theorem allW4_cover (fuel lo : Nat) (h : allW4 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck4 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW4] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk4_key (k : Nat) (hk : k < 4) : allW4 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk4_0
  | 1 => exact wchunk4_1
  | 2 => exact wchunk4_2
  | 3 => exact wchunk4_3
  | (k' + 4) => omega

theorem wcheck4_of_lt (j : Nat) (hj : j < 8192) : wCheck4 j = true := by
  have hk : j / 2048 < 4 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW4_cover 11 (2048 * (j / 2048)) (wchunk4_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND (the landed load2_le_1's s=4 mirror): a length-8 term that
errs on no OFF point carries load at most 1. -/

theorem load4_le_1 (t : List Lit) (hlen : t.length = 8)
    (hoff : ∀ o ∈ offPts4, termSat t o = false) : load4 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_8_bounded t hlen
  have hwt := wcheck4_of_lt j (by omega)
  simp only [wCheck4, hj] at hwt
  have hany : offPts4.any (fun o => termSat t o) = false := by
    cases h : offPts4.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=4 mass chain (the landed covered2 route, at total 5) -/

/-- The covered weight of a term-list over the weighted ON points (the landed
covered2 at s=4). -/
def covered4 (terms : List (List Lit)) : Nat :=
  (onPts4.zip onWts4).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered4_split (t : List Lit) (rest : List (List Lit)) :
    covered4 (t :: rest) ≤ load4 t + covered4 rest := by
  unfold covered4
  show (onPts4.zip onWts4).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts4.zip onWts4).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts4.zip onWts4).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts4.zip onWts4) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts4.zip onWts4)
  omega

theorem covered4_nil : covered4 [] = 0 := by
  unfold covered4
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts4.zip onWts4)
  intro pr
  simp

/-- THE UNION-BOUND at s=4 (the landed covered2_le_sum's mirror). -/
theorem covered4_le_sum (terms : List (List Lit)) :
    covered4 terms ≤ (terms.map load4).sum := by
  induction terms with
  | nil => rw [covered4_nil]; simp
  | cons t rest ih =>
    have hsplit := covered4_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered4_eq_5 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts4.zip onWts4, dnfVal terms pr.1 = true) :
    covered4 terms = 5 := by
  show (onPts4.zip onWts4).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 5
  have hfold := foldl_eq_map_sum (onPts4.zip onWts4)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts4.zip onWts4).map Prod.snd = onWts4 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load4_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load4 t ≤ 1) :
    (terms.map load4).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load4 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on4_sat : ∀ wp ∈ onPts4, satOfBits wp = true := by
  have hall : onPts4.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off4_unsat : ∀ o ∈ offPts4, satOfBits o = false := by
  have hall : offPts4.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=4 CONTRADICTION (the landed no_correct_2_dnf's s=4 mirror):
no 4-term DNF of length-8 terms is correct on A7w. -/

theorem no_correct_4_dnf (terms : List (List Lit))
    (hcount : terms.length = 4) (hlen : ∀ t ∈ terms, t.length = 8)
    (hcorr : ∀ a ∈ A7w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts4, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts4 ⊆ A7w := by decide
      have hmem : o ∈ A7w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off4_unsat o ho] at hbit
      simp at hbit
  have hsum := covered4_le_sum terms
  have hle1 : ∀ t ∈ terms, load4 t ≤ 1 := fun t ht =>
    load4_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load4_le terms hle1
  have hle4 : (terms.map load4).sum ≤ 4 := by omega
  have hon : ∀ wp ∈ onPts4, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts4 ⊆ A7w := by decide
    have hmem : wp ∈ A7w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on4_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq5 : covered4 terms = 5 := covered4_eq_5 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts4 onWts4 pr hpr))
  omega
