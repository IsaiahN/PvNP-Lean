import LeanReceipts.Rung5wScan
import LeanReceipts.Rung2Assembly

/-!
# Rung5Assembly — the s=5 receipt: no 5-term DNF is correct on Cert5w

THE PER-S SCAN RECEIPT #5 (`no_correct_5_dnf`, the landed `no_correct_2_dnf`'s
mechanical clone): the scan (Rung5wScan) supplies the load bound; the shared kit
(Rung2Assembly — patOf_8_bounded, digit_mod/div, the foldl lemmas — landed)
supplies the union-bound and the pattern enumeration; the mass contradiction
6 > 5 * 1 closes. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 1000000

/-! ### The scan-bridging (the landed allW2_cover route, at s=5) -/

theorem allW5_cover (fuel lo : Nat) (h : allW5 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck5 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW5] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk5_key (k : Nat) (hk : k < 4) : allW5 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk5_0
  | 1 => exact wchunk5_1
  | 2 => exact wchunk5_2
  | 3 => exact wchunk5_3
  | (k' + 4) => omega

theorem wcheck5_of_lt (j : Nat) (hj : j < 8192) : wCheck5 j = true := by
  have hk : j / 2048 < 4 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW5_cover 11 (2048 * (j / 2048)) (wchunk5_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND (the landed load2_le_1's s=5 mirror): a length-8 term that
errs on no OFF point carries load at most 1. -/

theorem load5_le_1 (t : List Lit) (hlen : t.length = 8)
    (hoff : ∀ o ∈ offPts5, termSat t o = false) : load5 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_8_bounded t hlen
  have hwt := wcheck5_of_lt j (by omega)
  simp only [wCheck5, hj] at hwt
  have hany : offPts5.any (fun o => termSat t o) = false := by
    cases h : offPts5.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=5 mass chain (the landed covered2 route, at total 6) -/

/-- The covered weight of a term-list over the weighted ON points (the landed
covered2 at s=5). -/
def covered5 (terms : List (List Lit)) : Nat :=
  (onPts5.zip onWts5).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered5_split (t : List Lit) (rest : List (List Lit)) :
    covered5 (t :: rest) ≤ load5 t + covered5 rest := by
  unfold covered5
  show (onPts5.zip onWts5).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts5.zip onWts5).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts5.zip onWts5).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts5.zip onWts5) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts5.zip onWts5)
  omega

theorem covered5_nil : covered5 [] = 0 := by
  unfold covered5
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts5.zip onWts5)
  intro pr
  simp

/-- THE UNION-BOUND at s=5 (the landed covered2_le_sum's mirror). -/
theorem covered5_le_sum (terms : List (List Lit)) :
    covered5 terms ≤ (terms.map load5).sum := by
  induction terms with
  | nil => rw [covered5_nil]; simp
  | cons t rest ih =>
    have hsplit := covered5_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered5_eq_6 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts5.zip onWts5, dnfVal terms pr.1 = true) :
    covered5 terms = 6 := by
  show (onPts5.zip onWts5).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 6
  have hfold := foldl_eq_map_sum (onPts5.zip onWts5)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts5.zip onWts5).map Prod.snd = onWts5 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load5_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load5 t ≤ 1) :
    (terms.map load5).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load5 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on5_sat : ∀ wp ∈ onPts5, satOfBits wp = true := by
  have hall : onPts5.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off5_unsat : ∀ o ∈ offPts5, satOfBits o = false := by
  have hall : offPts5.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=5 CONTRADICTION (the landed no_correct_2_dnf's s=5 mirror):
no 5-term DNF of length-8 terms is correct on Cert5w. -/

theorem no_correct_5_dnf (terms : List (List Lit))
    (hcount : terms.length = 5) (hlen : ∀ t ∈ terms, t.length = 8)
    (hcorr : ∀ a ∈ Cert5w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts5, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts5 ⊆ Cert5w := by decide
      have hmem : o ∈ Cert5w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off5_unsat o ho] at hbit
      simp at hbit
  have hsum := covered5_le_sum terms
  have hle1 : ∀ t ∈ terms, load5 t ≤ 1 := fun t ht =>
    load5_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load5_le terms hle1
  have hle5 : (terms.map load5).sum ≤ 5 := by omega
  have hon : ∀ wp ∈ onPts5, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts5 ⊆ Cert5w := by decide
    have hmem : wp ∈ Cert5w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on5_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq6 : covered5 terms = 6 := covered5_eq_6 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts5 onWts5 pr hpr))
  omega
