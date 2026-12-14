import LeanReceipts.Rung9wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung9wAsm — the s=9 receipt: no 9-term DNF is correct on Cert9w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_9_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung9wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction 10 > 9 * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s=9) -/

theorem allW9_cover (fuel lo : Nat) (h : allW9 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck9 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW9] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk9_key (k : Nat) (hk : k < 29) : allW9 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk9_0
  | 1 => exact wchunk9_1
  | 2 => exact wchunk9_2
  | 3 => exact wchunk9_3
  | 4 => exact wchunk9_4
  | 5 => exact wchunk9_5
  | 6 => exact wchunk9_6
  | 7 => exact wchunk9_7
  | 8 => exact wchunk9_8
  | 9 => exact wchunk9_9
  | 10 => exact wchunk9_10
  | 11 => exact wchunk9_11
  | 12 => exact wchunk9_12
  | 13 => exact wchunk9_13
  | 14 => exact wchunk9_14
  | 15 => exact wchunk9_15
  | 16 => exact wchunk9_16
  | 17 => exact wchunk9_17
  | 18 => exact wchunk9_18
  | 19 => exact wchunk9_19
  | 20 => exact wchunk9_20
  | 21 => exact wchunk9_21
  | 22 => exact wchunk9_22
  | 23 => exact wchunk9_23
  | 24 => exact wchunk9_24
  | 25 => exact wchunk9_25
  | 26 => exact wchunk9_26
  | 27 => exact wchunk9_27
  | 28 => exact wchunk9_28
  | (k' + 29) => omega

theorem wcheck9_of_lt (j : Nat) (hj : j < 59392) : wCheck9 j = true := by
  have hk : j / 2048 < 29 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW9_cover 11 (2048 * (j / 2048)) (wchunk9_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load9_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts9, termSat t o = false) : load9 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck9_of_lt j (by omega)
  simp only [wCheck9, hj] at hwt
  have hany : offPts9.any (fun o => termSat t o) = false := by
    cases h : offPts9.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=9 mass chain (the landed coveredW12 route, at total 10) -/

/-- The covered weight of a term-list over the weighted ON points. -/
def covered9 (terms : List (List Lit)) : Nat :=
  (onPts9.zip onWts9).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered9_split (t : List Lit) (rest : List (List Lit)) :
    covered9 (t :: rest) ≤ load9 t + covered9 rest := by
  unfold covered9
  show (onPts9.zip onWts9).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts9.zip onWts9).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts9.zip onWts9).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts9.zip onWts9) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts9.zip onWts9)
  omega

theorem covered9_nil : covered9 [] = 0 := by
  unfold covered9
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts9.zip onWts9)
  intro pr
  simp

/-- THE UNION-BOUND at s=9 (the landed covered_le_sum's mirror). -/
theorem covered9_le_sum (terms : List (List Lit)) :
    covered9 terms ≤ (terms.map load9).sum := by
  induction terms with
  | nil => rw [covered9_nil]; simp
  | cons t rest ih =>
    have hsplit := covered9_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered9_eq_10 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts9.zip onWts9, dnfVal terms pr.1 = true) :
    covered9 terms = 10 := by
  show (onPts9.zip onWts9).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 10
  have hfold := foldl_eq_map_sum (onPts9.zip onWts9)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts9.zip onWts9).map Prod.snd = onWts9 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load9_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load9 t ≤ 1) :
    (terms.map load9).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load9 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on9_sat : ∀ wp ∈ onPts9, satOfBits wp = true := by
  have hall : onPts9.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off9_unsat : ∀ o ∈ offPts9, satOfBits o = false := by
  have hall : offPts9.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=9 CONTRADICTION (the landed no_correct_12_dnf's mirror):
no 9-term DNF of length-10 terms is correct on Cert9w. -/

theorem no_correct_9_dnf (terms : List (List Lit))
    (hcount : terms.length = 9) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert9w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts9, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts9 ⊆ Cert9w := by decide
      have hmem : o ∈ Cert9w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off9_unsat o ho] at hbit
      simp at hbit
  have hsum := covered9_le_sum terms
  have hle1 : ∀ t ∈ terms, load9 t ≤ 1 := fun t ht =>
    load9_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load9_le terms hle1
  have hle9 : (terms.map load9).sum ≤ 9 := by omega
  have hon : ∀ wp ∈ onPts9, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts9 ⊆ Cert9w := by decide
    have hmem : wp ∈ Cert9w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on9_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq10 : covered9 terms = 10 := covered9_eq_10 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts9 onWts9 pr hpr))
  omega
