import LeanReceipts.Rung7wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung7wAsm — the s=7 receipt: no 7-term DNF is correct on Cert7w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_7_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung7wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction 8 > 7 * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s=7) -/

theorem allW7_cover (fuel lo : Nat) (h : allW7 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck7 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW7] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk7_key (k : Nat) (hk : k < 29) : allW7 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk7_0
  | 1 => exact wchunk7_1
  | 2 => exact wchunk7_2
  | 3 => exact wchunk7_3
  | 4 => exact wchunk7_4
  | 5 => exact wchunk7_5
  | 6 => exact wchunk7_6
  | 7 => exact wchunk7_7
  | 8 => exact wchunk7_8
  | 9 => exact wchunk7_9
  | 10 => exact wchunk7_10
  | 11 => exact wchunk7_11
  | 12 => exact wchunk7_12
  | 13 => exact wchunk7_13
  | 14 => exact wchunk7_14
  | 15 => exact wchunk7_15
  | 16 => exact wchunk7_16
  | 17 => exact wchunk7_17
  | 18 => exact wchunk7_18
  | 19 => exact wchunk7_19
  | 20 => exact wchunk7_20
  | 21 => exact wchunk7_21
  | 22 => exact wchunk7_22
  | 23 => exact wchunk7_23
  | 24 => exact wchunk7_24
  | 25 => exact wchunk7_25
  | 26 => exact wchunk7_26
  | 27 => exact wchunk7_27
  | 28 => exact wchunk7_28
  | (k' + 29) => omega

theorem wcheck7_of_lt (j : Nat) (hj : j < 59392) : wCheck7 j = true := by
  have hk : j / 2048 < 29 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW7_cover 11 (2048 * (j / 2048)) (wchunk7_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load7_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts7, termSat t o = false) : load7 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck7_of_lt j (by omega)
  simp only [wCheck7, hj] at hwt
  have hany : offPts7.any (fun o => termSat t o) = false := by
    cases h : offPts7.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=7 mass chain (the landed coveredW12 route, at total 8) -/

/-- The covered weight of a term-list over the weighted ON points. -/
def covered7 (terms : List (List Lit)) : Nat :=
  (onPts7.zip onWts7).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered7_split (t : List Lit) (rest : List (List Lit)) :
    covered7 (t :: rest) ≤ load7 t + covered7 rest := by
  unfold covered7
  show (onPts7.zip onWts7).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts7.zip onWts7).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts7.zip onWts7).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts7.zip onWts7) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts7.zip onWts7)
  omega

theorem covered7_nil : covered7 [] = 0 := by
  unfold covered7
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts7.zip onWts7)
  intro pr
  simp

/-- THE UNION-BOUND at s=7 (the landed covered_le_sum's mirror). -/
theorem covered7_le_sum (terms : List (List Lit)) :
    covered7 terms ≤ (terms.map load7).sum := by
  induction terms with
  | nil => rw [covered7_nil]; simp
  | cons t rest ih =>
    have hsplit := covered7_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered7_eq_8 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts7.zip onWts7, dnfVal terms pr.1 = true) :
    covered7 terms = 8 := by
  show (onPts7.zip onWts7).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 8
  have hfold := foldl_eq_map_sum (onPts7.zip onWts7)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts7.zip onWts7).map Prod.snd = onWts7 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load7_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load7 t ≤ 1) :
    (terms.map load7).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load7 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on7_sat : ∀ wp ∈ onPts7, satOfBits wp = true := by
  have hall : onPts7.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off7_unsat : ∀ o ∈ offPts7, satOfBits o = false := by
  have hall : offPts7.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=7 CONTRADICTION (the landed no_correct_12_dnf's mirror):
no 7-term DNF of length-10 terms is correct on Cert7w. -/

theorem no_correct_7_dnf (terms : List (List Lit))
    (hcount : terms.length = 7) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert7w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts7, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts7 ⊆ Cert7w := by decide
      have hmem : o ∈ Cert7w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off7_unsat o ho] at hbit
      simp at hbit
  have hsum := covered7_le_sum terms
  have hle1 : ∀ t ∈ terms, load7 t ≤ 1 := fun t ht =>
    load7_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load7_le terms hle1
  have hle7 : (terms.map load7).sum ≤ 7 := by omega
  have hon : ∀ wp ∈ onPts7, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts7 ⊆ Cert7w := by decide
    have hmem : wp ∈ Cert7w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on7_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq8 : covered7 terms = 8 := covered7_eq_8 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts7 onWts7 pr hpr))
  omega
