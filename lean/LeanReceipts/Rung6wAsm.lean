import LeanReceipts.Rung6wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung6wAsm — the s=6 receipt: no 6-term DNF is correct on Cert6w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_6_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung6wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction 7 > 6 * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s=6) -/

theorem allW6_cover (fuel lo : Nat) (h : allW6 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck6 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW6] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk6_key (k : Nat) (hk : k < 29) : allW6 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk6_0
  | 1 => exact wchunk6_1
  | 2 => exact wchunk6_2
  | 3 => exact wchunk6_3
  | 4 => exact wchunk6_4
  | 5 => exact wchunk6_5
  | 6 => exact wchunk6_6
  | 7 => exact wchunk6_7
  | 8 => exact wchunk6_8
  | 9 => exact wchunk6_9
  | 10 => exact wchunk6_10
  | 11 => exact wchunk6_11
  | 12 => exact wchunk6_12
  | 13 => exact wchunk6_13
  | 14 => exact wchunk6_14
  | 15 => exact wchunk6_15
  | 16 => exact wchunk6_16
  | 17 => exact wchunk6_17
  | 18 => exact wchunk6_18
  | 19 => exact wchunk6_19
  | 20 => exact wchunk6_20
  | 21 => exact wchunk6_21
  | 22 => exact wchunk6_22
  | 23 => exact wchunk6_23
  | 24 => exact wchunk6_24
  | 25 => exact wchunk6_25
  | 26 => exact wchunk6_26
  | 27 => exact wchunk6_27
  | 28 => exact wchunk6_28
  | (k' + 29) => omega

theorem wcheck6_of_lt (j : Nat) (hj : j < 59392) : wCheck6 j = true := by
  have hk : j / 2048 < 29 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW6_cover 11 (2048 * (j / 2048)) (wchunk6_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load6_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts6, termSat t o = false) : load6 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck6_of_lt j (by omega)
  simp only [wCheck6, hj] at hwt
  have hany : offPts6.any (fun o => termSat t o) = false := by
    cases h : offPts6.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=6 mass chain (the landed coveredW12 route, at total 7) -/

/-- The covered weight of a term-list over the weighted ON points. -/
def covered6 (terms : List (List Lit)) : Nat :=
  (onPts6.zip onWts6).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered6_split (t : List Lit) (rest : List (List Lit)) :
    covered6 (t :: rest) ≤ load6 t + covered6 rest := by
  unfold covered6
  show (onPts6.zip onWts6).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts6.zip onWts6).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts6.zip onWts6).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts6.zip onWts6) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts6.zip onWts6)
  omega

theorem covered6_nil : covered6 [] = 0 := by
  unfold covered6
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts6.zip onWts6)
  intro pr
  simp

/-- THE UNION-BOUND at s=6 (the landed covered_le_sum's mirror). -/
theorem covered6_le_sum (terms : List (List Lit)) :
    covered6 terms ≤ (terms.map load6).sum := by
  induction terms with
  | nil => rw [covered6_nil]; simp
  | cons t rest ih =>
    have hsplit := covered6_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered6_eq_7 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts6.zip onWts6, dnfVal terms pr.1 = true) :
    covered6 terms = 7 := by
  show (onPts6.zip onWts6).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 7
  have hfold := foldl_eq_map_sum (onPts6.zip onWts6)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts6.zip onWts6).map Prod.snd = onWts6 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load6_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load6 t ≤ 1) :
    (terms.map load6).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load6 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on6_sat : ∀ wp ∈ onPts6, satOfBits wp = true := by
  have hall : onPts6.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off6_unsat : ∀ o ∈ offPts6, satOfBits o = false := by
  have hall : offPts6.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=6 CONTRADICTION (the landed no_correct_12_dnf's mirror):
no 6-term DNF of length-10 terms is correct on Cert6w. -/

theorem no_correct_6_dnf (terms : List (List Lit))
    (hcount : terms.length = 6) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert6w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts6, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts6 ⊆ Cert6w := by decide
      have hmem : o ∈ Cert6w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off6_unsat o ho] at hbit
      simp at hbit
  have hsum := covered6_le_sum terms
  have hle1 : ∀ t ∈ terms, load6 t ≤ 1 := fun t ht =>
    load6_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load6_le terms hle1
  have hle6 : (terms.map load6).sum ≤ 6 := by omega
  have hon : ∀ wp ∈ onPts6, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts6 ⊆ Cert6w := by decide
    have hmem : wp ∈ Cert6w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on6_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq7 : covered6 terms = 7 := covered6_eq_7 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts6 onWts6 pr hpr))
  omega
