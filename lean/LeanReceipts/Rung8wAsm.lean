import LeanReceipts.Rung8wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung8wAsm — the s=8 receipt: no 8-term DNF is correct on Cert8w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_8_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung8wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction 9 > 8 * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s=8) -/

theorem allW8_cover (fuel lo : Nat) (h : allW8 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck8 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW8] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk8_key (k : Nat) (hk : k < 29) : allW8 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk8_0
  | 1 => exact wchunk8_1
  | 2 => exact wchunk8_2
  | 3 => exact wchunk8_3
  | 4 => exact wchunk8_4
  | 5 => exact wchunk8_5
  | 6 => exact wchunk8_6
  | 7 => exact wchunk8_7
  | 8 => exact wchunk8_8
  | 9 => exact wchunk8_9
  | 10 => exact wchunk8_10
  | 11 => exact wchunk8_11
  | 12 => exact wchunk8_12
  | 13 => exact wchunk8_13
  | 14 => exact wchunk8_14
  | 15 => exact wchunk8_15
  | 16 => exact wchunk8_16
  | 17 => exact wchunk8_17
  | 18 => exact wchunk8_18
  | 19 => exact wchunk8_19
  | 20 => exact wchunk8_20
  | 21 => exact wchunk8_21
  | 22 => exact wchunk8_22
  | 23 => exact wchunk8_23
  | 24 => exact wchunk8_24
  | 25 => exact wchunk8_25
  | 26 => exact wchunk8_26
  | 27 => exact wchunk8_27
  | 28 => exact wchunk8_28
  | (k' + 29) => omega

theorem wcheck8_of_lt (j : Nat) (hj : j < 59392) : wCheck8 j = true := by
  have hk : j / 2048 < 29 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW8_cover 11 (2048 * (j / 2048)) (wchunk8_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load8_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts8, termSat t o = false) : load8 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck8_of_lt j (by omega)
  simp only [wCheck8, hj] at hwt
  have hany : offPts8.any (fun o => termSat t o) = false := by
    cases h : offPts8.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=8 mass chain (the landed coveredW12 route, at total 9) -/

/-- The covered weight of a term-list over the weighted ON points. -/
def covered8 (terms : List (List Lit)) : Nat :=
  (onPts8.zip onWts8).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered8_split (t : List Lit) (rest : List (List Lit)) :
    covered8 (t :: rest) ≤ load8 t + covered8 rest := by
  unfold covered8
  show (onPts8.zip onWts8).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts8.zip onWts8).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts8.zip onWts8).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts8.zip onWts8) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts8.zip onWts8)
  omega

theorem covered8_nil : covered8 [] = 0 := by
  unfold covered8
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts8.zip onWts8)
  intro pr
  simp

/-- THE UNION-BOUND at s=8 (the landed covered_le_sum's mirror). -/
theorem covered8_le_sum (terms : List (List Lit)) :
    covered8 terms ≤ (terms.map load8).sum := by
  induction terms with
  | nil => rw [covered8_nil]; simp
  | cons t rest ih =>
    have hsplit := covered8_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered8_eq_9 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts8.zip onWts8, dnfVal terms pr.1 = true) :
    covered8 terms = 9 := by
  show (onPts8.zip onWts8).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 9
  have hfold := foldl_eq_map_sum (onPts8.zip onWts8)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts8.zip onWts8).map Prod.snd = onWts8 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load8_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load8 t ≤ 1) :
    (terms.map load8).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load8 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on8_sat : ∀ wp ∈ onPts8, satOfBits wp = true := by
  have hall : onPts8.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off8_unsat : ∀ o ∈ offPts8, satOfBits o = false := by
  have hall : offPts8.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=8 CONTRADICTION (the landed no_correct_12_dnf's mirror):
no 8-term DNF of length-10 terms is correct on Cert8w. -/

theorem no_correct_8_dnf (terms : List (List Lit))
    (hcount : terms.length = 8) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert8w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts8, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts8 ⊆ Cert8w := by decide
      have hmem : o ∈ Cert8w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off8_unsat o ho] at hbit
      simp at hbit
  have hsum := covered8_le_sum terms
  have hle1 : ∀ t ∈ terms, load8 t ≤ 1 := fun t ht =>
    load8_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load8_le terms hle1
  have hle8 : (terms.map load8).sum ≤ 8 := by omega
  have hon : ∀ wp ∈ onPts8, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts8 ⊆ Cert8w := by decide
    have hmem : wp ∈ Cert8w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on8_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq9 : covered8 terms = 9 := covered8_eq_9 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts8 onWts8 pr hpr))
  omega
