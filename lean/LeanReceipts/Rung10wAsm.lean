import LeanReceipts.Rung10wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung10wAsm — the s=10 receipt: no 10-term DNF is correct on Cert10w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_10_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung10wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction 11 > 10 * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s=10) -/

theorem allW10_cover (fuel lo : Nat) (h : allW10 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck10 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW10] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk10_key (k : Nat) (hk : k < 29) : allW10 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk10_0
  | 1 => exact wchunk10_1
  | 2 => exact wchunk10_2
  | 3 => exact wchunk10_3
  | 4 => exact wchunk10_4
  | 5 => exact wchunk10_5
  | 6 => exact wchunk10_6
  | 7 => exact wchunk10_7
  | 8 => exact wchunk10_8
  | 9 => exact wchunk10_9
  | 10 => exact wchunk10_10
  | 11 => exact wchunk10_11
  | 12 => exact wchunk10_12
  | 13 => exact wchunk10_13
  | 14 => exact wchunk10_14
  | 15 => exact wchunk10_15
  | 16 => exact wchunk10_16
  | 17 => exact wchunk10_17
  | 18 => exact wchunk10_18
  | 19 => exact wchunk10_19
  | 20 => exact wchunk10_20
  | 21 => exact wchunk10_21
  | 22 => exact wchunk10_22
  | 23 => exact wchunk10_23
  | 24 => exact wchunk10_24
  | 25 => exact wchunk10_25
  | 26 => exact wchunk10_26
  | 27 => exact wchunk10_27
  | 28 => exact wchunk10_28
  | (k' + 29) => omega

theorem wcheck10_of_lt (j : Nat) (hj : j < 59392) : wCheck10 j = true := by
  have hk : j / 2048 < 29 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW10_cover 11 (2048 * (j / 2048)) (wchunk10_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load10_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts10, termSat t o = false) : load10 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck10_of_lt j (by omega)
  simp only [wCheck10, hj] at hwt
  have hany : offPts10.any (fun o => termSat t o) = false := by
    cases h : offPts10.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=10 mass chain (the landed coveredW12 route, at total 11) -/

/-- The covered weight of a term-list over the weighted ON points. -/
def covered10 (terms : List (List Lit)) : Nat :=
  (onPts10.zip onWts10).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered10_split (t : List Lit) (rest : List (List Lit)) :
    covered10 (t :: rest) ≤ load10 t + covered10 rest := by
  unfold covered10
  show (onPts10.zip onWts10).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts10.zip onWts10).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts10.zip onWts10).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts10.zip onWts10) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts10.zip onWts10)
  omega

theorem covered10_nil : covered10 [] = 0 := by
  unfold covered10
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts10.zip onWts10)
  intro pr
  simp

/-- THE UNION-BOUND at s=10 (the landed covered_le_sum's mirror). -/
theorem covered10_le_sum (terms : List (List Lit)) :
    covered10 terms ≤ (terms.map load10).sum := by
  induction terms with
  | nil => rw [covered10_nil]; simp
  | cons t rest ih =>
    have hsplit := covered10_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered10_eq_11 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts10.zip onWts10, dnfVal terms pr.1 = true) :
    covered10 terms = 11 := by
  show (onPts10.zip onWts10).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 11
  have hfold := foldl_eq_map_sum (onPts10.zip onWts10)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts10.zip onWts10).map Prod.snd = onWts10 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load10_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load10 t ≤ 1) :
    (terms.map load10).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load10 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on10_sat : ∀ wp ∈ onPts10, satOfBits wp = true := by
  have hall : onPts10.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off10_unsat : ∀ o ∈ offPts10, satOfBits o = false := by
  have hall : offPts10.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=10 CONTRADICTION (the landed no_correct_12_dnf's mirror):
no 10-term DNF of length-10 terms is correct on Cert10w. -/

theorem no_correct_10_dnf (terms : List (List Lit))
    (hcount : terms.length = 10) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert10w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts10, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts10 ⊆ Cert10w := by decide
      have hmem : o ∈ Cert10w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off10_unsat o ho] at hbit
      simp at hbit
  have hsum := covered10_le_sum terms
  have hle1 : ∀ t ∈ terms, load10 t ≤ 1 := fun t ht =>
    load10_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load10_le terms hle1
  have hle10 : (terms.map load10).sum ≤ 10 := by omega
  have hon : ∀ wp ∈ onPts10, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts10 ⊆ Cert10w := by decide
    have hmem : wp ∈ Cert10w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on10_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq11 : covered10 terms = 11 := covered10_eq_11 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts10 onWts10 pr hpr))
  omega
