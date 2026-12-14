import LeanReceipts.Rung11wScan
import LeanReceipts.Rung12Assembly

/-!
# Rung11wAsm — the s=11 receipt: no 11-term DNF is correct on Cert11w (the s=12 shape)

THE MASS-ONLY ASSEMBLY (`no_correct_11_dnf`, the landed `no_correct_12_dnf`'s
mechanical mirror): the scan (Rung11wScan) supplies the load bound via the shared
kit (Rung12Assembly — patOf_10_bounded, the foldl lemmas, foldl_eq_map_sum,
zip_mem_fst — landed); the mass contradiction 12 > 11 * 1 closes. The receipt
is a WCert MASS-ONLY member (the size bound fails — the record's residual (i), run
194); NO packingcert binding. NO P VS NP CLAIM.
-/

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

/-! ### The scan-bridging (the landed allW12_cover route, at s=11) -/

theorem allW11_cover (fuel lo : Nat) (h : allW11 fuel lo = true) :
    ∀ j, lo ≤ j → j < lo + 2 ^ fuel → wCheck11 j = true := by
  induction fuel generalizing lo with
  | zero =>
    intro j h1 h2
    have hj : j = lo := by omega
    subst hj
    exact h
  | succ f ih =>
    rw [allW11] at h
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
    intro j h1 h2
    rcases Nat.lt_or_ge j (lo + 2 ^ f) with hj | hj
    · exact ih lo ha j h1 hj
    · exact ih (lo + 2 ^ f) hb j (by omega) (by omega)

theorem wchunk11_key (k : Nat) (hk : k < 29) : allW11 11 (2048 * k) = true := by
  match k with
  | 0 => exact wchunk11_0
  | 1 => exact wchunk11_1
  | 2 => exact wchunk11_2
  | 3 => exact wchunk11_3
  | 4 => exact wchunk11_4
  | 5 => exact wchunk11_5
  | 6 => exact wchunk11_6
  | 7 => exact wchunk11_7
  | 8 => exact wchunk11_8
  | 9 => exact wchunk11_9
  | 10 => exact wchunk11_10
  | 11 => exact wchunk11_11
  | 12 => exact wchunk11_12
  | 13 => exact wchunk11_13
  | 14 => exact wchunk11_14
  | 15 => exact wchunk11_15
  | 16 => exact wchunk11_16
  | 17 => exact wchunk11_17
  | 18 => exact wchunk11_18
  | 19 => exact wchunk11_19
  | 20 => exact wchunk11_20
  | 21 => exact wchunk11_21
  | 22 => exact wchunk11_22
  | 23 => exact wchunk11_23
  | 24 => exact wchunk11_24
  | 25 => exact wchunk11_25
  | 26 => exact wchunk11_26
  | 27 => exact wchunk11_27
  | 28 => exact wchunk11_28
  | (k' + 29) => omega

theorem wcheck11_of_lt (j : Nat) (hj : j < 59392) : wCheck11 j = true := by
  have hk : j / 2048 < 29 := by omega
  have hmod : j % 2048 < 2048 := Nat.mod_lt _ (by omega)
  have hsum : 2048 * (j / 2048) + j % 2048 = j := by omega
  exact allW11_cover 11 (2048 * (j / 2048)) (wchunk11_key (j / 2048) hk) j (by omega) (by omega)

/-! ### THE LOAD-BOUND: a length-10 term that errs on no OFF point carries load at
most 1 (the landed load12_le_2's mirror, via the landed patOf_10_bounded). -/

theorem load11_le_1 (t : List Lit) (hlen : t.length = 10)
    (hoff : ∀ o ∈ offPts11, termSat t o = false) : load11 t ≤ 1 := by
  obtain ⟨j, hjb, hj⟩ := patOf_10_bounded t hlen
  have hwt := wcheck11_of_lt j (by omega)
  simp only [wCheck11, hj] at hwt
  have hany : offPts11.any (fun o => termSat t o) = false := by
    cases h : offPts11.any (fun o => termSat t o) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨o, hom, hoe⟩ := List.any_eq_true.mp h
      exact absurd (hoff o hom) (by intro h; rw [hoe] at h; exact Bool.noConfusion h)
  rw [hany] at hwt
  simp only [Bool.false_or, decide_eq_true_iff] at hwt
  exact hwt

/-! ### The s=11 mass chain (the landed coveredW12 route, at total 12) -/

/-- The covered weight of a term-list over the weighted ON points. -/
def covered11 (terms : List (List Lit)) : Nat :=
  (onPts11.zip onWts11).foldl
    (fun acc pr => acc + if terms.any (fun t => termSat t pr.1) then pr.2 else 0) 0

theorem covered11_split (t : List Lit) (rest : List (List Lit)) :
    covered11 (t :: rest) ≤ load11 t + covered11 rest := by
  unfold covered11
  show (onPts11.zip onWts11).foldl
      (fun acc pr => acc + if (termSat t pr.1 || rest.any (fun t' => termSat t' pr.1)) then pr.2 else 0) 0
    ≤ (onPts11.zip onWts11).foldl (fun acc pr => acc + if termSat t pr.1 then pr.2 else 0) 0
      + (onPts11.zip onWts11).foldl (fun acc pr => acc + if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0) 0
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
    hpoint (onPts11.zip onWts11) 0
  have hadd := foldl_sum_add
    (fun pr => (if termSat t pr.1 then pr.2 else 0))
    (fun pr => (if rest.any (fun t' => termSat t' pr.1) then pr.2 else 0))
    (onPts11.zip onWts11)
  omega

theorem covered11_nil : covered11 [] = 0 := by
  unfold covered11
  apply foldl_add_if_false (fun pr => ([] : List (List Lit)).any (fun t => termSat t pr.1))
    (onPts11.zip onWts11)
  intro pr
  simp

/-- THE UNION-BOUND at s=11 (the landed covered_le_sum's mirror). -/
theorem covered11_le_sum (terms : List (List Lit)) :
    covered11 terms ≤ (terms.map load11).sum := by
  induction terms with
  | nil => rw [covered11_nil]; simp
  | cons t rest ih =>
    have hsplit := covered11_split t rest
    simp only [List.map_cons, List.sum_cons] at *
    omega

theorem covered11_eq_12 (terms : List (List Lit))
    (hcorr : ∀ pr ∈ onPts11.zip onWts11, dnfVal terms pr.1 = true) :
    covered11 terms = 12 := by
  show (onPts11.zip onWts11).foldl (fun a pr => a + if dnfVal terms pr.1 then pr.2 else 0) 0 = 12
  have hfold := foldl_eq_map_sum (onPts11.zip onWts11)
    (fun pr => if dnfVal terms pr.1 then pr.2 else 0) ?_
  · rw [hfold]
    have hz : (onPts11.zip onWts11).map Prod.snd = onWts11 := rfl
    rw [hz]
    rfl
  · intro pr hpr
    rw [hcorr pr hpr]
    rfl

theorem map_load11_le (terms : List (List Lit))
    (hb : ∀ t ∈ terms, load11 t ≤ 1) :
    (terms.map load11).sum ≤ 1 * terms.length := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have h2 : ∀ x ∈ rest, load11 x ≤ 1 := by intro x hx; exact hb x (by simp [hx])
    have h1 := hb t (by simp)
    have hrest := ih h2
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem on11_sat : ∀ wp ∈ onPts11, satOfBits wp = true := by
  have hall : onPts11.all (fun wp => satOfBits wp == true) = true := rfl
  intro wp hwp
  have h := List.all_eq_true.mp hall wp hwp
  simpa using h

theorem off11_unsat : ∀ o ∈ offPts11, satOfBits o = false := by
  have hall : offPts11.all (fun o => satOfBits o == false) = true := rfl
  intro o ho
  have h := List.all_eq_true.mp hall o ho
  simpa using h

/-! ### THE S=11 CONTRADICTION (the landed no_correct_12_dnf's mirror):
no 11-term DNF of length-10 terms is correct on Cert11w. -/

theorem no_correct_11_dnf (terms : List (List Lit))
    (hcount : terms.length = 11) (hlen : ∀ t ∈ terms, t.length = 10)
    (hcorr : ∀ a ∈ Cert11w, dnfVal terms a == satOfBits a) : False := by
  have hoff : ∀ t ∈ terms, ∀ o ∈ offPts11, termSat t o = false := by
    intro t ht o ho
    cases hto : termSat t o with
    | false => rfl
    | true =>
      exfalso
      have hdv : dnfVal terms o = true := by
        unfold dnfVal
        exact List.any_eq_true.mpr ⟨t, ht, hto⟩
      have hsub : offPts11 ⊆ Cert11w := by decide
      have hmem : o ∈ Cert11w := hsub ho
      have hbit := hcorr o hmem
      rw [hdv, off11_unsat o ho] at hbit
      simp at hbit
  have hsum := covered11_le_sum terms
  have hle1 : ∀ t ∈ terms, load11 t ≤ 1 := fun t ht =>
    load11_le_1 t (hlen t ht) (hoff t ht)
  have hmap := map_load11_le terms hle1
  have hle11 : (terms.map load11).sum ≤ 11 := by omega
  have hon : ∀ wp ∈ onPts11, dnfVal terms wp = true := by
    intro wp hwp
    have hsubw : onPts11 ⊆ Cert11w := by decide
    have hmem : wp ∈ Cert11w := hsubw hwp
    have hbit := hcorr wp hmem
    have hsat := on11_sat wp hwp
    rw [hsat] at hbit
    simpa using hbit
  have heq12 : covered11 terms = 12 := covered11_eq_12 terms
    (fun pr hpr => hon pr.1 (zip_mem_fst onPts11 onWts11 pr hpr))
  omega
