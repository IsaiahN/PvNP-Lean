/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_65
  (`AnalyticWindow63` sampled-window calculation — AW15 §3 per-bit
  error tail under the sampled window):

  Mint63 discharged the product-coin encoding, the composed selector
  panel, and the link reduction, leaving exactly one named field:
  `AnalyticWindow63` (alias for Mint59's `OneStepPointwiseLink59`) —
  that the sampled weight really lands in the NEAR window, i.e. the
  AW15 §3 calculation.  The per-bit error terms are already in
  Mint46's §3.1 form (geometric series bound); the window-filter
  restriction of the tail is the missing step.  This mint discharges
  the analytic tail calculation itself, up to the single minimal
  pointwise step:

  * (complement + upper tail, DISCHARGED): the sampled mean's
    complement identity (`sampleWeight_compl`), hence the UPPER
    tail `sampling_upper65` (fraction of `σ` with sampled mean
    `≥ μ + d` is `≤ ε/4`) — Mint57's `sampling57_all_n` is one-sided
    (lower only); the upper one is the same statement on the
    complemented input.
  * (window event, DISCHARGED): the two-sided sampled window
    `windowGood` (sampled mean within the deviation `d` of the true
    mean) has bad fraction `≤ ε/2` (`window_bad65`), and after
    rescaling `ε ↦ ε/2` the bad fraction is `≤ ε/4`
    (`window_bad_quarter65`) — exactly the sampling-bad-set budget
    `Mint63.product_good_fraction63` expects.
  * (per-bit geometric tail composition, DISCHARGED): on any Fintype
    coin space, per-layer bad fractions `≤ (1/4)^i·δ` compose over
    `k` layers to a bad fraction `≤ (4/3)·δ` (`layer_tail_gen65`,
    via the induction `layer_bad_gen65` feeding Mint46's
    `geom_series_bound`), and the joint window-plus-layers good
    fraction is `≥ 1 − ε` (`window_layers65`).
  * (wiring, DISCHARGED): `window_gives_good65` consumes the named
    field below to give the one-step `≥ 1 − ε` good fraction per bit
    on the sampled coin space.

  WHAT REMAINS, exactly (`WindowPointwiseLink65`, NOT discharged):
  the window-filter restriction — on the window-good coins, the
  composed gate really computes `thrBit j x` pointwise (sampled
  weight in the window ⇒ NEAR selector + interpolator recover the
  threshold bit).  This is the minimal remaining step: everything
  around it (sampling tail both sides, window event, per-bit
  geometric tail composition, selector correctness from Mint63,
  interpolation application from Mint59/Mint48) is discharged.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint63
import FrontierB3bMint57

namespace FrontierB3bMint

namespace Mint65

/-! ## The sampled-window deviation and event -/

/-- The AW15 window deviation `d = √10·√(ln 1/ε)/√n` (Mint57's
    calibration point). -/
noncomputable def windowDev (n : Nat) (ε : ℝ) : ℝ :=
  (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n

/-- The sampled window event: the sampled mean lies within the
    deviation of the true mean `|x|/n`. -/
noncomputable def windowGood (n : Nat) (ε : ℝ) (x : Fin n → Bool)
    (σ : Fin (Mint57.ceilDiv10 n) → Fin n) : Prop :=
  (Mint43.weight x : ℝ) / n - windowDev n ε <
    (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ∧
  (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) <
    (Mint43.weight x : ℝ) / n + windowDev n ε

/-- Decidability of the window-good event (classical — the event is
    an open real interval, not computably decidable). -/
noncomputable instance instDecidablePredWindowGood {n : Nat} (ε : ℝ) (x : Fin n → Bool) :
    DecidablePred (fun σ => windowGood n ε x σ) :=
  fun _ => Classical.propDecidable _

/-- Decidability of the window-complement event. -/
noncomputable instance instDecidablePredNotWindowGood {n : Nat} (ε : ℝ) (x : Fin n → Bool) :
    DecidablePred (fun σ => ¬ windowGood n ε x σ) :=
  fun _ => Classical.propDecidable _

/-! ## Complement identities (the upper-tail transport) -/

/-- DISCHARGED: the sampled weight is at most the sample size. -/
theorem sampleWeight_le {n s : Nat} (x : Fin n → Bool) (σ : Fin s → Fin n) :
    Mint46.sampleWeight x σ ≤ s := by
  unfold Mint46.sampleWeight
  calc (∑ i : Fin s, (if x (σ i) then 1 else 0))
      ≤ ∑ i : Fin s, 1 :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = s := by simp

/-- DISCHARGED: the sampled weight plus its complement is `s`. -/
theorem sampleWeight_compl_add {n s : Nat} (x : Fin n → Bool) (σ : Fin s → Fin n) :
    Mint46.sampleWeight x σ + Mint46.sampleWeight (fun i => !x i) σ = s := by
  unfold Mint46.sampleWeight
  rw [← Finset.sum_add_distrib]
  have hstep : (∑ i : Fin s, ((if x (σ i) then 1 else 0) +
        (if !x (σ i) then 1 else 0))) = ∑ i : Fin s, 1 := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : x (σ i) <;> simp
  rw [hstep]
  simp

/-- DISCHARGED: the complementary sampled weight. -/
theorem sampleWeight_compl {n s : Nat} (x : Fin n → Bool) (σ : Fin s → Fin n) :
    Mint46.sampleWeight (fun i => !x i) σ = s - Mint46.sampleWeight x σ := by
  have h := sampleWeight_compl_add x σ
  omega

/-- DISCHARGED: the Hamming weight plus its complement is `n`. -/
theorem weight_compl_add {n : Nat} (x : Fin n → Bool) :
    Mint43.weight x + Mint43.weight (fun i => !x i) = n := by
  unfold Mint43.weight
  rw [← Finset.sum_add_distrib]
  have hstep : (∑ i : Fin n, ((if x i then 1 else 0) +
        (if !x i then 1 else 0))) = ∑ i : Fin n, 1 := by
    apply Finset.sum_congr rfl
    intro i _
    cases h : x i <;> simp
  rw [hstep]
  simp

/-- DISCHARGED: the complementary Hamming weight. -/
theorem weight_compl {n : Nat} (x : Fin n → Bool) :
    Mint43.weight (fun i => !x i) = n - Mint43.weight x := by
  have h := weight_compl_add x
  omega

/-- DISCHARGED: the complementary sampled mean is `1 − mean`. -/
theorem mean_compl {n s : Nat} (hs : 0 < s) (x : Fin n → Bool) (σ : Fin s → Fin n) :
    ((Mint46.sampleWeight (fun i => !x i) σ : Nat) : ℝ) / (s : ℝ) =
      1 - ((Mint46.sampleWeight x σ : Nat) : ℝ) / (s : ℝ) := by
  rw [sampleWeight_compl]
  have hW : Mint46.sampleWeight x σ ≤ s := sampleWeight_le x σ
  have hsR : ((s : ℝ)) ≠ 0 := by exact_mod_cast hs.ne'
  rw [Nat.cast_sub hW, eq_sub_iff_add_eq, ← add_div, sub_add_cancel, div_self hsR]

/-- DISCHARGED: the complementary true mean is `1 − |x|/n`. -/
theorem weightMean_compl {n : Nat} (hn : 0 < n) (x : Fin n → Bool) :
    ((Mint43.weight (fun i => !x i) : Nat) : ℝ) / (n : ℝ) =
      1 - ((Mint43.weight x : Nat) : ℝ) / (n : ℝ) := by
  rw [weight_compl]
  have hW : Mint43.weight x ≤ n := Mint51.weight_le_n x
  have hnR : ((n : ℝ)) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Nat.cast_sub hW, eq_sub_iff_add_eq, ← add_div, sub_add_cancel, div_self hnR]

/-! ## The upper tail (Mint57's lower tail on the complement) -/

/-- DISCHARGED (the upper sampling tail): the fraction of `σ` whose
    sampled mean is at least `μ + d` is `≤ ε/4`.  Mint57's
    `sampling57_all_n` is the lower tail `≤ μ − d`; applied to the
    complemented input `!x` (whose sampled mean is `1 − mean`, by
    `mean_compl`) it is the upper tail.  Together with
    `sampling57_all_n` this is the two-sided tail the window event
    needs (Mint46's `AW15_SamplingConcentration` is one-sided). -/
theorem sampling_upper65 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
        (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 := by
  classical
  have hn0 : 0 < n := by omega
  have hs : 0 < Mint57.ceilDiv10 n := Mint57.ceilDiv10_pos hn
  have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast hn0) _
  have h := Mint57.sampling57_all_n n hn (fun i => !x i) ε hε0 hε4
  have hsub : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ)) ⊆
      (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight (fun i => !x i) σ : ℝ) /
            ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight (fun i => !x i) : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [mean_compl hs x σ, weightMean_compl hn0 x]
    simp only [windowDev] at hσ
    linarith [hσ]
  have hle : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight (fun i => !x i) σ : ℝ) /
            ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight (fun i => !x i) : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (div_le_div_of_nonneg_right hle hR.le).trans h

/-! ## The two-sided window event -/

/-- DISCHARGED: the coin space `Fin s → Fin n` has cardinality `n^s`
    (the denominator in Mint57's sampling fractions). -/
theorem card_fun_real (n s : Nat) :
    ((Fintype.card (Fin s → Fin n) : Nat) : ℝ) = (n : ℝ) ^ s := by
  have h : Fintype.card (Fin s → Fin n) = n ^ s := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact_mod_cast h

/-- DISCHARGED (the sampled-window event): outside the two-sided
    window (sampled mean more than the deviation from the true mean)
    is a `≤ ε/2` fraction of coins (union of the lower tail
    `sampling57_all_n` and the upper tail `sampling_upper65`).
    This is the window-filter restriction of the AW15 §3 tail:
    the bad coins are exactly the window complement. -/
theorem window_bad65 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => ¬ windowGood n ε x σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 2 := by
  classical
  have hn0 : 0 < n := by omega
  have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast hn0) _
  have hlow := Mint57.sampling57_all_n n hn x ε hε0 hε4
  have hup := sampling_upper65 n hn x ε hε0 hε4
  rw [div_le_iff₀ hR] at hup
  -- bridge: the windowDev low filter equals the dExpr low filter
  have hlowEq : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n - windowDev n ε) =
      (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) := by
    apply Finset.filter_congr
    intro σ _
    simp only [windowDev]
  have hcardLow : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n - windowDev n ε)).card : ℝ) ≤
      (ε / 4) * ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
    rw [hlowEq]
    rw [div_le_iff₀ hR] at hlow
    exact hlow
  have hsub : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => ¬ windowGood n ε x σ) ⊆
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n - windowDev n ε) ∪
      (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    have hσ' : ¬ windowGood n ε x σ := hσ.2
    simp only [windowGood, windowDev] at hσ'
    have hcases : ((Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) ∨
        ((Mint43.weight x : ℝ) / n +
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ)) := by
      by_cases hA : (Mint43.weight x : ℝ) / n -
            (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n <
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ)
      · exact Or.inr (le_of_not_gt (fun hB => hσ' ⟨hA, hB⟩))
      · exact Or.inl (le_of_not_gt hA)
    rcases hcases with h | h
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩)
      simpa only [windowDev] using h
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩)
      simpa only [windowDev] using h
  have hcard : ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => ¬ windowGood n ε x σ)).card ≤
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n - windowDev n ε)).card +
      ((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => ¬ windowGood n ε x σ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
          (Mint43.weight x : ℝ) / n - windowDev n ε)).card : ℝ) +
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) := by
    exact_mod_cast hcard
  rw [div_le_iff₀ hR]
  linarith [hcardR, hcardLow, hup]

/-- DISCHARGED (the window event as a good fraction): the
    window-good coins are `≥ 1 − ε/2` of the sample space. -/
theorem window_good_frac65 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (1 : ℝ) - ε / 2 ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => windowGood n ε x σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
  classical
  have hn0 : 0 < n := by omega
  have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast hn0) _
  have hsplit : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => windowGood n ε x σ)).card : ℝ) +
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => ¬ windowGood n ε x σ)).card : ℝ) =
      (n : ℝ) ^ (Mint57.ceilDiv10 n) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)))
      (p := fun σ => windowGood n ε x σ)
    rw [Finset.card_univ] at h
    have h' : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
          (fun σ => windowGood n ε x σ)).card : ℝ) +
        (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
          (fun σ => ¬ windowGood n ε x σ)).card : ℝ) =
        ((Fintype.card (Fin (Mint57.ceilDiv10 n) → Fin n) : Nat) : ℝ) := by
      exact_mod_cast h
    rw [h', card_fun_real]
  have hbad := window_bad65 n hn x ε hε0 hε4
  rw [div_le_iff₀ hR] at hbad
  rw [le_div_iff₀ hR]
  linarith [hsplit, hbad]

/-- DISCHARGED (the `ε/4`-budget window — the sampling-bad-set form
    Mint63 expects): running the window at `ε/2`, the window-complement
    fraction is `≤ ε/4`. -/
theorem window_bad_quarter65 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => ¬ windowGood n (ε / 2) x σ)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 := by
  have h := window_bad65 n hn x (ε / 2) (by linarith) (by linarith)
  have heq : ε / 2 / 2 = ε / 4 := by ring
  rwa [heq] at h

/-! ## Per-bit geometric tail composition (Mint46 §3.1, threaded) -/

/-- DISCHARGED: union bound on any Fintype coin space (Mint59's
    `union_bound59`, generalized off `Fin Rr`). -/
theorem union_bound_gen65 {α : Type*} [Fintype α] [DecidableEq α] (P Q : α → Prop)
    [DecidablePred P] [DecidablePred Q] :
    (Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card ≤
      (Finset.univ.filter (fun r => ¬P r)).card +
        (Finset.univ.filter (fun r => ¬Q r)).card := by
  calc (Finset.univ.filter (fun r => ¬(P r ∧ Q r))).card
      ≤ ((Finset.univ.filter (fun r => ¬P r)) ∪
          (Finset.univ.filter (fun r => ¬Q r))).card := by
        apply Finset.card_le_card
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hPr : P r
        · exact Or.inr (fun hQr => hr ⟨hPr, hQr⟩)
        · exact Or.inl hPr
    _ ≤ (Finset.univ.filter (fun r => ¬P r)).card +
          (Finset.univ.filter (fun r => ¬Q r)).card :=
        Finset.card_union_le _ _

/-- DISCHARGED (the per-bit error tail, finite form): on any Fintype
    coin space, per-layer bad fractions `≤ (1/4)^i·δ` compose over
    the first `k` layers — the conjunction of the layer-good events
    fails on at most the geometric sum `∑_{i<k} (1/4)^i·δ`.  This is
    the AW15 §3.1 tail, threaded per-bit (Mint46's
    `geom_series_bound` feeds the sum).  Boundedness of the
    conjunction over `i < k` is the layer-bounded form; decidability
    comes from `Nat.decidableBallLT`. -/
theorem layer_bad_gen65 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {k : Nat} (δ : ℝ)
    (Q : Nat → α → Prop) [∀ i, DecidablePred (Q i)]
    (hQ : ∀ i, i < k →
      (((Finset.univ.filter (fun r => ¬ Q i r)).card : ℝ) / (Fintype.card α : ℝ)) ≤
        (1 / 4 : ℝ) ^ i * δ) :
    (((Finset.univ.filter (fun r => ¬ (∀ i, i < k → Q i r))).card : ℝ) /
      (Fintype.card α : ℝ)) ≤
      ∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ := by
  classical
  have hR : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  induction k with
  | zero =>
    rw [Finset.sum_range_zero, div_le_iff₀ hR, zero_mul]
    refine le_of_eq ?_
    rw [Nat.cast_eq_zero, Finset.card_eq_zero]
    refine Finset.eq_empty_of_forall_notMem fun r hr => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact hr (fun i hi => absurd hi (Nat.not_lt_zero i))
  | succ k ih =>
    have hIH := ih (fun i hi => hQ i (by omega))
    have hset : (Finset.univ.filter (fun r => ¬ (∀ i, i < k + 1 → Q i r))) =
        Finset.univ.filter (fun r => ¬ ((∀ i, i < k → Q i r) ∧ Q k r)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h hcon
        apply h
        intro i hi
        have hcases : i < k ∨ i = k := by omega
        rcases hcases with h1 | h1
        · exact hcon.1 i h1
        · subst h1; exact hcon.2
      · intro h hall
        exact h ⟨fun i hi => hall i (by omega), hall k (by omega)⟩
    have hcard : (Finset.univ.filter (fun r => ¬ (∀ i, i < k + 1 → Q i r))).card ≤
        (Finset.univ.filter (fun r => ¬ (∀ i, i < k → Q i r))).card +
          (Finset.univ.filter (fun r => ¬ Q k r)).card := by
      rw [hset]
      exact union_bound_gen65 _ _
    have hcardR : (((Finset.univ.filter
        (fun r => ¬ (∀ i, i < k + 1 → Q i r))).card : ℝ)) ≤
        (((Finset.univ.filter (fun r => ¬ (∀ i, i < k → Q i r))).card : ℝ)) +
        (((Finset.univ.filter (fun r => ¬ Q k r)).card : ℝ)) := by
      exact_mod_cast hcard
    have hQk := hQ k (by omega)
    rw [div_le_iff₀ hR] at hIH hQk
    rw [Finset.sum_range_succ, div_le_iff₀ hR]
    have hdist : (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ + (1 / 4 : ℝ) ^ k * δ) *
        (Fintype.card α : ℝ) =
        (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ) * (Fintype.card α : ℝ) +
          ((1 / 4 : ℝ) ^ k * δ) * (Fintype.card α : ℝ) := by ring
    rw [hdist]
    linarith [hcardR, hIH, hQk]

/-- DISCHARGED (the per-bit tail, infinite bound): the layer bad
    fraction is `≤ (4/3)·δ` — Mint46's `geom_series_bound` applied
    to the finite composition above. -/
theorem layer_tail_gen65 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {k : Nat} (δ : ℝ)
    (hδ : 0 ≤ δ) (Q : Nat → α → Prop) [∀ i, DecidablePred (Q i)]
    (hQ : ∀ i, i < k →
      (((Finset.univ.filter (fun r => ¬ Q i r)).card : ℝ) / (Fintype.card α : ℝ)) ≤
        (1 / 4 : ℝ) ^ i * δ) :
    (((Finset.univ.filter (fun r => ¬ (∀ i, i < k → Q i r))).card : ℝ) /
      (Fintype.card α : ℝ)) ≤ (4 / 3) * δ :=
  (layer_bad_gen65 δ Q hQ).trans (Mint46.geom_series_bound δ hδ k)

/-- DISCHARGED (the per-bit tail absorbed): the layer bad fraction
    is `< ε` when `2δ ≤ ε` — Mint46's `symmetric_tail_absorb`. -/
theorem layer_tail_lt65 {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {k : Nat} {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ ε)
    (Q : Nat → α → Prop) [∀ i, DecidablePred (Q i)]
    (hQ : ∀ i, i < k →
      (((Finset.univ.filter (fun r => ¬ Q i r)).card : ℝ) / (Fintype.card α : ℝ)) ≤
        (1 / 4 : ℝ) ^ i * δ) :
    (((Finset.univ.filter (fun r => ¬ (∀ i, i < k → Q i r))).card : ℝ) /
      (Fintype.card α : ℝ)) < ε :=
  (layer_bad_gen65 δ Q hQ).trans_lt (Mint46.symmetric_tail_absorb hε hδ h2δ k)

/-- DISCHARGED (the window + layers per-bit composition): the joint
    good fraction — sampled window AND all layer-good events — is
    `≥ 1 − ε` when the window bad fraction is `≤ ε/4` (discharged
    above, `window_bad_quarter65`) and the layers carry the
    `(4/3)·δ ≤ 3ε/4` tail budget.  This is the per-bit error
    composition Mint46 §3.1's geometric series feeds. -/
theorem window_layers65 (n : Nat) (hn : 10 ≤ n) (x : Fin n → Bool) (ε δ : ℝ)
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) (hδ : 0 ≤ δ)
    (hjoint : ε / 4 + (4 / 3) * δ ≤ ε)
    (Q : Nat → (Fin (Mint57.ceilDiv10 n) → Fin n) → Prop) [∀ i, DecidablePred (Q i)]
    (k : Nat)
    (hQ : ∀ i, i < k →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun r => ¬ Q i r)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ (1 / 4 : ℝ) ^ i * δ) :
    (1 : ℝ) - ε ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ))).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
  have : Nonempty (Fin (Mint57.ceilDiv10 n) → Fin n) :=
    ⟨fun _ => ⟨0, by omega⟩⟩
  have hcardEq : ((Fintype.card (Fin (Mint57.ceilDiv10 n) → Fin n) : Nat) : ℝ) =
      (n : ℝ) ^ (Mint57.ceilDiv10 n) := card_fun_real n _
  have hp : (((Finset.univ.filter (fun σ => ¬ windowGood n (ε / 2) x σ)).card : ℝ) /
      (Fintype.card (Fin (Mint57.ceilDiv10 n) → Fin n) : ℝ)) ≤ ε / 4 := by
    have h := window_bad_quarter65 n hn x ε hε0 hε4
    rwa [← hcardEq] at h
  have hQ' : ∀ i, i < k →
      (((Finset.univ.filter (fun r => ¬ Q i r)).card : ℝ) /
        (Fintype.card (Fin (Mint57.ceilDiv10 n) → Fin n) : ℝ)) ≤ (1 / 4 : ℝ) ^ i * δ := by
    intro i hi
    have h := hQ i hi
    rwa [← hcardEq] at h
  have hq := layer_tail_gen65 (α := (Fin (Mint57.ceilDiv10 n) → Fin n)) δ hδ Q hQ'
  have hcard : (Finset.univ.filter
        (fun σ => ¬ (windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ)))).card ≤
      (Finset.univ.filter (fun σ => ¬ windowGood n (ε / 2) x σ)).card +
        (Finset.univ.filter (fun σ => ¬ (∀ i, i < k → Q i σ))).card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hW : windowGood n (ε / 2) x σ
    · exact Or.inr ⟨Finset.mem_univ σ, fun hC => hσ.2 ⟨hW, hC⟩⟩
    · exact Or.inl ⟨Finset.mem_univ σ, hW⟩
  have hcardR : (((Finset.univ.filter
        (fun σ => ¬ (windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ)))).card : ℝ)) ≤
      (((Finset.univ.filter (fun σ => ¬ windowGood n (ε / 2) x σ)).card : ℝ)) +
      (((Finset.univ.filter (fun σ => ¬ (∀ i, i < k → Q i σ))).card : ℝ)) := by
    exact_mod_cast hcard
  have hsplitR : (((Finset.univ.filter
        (fun σ => windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ))).card : ℝ)) +
      (((Finset.univ.filter
        (fun σ => ¬ (windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ)))).card : ℝ)) =
      (n : ℝ) ^ (Mint57.ceilDiv10 n) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)))
      (p := fun σ => windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ))
    rw [Finset.card_univ] at h
    have h' : (((Finset.univ.filter
          (fun σ => windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ))).card : ℝ)) +
        (((Finset.univ.filter
          (fun σ => ¬ (windowGood n (ε / 2) x σ ∧ (∀ i, i < k → Q i σ)))).card : ℝ)) =
        ((Fintype.card (Fin (Mint57.ceilDiv10 n) → Fin n) : Nat) : ℝ) := by
      exact_mod_cast h
    rw [h', card_fun_real n _]
  have hple : (((Finset.univ.filter (fun σ => ¬ windowGood n (ε / 2) x σ)).card : ℝ)) ≤
      (ε / 4) * ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
    have h := window_bad_quarter65 n hn x ε hε0 hε4
    have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
      pow_pos (by exact_mod_cast (by omega : 0 < n)) _
    rwa [div_le_iff₀ hR] at h
  have hqle : (((Finset.univ.filter (fun σ => ¬ (∀ i, i < k → Q i σ))).card : ℝ)) ≤
      ((4 / 3) * δ) * ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
    have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
      pow_pos (by exact_mod_cast (by omega : 0 < n)) _
    rw [hcardEq] at hq
    rwa [div_le_iff₀ hR] at hq
  have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast (by omega : 0 < n)) _
  rw [le_div_iff₀ hR]
  nlinarith [hsplitR, hcardR, hple, hqle, hjoint, hδ]

/-! ## The named minimal remaining step -/

/-- NAMED FIELD `WindowPointwiseLink65` (NOT discharged — the
    window-filter restriction of the AW15 §3 tail): on the
    window-good coins, the composed gate (sampled subvector + NEAR
    selector + interpolator) computes `thrBit j x` pointwise.  The
    sampled-window bad fraction is discharged (`window_bad_quarter65`);
    the selector/degree/interpolation panel is discharged
    (Mint63/Mint59/Mint48); this pointwise identification of the
    sampled weight inside the window with the threshold bit is the
    single remaining analytic step. -/
def WindowPointwiseLink65 : Prop :=
  ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
    ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
      ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
        (D : Nat),
        (∀ r j, (P r j).DegreeBound D) ∧
        ∀ (σ : Fin (Mint57.ceilDiv10 n) → Fin n), windowGood n ε x σ →
          (P σ j).eval (oneHotVec x) = Mint43.thrBit j x

/-- DISCHARGED (wiring): the named pointwise link + the discharged
    window event give the one-step `≥ 1 − ε` good fraction per bit
    on the sampled coin space (the pointwise-correct coins contain
    the window-good coins; the window-good fraction is `≥ 1 − ε/2`). -/
theorem window_gives_good65 (h : WindowPointwiseLink65)
    (n : Nat) (ε : ℝ) (hn : 10 ≤ n) (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (j : Nat) (hj : j ≤ n) (x : Fin n → Bool) :
    ∃ (P : (Fin (Mint57.ceilDiv10 n) → Fin n) → Nat → PolyF2Gate (Fin n × Fin 2))
      (D : Nat),
      (∀ r j, (P r j).DegreeBound D) ∧
      (1 : ℝ) - ε ≤
        (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
          (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
          ((n : ℝ) ^ (Mint57.ceilDiv10 n)) := by
  classical
  obtain ⟨P, D, hdeg, hlink⟩ := h n ε hn hε0 hε4 j hj x
  refine ⟨P, D, hdeg, ?_⟩
  have hn0 : 0 < n := by omega
  have hR : (0 : ℝ) < (n : ℝ) ^ (Mint57.ceilDiv10 n) :=
    pow_pos (by exact_mod_cast hn0) _
  have hsub : (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => windowGood n ε x σ) ⊆
      (Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hlink σ hσ
  have hcard : (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => windowGood n ε x σ)).card : ℝ) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hfrac : ((((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => windowGood n ε x σ)).card : ℝ)) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (P σ j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) :=
    div_le_div_of_nonneg_right hcard hR.le
  have hwg := window_good_frac65 n hn x ε hε0 hε4
  linarith [hfrac, hwg, hε0]

/-- Verdict record for Mint65 (content-carrying): the upper sampling
    tail, the `ε/4`-budget window event, and the per-bit geometric
    layer tail are discharged independently of the named pointwise
    link `WindowPointwiseLink65`. -/
theorem mint65_verdict :
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => (Mint43.weight x : ℝ) / n + windowDev n ε ≤
          (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ))).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) ∧
    (∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ), 0 < ε → ε < 1 / 4 →
      (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
        (fun σ => ¬ windowGood n (ε / 2) x σ)).card : ℝ) /
        ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4) ∧
    (∀ (δ : ℝ), 0 ≤ δ → ∀ {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {k : Nat}
      (Q : Nat → α → Prop) [∀ i, DecidablePred (Q i)],
      (∀ i, i < k →
        (((Finset.univ.filter (fun r => ¬ Q i r)).card : ℝ) /
          (Fintype.card α : ℝ)) ≤ (1 / 4 : ℝ) ^ i * δ) →
      (((Finset.univ.filter (fun r => ¬ (∀ i, i < k → Q i r))).card : ℝ) /
        (Fintype.card α : ℝ)) ≤ (4 / 3) * δ) :=
  ⟨fun n hn x ε hε0 hε4 => sampling_upper65 n hn x ε hε0 hε4,
   fun n hn x ε hε0 hε4 => window_bad_quarter65 n hn x ε hε0 hε4,
   fun δ hδ _ _ _ _ _ Q _ hQ => layer_tail_gen65 δ hδ Q hQ⟩

#print axioms sampleWeight_compl_add
#print axioms sampling_upper65
#print axioms window_bad65
#print axioms window_good_frac65
#print axioms window_bad_quarter65
#print axioms layer_bad_gen65
#print axioms layer_tail_gen65
#print axioms window_layers65
#print axioms window_gives_good65
#print axioms mint65_verdict

end Mint65

end FrontierB3bMint
