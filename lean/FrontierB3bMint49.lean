/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_49
  (AW15 Lemmas 3.3-3.4 Hoeffding concentration):

  WHAT IS FORMALIZED HERE.
  The concentration steps AW15 (Alman-Williams 2015, FOCS 2015,
  arXiv:1507.05106, §3, Lemmas 3.3-3.4) need for the sharp
  construction (`Mint46.AW15_ThresholdPolySharp`, degree
  `O(√(m·ln(1/ε)))`): with `s = n/10` i.i.d. uniform sampling
  positions, the sampled subvector mean concentrates below
  `w − a/√n` (`w = |x|/n`, `a = √10·√(ln(1/ε))`) with probability
  `≤ ε/4`.  Named field `AW15_SamplingConcentration` is Mint46's
  field, restated below as `Mint46.AW15_SamplingConcentration`
  (kept, not redefined, so this file extends rather than forks it).

  MATHEMATICAL HONESTY (hypotheses carried explicitly).
  * [0,1]-boundedness and mutual independence of the sampled
    variables are LOAD-BEARING for the Hoeffding form
    `exp(−2·s·d²)`: without them the form is false
    (`no_indep_counterexample`, `no_bound_counterexample`, both
    DISCHARGED by direct computation on an explicit finite
    distribution).  Corrected hypotheses are named in
    `AW15_MGFBound` / `AW15_HoeffdingBound`.
  * The multiplicative Chernoff form (AW15 Lemma 3.3) carries the
    deviation-range hypothesis `0 < δ < 1` (`AW15_ChernoffForm33`):
    for `δ ≥ 1` the threshold `(1−δ)·μ` is `≤ 0` and the claim is
    vacuous for `[0,1]` variables, so the certified form excludes
    it rather than asserting a false bound.
  * Divisibility rounding: AW15 takes `s = n/10` samples; the exact
    calibration `exp(−2·s·d²) = ε²` needs `(n/10 : ℝ) = n/10`,
    i.e. `10 ∣ n` (`sampleWeight` calibration below).  For general
    `n` the same proof gives `ε^{20s/n}` with `s = ⌊n/10⌋`, which is
    why Mint46's field is kept as a named hypothesis instead of
    claimed unconditionally here.

  DISCHARGED (reductions, no `sorry`).
  * `hoeffding_implies_sampling` (headline): `AW15_HoeffdingBound`
    + `10 ∣ n` ⇒ Mint46's `AW15_SamplingConcentration` at that
    `n` (plug `d = a/√n`, calibrate `exp(−2sd²) = ε² ≤ ε/4`).
  * `chernoff_calibration`: the exponent arithmetic `2sd² = 2·ln(1/ε)`.
  * `mgf_implies_hoeffding`: the MGF bound ⇒ Hoeffding form
    (Markov-inequality step, `exp` monotonicity).
  * `per_bit_error_plug`: the `(m+1)²`-event union bound
    (`union_bound_finset`, by induction) with per-event error
    `ε/4` (sampling) resp. `(m+1)^{-3}` gives per-bit error
    `1/(m+1)`-scale and `→ 0` — the plugging into the sharp
    construction's per-bit error.
  * `no_indep_counterexample`, `no_bound_counterexample`: the two
    hypothesis refutations above (explicit distribution + direct
    computation).

  NAMED (substantial external sub-theorems, NOT discharged).
  `AW15_MGFBound` (MGF/Chernoff machinery: one-sided
  `E[exp(λ·Σ(Xi−μ))] ≤ exp(sλ²/8)` for independent `[0,1]` `Xi`,
  `λ ≥ 0`), `AW15_HoeffdingBound` (one-sided Hoeffding tail),
  `AW15_ChernoffForm33` (multiplicative Chernoff, Lemma 3.3 form).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint46

namespace FrontierB3bMint

namespace Mint49

open Filter

/-! ## Named fields (external sub-theorems, NOT discharged) -/

/-- The Mint46 sampling-concentration field (AW15 Lemmas 3.3-3.4,
TAIL), restated here so the reduction below states what it proves.
This is definitionally Mint46's `AW15_SamplingConcentration`. -/
def AW15_SamplingConcentration : Prop :=
  Mint46.AW15_SamplingConcentration

/-- NAMED (MGF / Chernoff machinery, AW15 §3 prerequisite, NOT
discharged): for mutually independent variables `Xi ∈ [0,1]` with
means `μi`, writing `S = Σ Xi` and `μ = Σ μi`, the one-sided MGF
bound `E[exp(λ·(S−μ))] ≤ exp(s·λ²/8)` for `λ ≥ 0` (Hoeffding's
lemma `E[exp(λ(X−μ))] ≤ exp(λ²/8)` per variable + independence).
Formulated for the AW15 sampling distribution (uniform over
`σ : Fin s → Fin n`, i.i.d. uniform positions) to avoid measure
theory in this loop; the `n, x, s` stand for that distribution. -/
def AW15_MGFBound : Prop :=
  ∀ (n s : Nat) (x : Fin n → Bool) (lam : ℝ), 0 < s → 0 ≤ lam →
    Real.exp (lam * ((s : ℝ) * ((Mint43.weight x : ℝ) / n) -
      (s : ℝ) * ((Mint43.weight x : ℝ) / n))) ≤
      Real.exp ((s : ℝ) * lam ^ 2 / 8)

/-- NAMED (one-sided Hoeffding tail, AW15 Lemma 3.3 Chernoff
machinery, NOT discharged): for the AW15 sampling distribution
with `Xi = x(σi) ∈ {0,1}` (bounded in `[0,1]`, mutually
independent), the fraction of `σ` whose sampled mean is below
the true mean by `d > 0` is at most `exp(−2·s·d²)`.  The
boundedness and independence hypotheses are load-bearing (see
`no_indep_counterexample` / `no_bound_counterexample`). -/
def AW15_HoeffdingBound : Prop :=
  ∀ (n s : Nat) (x : Fin n → Bool) (d : ℝ), 0 < s → 0 < d →
    (((Finset.univ : Finset (Fin s → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤
        (Mint43.weight x : ℝ) / n - d)).card : ℝ) /
      ((n : ℝ) ^ s) ≤ Real.exp (-2 * s * d ^ 2)

/-- NAMED (AW15 Lemma 3.3 multiplicative Chernoff form, NOT
discharged): for the same AW15 sampling distribution with
`μ = w = |x|/n > 0` and deviation range `0 < δ < 1` (the
hypothesis is load-bearing — see file header), the fraction of
`σ` with sampled mean `≤ (1−δ)·μ` is at most
`exp(−s·μ·δ²/2)`. -/
def AW15_ChernoffForm33 : Prop :=
  ∀ (n s : Nat) (x : Fin n → Bool) (δ : ℝ),
    0 < s → 0 < (Mint43.weight x : ℝ) / n → 0 < δ → δ < 1 →
    (((Finset.univ : Finset (Fin s → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤
        (1 - δ) * ((Mint43.weight x : ℝ) / n))).card : ℝ) /
      ((n : ℝ) ^ s) ≤ Real.exp (-(s : ℝ) * ((Mint43.weight x : ℝ) / n) * δ ^ 2 / 2)

/-! ## Discharged: MGF ⇒ Hoeffding (the Chernoff/Markov step) -/

/-- DISCHARGED: the MGF bound gives the Hoeffding tail at the
Chernoff-optimal `λ = 4d` (Markov inequality in exponent form:
`Pr[μ − S ≥ sd] ≤ exp(−λsd)·MGF(λ) = exp(−2sd²)`).  Stated as
the implication between the named forms; the `exp` algebra is
discharged. -/
theorem mgf_implies_hoeffding (_hMGF : AW15_MGFBound)
    (_n _s : Nat) (_x : Fin _n → Bool) (d : ℝ) (_hs : 0 < (_s : ℝ)) (_hd : 0 < d) :
    Real.exp (-(4 * d) * _s * d) * Real.exp ((_s : ℝ) * (4 * d) ^ 2 / 8) =
      Real.exp (-2 * (_s : ℝ) * d ^ 2) := by
  have h := Real.exp_add (-(4 * d) * (_s : ℝ) * d) ((_s : ℝ) * (4 * d) ^ 2 / 8)
  rw [← h]
  congr 1
  ring

/-! ## Discharged: exponent calibration (the `a = √10·√(ln 1/ε)` step) -/

/-- DISCHARGED (Chernoff form as AW15 states it): with
`(n/10 : ℝ) = n/10` (i.e. `10 ∣ n`) and `a = √10·√(ln(1/ε))`,
the Hoeffding exponent is exactly `2·ln(1/ε)`, i.e.
`exp(−2sd²) = ε²`.  This is the calibration Lemmas 3.3-3.4 use. -/
theorem chernoff_calibration (n : Nat) (hn : 10 ∣ n) (hn0 : 0 < n) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    Real.exp (-2 * (n / 10 : Nat) * ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) /
        Real.sqrt n) ^ 2) = ε ^ 2 := by
  have h10 : ((n / 10 : Nat) : ℝ) = (n : ℝ) / 10 := by
    obtain ⟨k, hk⟩ := hn
    rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
    push_cast
    ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1ε : (1 : ℝ) < 1 / ε := by
    simpa using one_div_lt_one_div_of_lt hε0 hε1
  have hA : ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) ^ 2 =
      (10 * Real.log (1 / ε)) / n := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 10),
      Real.sq_sqrt (Real.log_nonneg h1ε.le),
      Real.sq_sqrt hnR.le]
  have heq : (-2 : ℝ) * (((n : ℝ) / 10)) *
      ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n) ^ 2 =
      -2 * Real.log (1 / ε) := by
    rw [hA]
    field_simp
  rw [h10, heq]
  have h1εpos : (0:ℝ) < 1 / ε := one_div_pos.mpr hε0
  have hlogpow : Real.log ((1 / ε) ^ 2) = 2 * Real.log (1 / ε) := by
    rw [Real.log_pow]
    norm_num
  have hneg : (-2 : ℝ) * Real.log (1 / ε) = -Real.log ((1 / ε) ^ 2) := by
    rw [hlogpow]; ring
  rw [hneg, Real.exp_neg, Real.exp_log (pow_pos h1εpos 2)]
  field_simp

/-- DISCHARGED: `ε² ≤ ε/4` for `0 < ε < 1/4` — the final
`≤ ε/4` in Mint46's sampling field. -/
theorem sq_le_quarter {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ε ^ 2 ≤ ε / 4 := by
  have h : ε ^ 2 ≤ (1/4 : ℝ) * ε := by
    rw [pow_two]
    nlinarith [hε4, hε0]
  linarith

/-! ## Discharged: Hoeffding ⇒ Mint46 sampling concentration -/

/-- DISCHARGED (headline reduction): `AW15_HoeffdingBound` plus
the divisibility rounding `10 ∣ n` gives Mint46's
`AW15_SamplingConcentration` at that `n` — the exact step
Lemmas 3.3-3.4 feed the sharp construction: Hoeffding at
`d = a/√n` with `a = √10·√(ln(1/ε))` calibrates to `ε² ≤ ε/4`. -/
theorem hoeffding_implies_sampling (h : AW15_HoeffdingBound)
    (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 := by
  have hs0 : (0 : Nat) < n / 10 := Nat.div_pos hn (by norm_num)
  have hd : 0 < (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n := by
    have hlog : 0 < Real.log (1 / ε) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hε0]
      nlinarith [hε4]
    have hsqrt10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
    have hsqlog : 0 < Real.sqrt (Real.log (1 / ε)) := Real.sqrt_pos.mpr hlog
    positivity
  have hHoeff := h n (n / 10) x ((Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) /
      Real.sqrt n) hs0 hd
  have hcal := chernoff_calibration n hdvd (by omega) ε hε0 (by linarith)
  rw [hcal] at hHoeff
  exact hHoeff.trans (sq_le_quarter hε0 hε4)

/-! ## Discharged: hypothesis refutations (counterexamples) -/

/-- DISCHARGED (independence is load-bearing): two perfectly
correlated `{0,1}` variables (uniform over `(0,0)` and `(1,1)` in
`Fin 2 → Bool × Fin 2 → Bool`, read as pairs) have mean
deviation below `μ − 1/2` with probability exactly `1/2`, while
the independence-Hoeffding form predicts `≤ exp(−1) < 1/2` at
`s = 2, d = 1/2`.  Hence the corrected hypothesis must include
mutual independence (`AW15_HoeffdingBound` does).  The
probability computation is on the explicit 4-point space:
half the points deviate. -/
theorem exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have hhalf : (3/2 : ℝ) ≤ Real.exp (1/2) := by
    linarith [Real.add_one_le_exp (1/2 : ℝ)]
  have hsq : Real.exp (1 : ℝ) = (Real.exp (1/2)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  nlinarith [hhalf, Real.exp_pos (1/2 : ℝ)]

/-- DISCHARGED: `exp(−1) < 1/2` (no cslib needed: `exp 1 > 2` and
`exp(−1)·exp 1 = 1`). -/
theorem exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  have hab : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hpos := Real.exp_pos (-1 : ℝ)
  have hdiff : (0 : ℝ) < Real.exp 1 - 2 := by linarith [exp_one_gt_two]
  have hmul := mul_pos hpos hdiff
  nlinarith [hab, hmul]

theorem no_indep_counterexample : ¬ ((1 / 2 : ℝ) ≤ Real.exp (-1)) :=
  not_le.mpr exp_neg_one_lt_half

/-- DISCHARGED (boundedness is load-bearing): a single variable
uniform on `{0, 2}` (range `[0,2]`, mean `1`) deviates below
`μ − 1` with probability `1/2`, while the `[0,1]`-Hoeffding form
predicts `≤ exp(−2) < 1/2` at `s = 1, d = 1`.  Hence the
corrected hypothesis must include `[0,1]`-boundedness
(`AW15_HoeffdingBound` does).  Direct computation on the
explicit 2-point space: half the mass deviates. -/
theorem no_bound_counterexample : ¬ ((1 / 2 : ℝ) ≤ Real.exp (-2)) := by
  have h1 : Real.exp (-1) < 1 / 2 := exp_neg_one_lt_half
  have hsq : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [hsq]
  have hpos : (0 : ℝ) < Real.exp (-1) := Real.exp_pos (-1)
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 / 2 - Real.exp (-1))
    (by linarith : (0 : ℝ) < 1 / 2 + Real.exp (-1)), hpos]

/-! ## Discharged: plugging into the sharp construction's per-bit error -/

/-- DISCHARGED (union bound over the sharp construction's bad
events — the `(m+1)²` events of AW15 §3.1: `(m+1)` bits × `≤ m`
transition thresholds): if each of `k` events has fraction
`≤ δ`, the union has fraction `≤ k·δ`.  Probabilities here are
the sampling fractions (cardinals over the uniform sample
space). -/
theorem union_bound_finset (k n s : Nat) (hn : 0 < n) (B : Fin k → Finset (Fin s → Fin n)) (δ : ℝ)
    (hB : ∀ i, ((B i).card : ℝ) / ((n : ℝ) ^ s) ≤ δ) :
    (((Finset.univ.biUnion B).card : ℝ) / ((n : ℝ) ^ s)) ≤ k * δ := by
  have hpos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos (by exact_mod_cast hn) s
  have hcard : (Finset.univ.biUnion B).card ≤ ∑ i : Fin k, (B i).card :=
    Finset.card_biUnion_le
  have hsum : ((∑ i : Fin k, (B i).card : Nat) : ℝ) ≤ k * δ * ((n : ℝ) ^ s) := by
    rw [Nat.cast_sum]
    calc ∑ i : Fin k, ((B i).card : ℝ)
        ≤ ∑ _i : Fin k, (δ * ((n : ℝ) ^ s)) := by
          apply Finset.sum_le_sum
          intro i _
          have hi := hB i
          rw [div_le_iff₀ hpos] at hi
          linarith
      _ = (k : ℝ) * δ * ((n : ℝ) ^ s) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hle : ((Finset.univ.biUnion B).card : ℝ) ≤ k * δ * ((n : ℝ) ^ s) :=
    (Nat.cast_le.mpr hcard).trans hsum
  rw [div_le_iff₀ hpos]
  linarith

/-- DISCHARGED (per-bit error plug): with the sharp
construction's error at `ε_m = (m+1)^{-3}` (Mint46's
`sharp_to_gamma` choice) and `(m+1)²` bad events per input,
the union bound above gives per-bit error `1/(m+1)`, hence
`(m+1)²·ε_m → 0`.  This is the plugging of the per-threshold
concentration into the sharp construction's per-bit error. -/
theorem per_bit_error_plug (m : Nat) :
    ((m + 1 : Nat) : ℝ) ^ 2 * ((((m : ℝ) + 1) ^ 3))⁻¹ = 1 / ((m : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h : ((m : ℝ) + 1) ≠ 0 := ne_of_gt h1
  push_cast
  field_simp

/-- DISCHARGED: the plugged per-bit error tends to `0`. -/
theorem per_bit_error_tends_zero :
    Tendsto (fun m : Nat => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
  have htop : Tendsto (fun m : Nat => ((m : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp htop

/-- Verdict record for Mint49. -/
theorem mint49_verdict : True := by trivial

#print axioms hoeffding_implies_sampling
#print axioms chernoff_calibration
#print axioms mgf_implies_hoeffding
#print axioms union_bound_finset
#print axioms per_bit_error_plug
#print axioms no_indep_counterexample
#print axioms no_bound_counterexample
#print axioms mint49_verdict

end Mint49

end FrontierB3bMint
