/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_52
  (Hoeffding's lemma for Bernoulli variables — Mint51's sole named input):

  WHAT IS FORMALIZED HERE.
  Mint51 named `AW15_BernoulliMGF` (Hoeffding's lemma for one
  `[0,1]`/Bernoulli variable) as the single analytic input to the
  sampling chain, and discharged everything around it
  (`mgf_sum_eq_prod`, `mgf_bound_of_bernoulli`, `markov_chernoff`,
  `sampling_of_mgf51`).  This mint discharges that input itself, as
  a corollary of Mathlib's Hoeffding lemma for bounded random
  variables (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`),
  applied to the Bernoulli law on `Bool` with mean `μ ∈ [0,1]`:

  1. `AW15_BernoulliMGF52` — the exact Mint51 form:
     `(1−μ)·exp(−λμ) + μ·exp(λ(1−μ)) ≤ exp(λ²/8)` for every real
     `λ` and `μ ∈ [0,1]` (disproved pointwise without averaging,
     per Mint51's `no_pointwise_hoeffding`).
  2. Secondary named fields, included because free:
     `AW15_BernsteinMGF52` (the sharper `≤ exp(μ(e^λ−1−λ))` for
     `λ ≥ 0`, via `1+x ≤ e^x` — the sub-lemma that closes
     Mint51's small-mean Chernoff regime) and
     `AW15_DecouplingInequality52` (via Bernoulli twice + the
     finite double-sum factorization + `1/4 ≤ 1/2` in the exponent).
  3. Headline bridges: `Mint51.AW15_BernoulliMGF` ⇒
     `Mint51.AW15_MGFBound51` (Mint51's `mgf_bound_of_bernoulli`)
     ⇒ Mint46's `AW15_SamplingConcentration` (Mint51's
     `sampling_of_mgf51`, under `10 ∣ n`).

  METHOD (no second-derivative computation here — the calculus is
  inside Mathlib's booked lemma).
  Mathlib's `hasSubgaussianMGF_of_mem_Icc` is Hoeffding's lemma for
  probability measures: a variable in `[a,b]` a.s. has
  `HasSubgaussianMGF (X − E X) ((‖b−a‖₊/2)²)`, i.e.
  `E[exp(t(X−EX))] ≤ exp(((b−a)/2)²·t²/2)`.  Applied to the
  Bernoulli variable `X = 1_{true}` in `[0,1]` it gives exactly the
  `t²/8` bound (range length `1`).  The only new work is the
  explicit Bernoulli law on `Bool`, its mean, and the finite
  two-point MGF computation — all discharged below.

  No P=NP / P!=NP claim.  No cslib-frontier imports.
-/
import FrontierB3bMint51
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions

namespace FrontierB3bMint

namespace Mint52

open Filter
open MeasureTheory
open ProbabilityTheory
open scoped NNReal ENNReal

/-! ## The Bernoulli law on `Bool` (explicit, finite) -/

/-- The Bernoulli(`μ`) law on `Bool`, as an explicit PMF:
  `μ` at `true`, `1−μ` at `false` (`0 ≤ μ ≤ 1`). -/
noncomputable def bernPMF (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => ENNReal.ofReal (if b then μ else 1 - μ))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hμ0 (sub_nonneg.mpr hμ1)]
      norm_num)

/-- The Bernoulli variable: `1` at `true`, `0` at `false`. -/
noncomputable def bernX : Bool → ℝ := fun b => if b then (1 : ℝ) else 0

-- `IsProbabilityMeasure (bernPMF ..).toMeasure` is the Mathlib
-- instance `PMF.toMeasure.isProbabilityMeasure` (no local instance needed).

/-- The Bernoulli law puts mass `μ` on `true`. -/
theorem bernPMF_true_toReal (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ((bernPMF μ hμ0 hμ1) true).toReal = μ := by
  simp [bernPMF, ENNReal.toReal_ofReal hμ0]

/-- The Bernoulli law puts mass `1−μ` on `false`. -/
theorem bernPMF_false_toReal (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ((bernPMF μ hμ0 hμ1) false).toReal = 1 - μ := by
  simp [bernPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hμ1)]

/-- DISCHARGED: the mean of `bernX` under the Bernoulli(`μ`) law is
  `μ` (two-point finite sum). -/
theorem bernIntegral (μ : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∫ b : Bool, bernX b ∂(bernPMF μ hμ0 hμ1).toMeasure = μ := by
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [Fintype.sum_bool, MeasureTheory.Measure.real_def, smul_eq_mul]
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    bernPMF_true_toReal μ hμ0 hμ1, bernPMF_false_toReal μ hμ0 hμ1]
  simp [bernX]

/-- DISCHARGED: the Bernoulli MGF (finite two-point sum) is
  `(1−μ)·exp(−λμ) + μ·exp(λ(1−μ))`.  The variable is the centred
  `bernX − E[bernX] = bernX − μ`. -/
theorem bernMGF (μ lam : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ProbabilityTheory.mgf (fun b => bernX b - μ) (bernPMF μ hμ0 hμ1).toMeasure lam =
      (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) := by
  unfold ProbabilityTheory.mgf
  rw [MeasureTheory.integral_fintype MeasureTheory.Integrable.of_finite]
  simp only [Fintype.sum_bool, MeasureTheory.Measure.real_def, smul_eq_mul]
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete,
    bernPMF_true_toReal μ hμ0 hμ1, bernPMF_false_toReal μ hμ0 hμ1]
  simp [bernX]
  ring

/-! ## Hoeffding's lemma for Bernoulli variables (Mint51's field) -/

/-- DISCHARGED (Hoeffding's lemma, Bernoulli form — the exact
  Mint51 field): for `μ ∈ [0,1]` and every real `λ`,
  `(1−μ)·exp(−λμ) + μ·exp(λ(1−μ)) ≤ exp(λ²/8)`.
  Proof: Mathlib's `hasSubgaussianMGF_of_mem_Icc` for `bernX ∈ [0,1]`
  under the Bernoulli(`μ`) law.  The sub-Gaussian parameter is
  `((‖1−0‖₊/2)² : ℝ) = 1/4`, so `exp(c·λ²/2) = exp(λ²/8)`. -/
theorem bernoulli_mgf (μ lam : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) ≤
      Real.exp (lam ^ 2 / 8) := by
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := (bernPMF μ hμ0 hμ1).toMeasure) (X := bernX) (a := (0 : ℝ)) (b := (1 : ℝ))
    Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun b => by
      dsimp [bernX]; split_ifs <;> norm_num)
  have hmgf := hsub.mgf_le lam
  rw [bernIntegral μ hμ0 hμ1, bernMGF μ lam hμ0 hμ1] at hmgf
  have hc : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
    simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    norm_num
  rw [hc] at hmgf
  refine hmgf.trans_eq ?_
  congr 1
  ring

/-- DISCHARGED (alias in Mint51's exact field form). -/
theorem AW15_BernoulliMGF52 : Mint51.AW15_BernoulliMGF :=
  fun μ lam hμ0 hμ1 => bernoulli_mgf μ lam hμ0 hμ1

/-! ## Secondary field: Bernstein MGF (free via `1+x ≤ e^x`) -/

/-- DISCHARGED (Bernstein MGF — Mint51's secondary field):
  for `μ ∈ [0,1]`, `λ ≥ 0`,
  `(1−μ)·exp(−λμ) + μ·exp(λ(1−μ)) ≤ exp(μ·(exp λ − 1 − λ))`.
  Free: the left side is `exp(−λμ)·(1−μ+μ·exp λ)` and
  `1−μ+μ·exp λ = 1 + μ·(exp λ − 1) ≤ exp(μ·(exp λ − 1))` by
  `1+x ≤ e^x`; multiplying by the positive factor `exp(−λμ)` gives
  the claim.  (No `λ ≥ 0` is needed for this step; kept to match
  Mint51's field.) -/
theorem bernstein_mgf (μ lam : ℝ) (_hμ0 : 0 ≤ μ) (_hμ1 : μ ≤ 1) :
    (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) ≤
      Real.exp (μ * (Real.exp lam - 1 - lam)) := by
  have hfac : (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) =
      Real.exp (-lam * μ) * (1 - μ + μ * Real.exp lam) := by
    have e : Real.exp (lam * (1 - μ)) = Real.exp (-lam * μ) * Real.exp lam := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; ring
  rw [hfac]
  have hle : (1 - μ : ℝ) + μ * Real.exp lam ≤ Real.exp (μ * (Real.exp lam - 1)) := by
    have h0 : (1 - μ : ℝ) + μ * Real.exp lam =
        1 + μ * (Real.exp lam - 1) := by ring
    rw [h0]
    linarith [Real.add_one_le_exp (μ * (Real.exp lam - 1))]
  have hpos := Real.exp_pos (-lam * μ)
  have hmul := mul_le_mul_of_nonneg_left hle hpos.le
  refine hmul.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- DISCHARGED (alias in Mint51's exact field form). -/
theorem AW15_BernsteinMGF52 : Mint51.AW15_BernsteinMGF :=
  fun μ lam hμ0 hμ1 _ => bernstein_mgf μ lam hμ0 hμ1

/-! ## Secondary field: decoupling inequality (free via Bernoulli twice) -/

/-- DISCHARGED: the finite double sum factorizes —
  `(∑_σ ∑_σ' exp(λ·(Wσ − Wσ')))` is the product of an `λ`-MGF sum
  and a `(−λ)`-MGF sum.  (Independent copies: the `σ'` sum does not
  depend on `σ`.) -/
theorem decoupling_factor (n s : Nat) (x : Fin n → Bool) (lam : ℝ) :
    (∑ σ : Fin s → Fin n, ∑ σ' : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) -
        (Mint46.sampleWeight x σ' : ℝ)))) =
    (∑ σ : Fin s → Fin n, Real.exp (lam * (Mint46.sampleWeight x σ : ℝ))) *
    (∑ σ' : Fin s → Fin n, Real.exp (-lam * (Mint46.sampleWeight x σ' : ℝ))) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ' _
  rw [← Real.exp_add]
  congr 1
  ring

/-- DISCHARGED (decoupling inequality — Mint51's secondary field):
  `(∑_σ ∑_σ' exp(λ·(Wσ − Wσ')))/n^{2s} ≤ exp(s·λ²/2)`.
  Free: with `μ = |x|/n` the numerator is
  `exp(sλμ)·S_+ · exp(−sλμ)·S_-` where `S_±` are the centred MGF
  sums, each `≤ n^s·exp(sλ²/8)` by Bernoulli; hence the quotient is
  `≤ exp(sλ²/4) ≤ exp(sλ²/2)` (the means cancel). -/
theorem decoupling_mgf (n s : Nat) (x : Fin n → Bool) (lam : ℝ)
    (hn : 0 < n) (hs : 0 < s) :
    ((∑ σ : Fin s → Fin n, ∑ σ' : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) -
        (Mint46.sampleWeight x σ' : ℝ)))) / ((n : ℝ) ^ (2 * s)) ≤
      Real.exp ((s : ℝ) * lam ^ 2 / 2)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  have hMGFp := Mint51.mgf_bound_of_bernoulli AW15_BernoulliMGF52 n s hn hs x lam
  have hMGFm := Mint51.mgf_bound_of_bernoulli AW15_BernoulliMGF52 n s hn hs x (-lam)
  have hns : ((n : ℝ) ^ s) ≠ 0 := pow_ne_zero s (ne_of_gt hnR)
  have h2s : ((n : ℝ) ^ (2 * s)) = ((n : ℝ) ^ s) ^ 2 := by
    rw [← pow_mul]; ring_nf
  -- centred sums
  have hSp : (∑ σ : Fin s → Fin n,
        Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ))) ≤
      ((n : ℝ) ^ s) * Real.exp ((s : ℝ) * lam ^ 2 / 8) := by
    rw [div_le_iff₀ (pow_pos hnR s)] at hMGFp
    rw [← hμdef] at hMGFp
    linarith [hMGFp]
  have hSm : (∑ σ : Fin s → Fin n,
        Real.exp ((-lam) * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ))) ≤
      ((n : ℝ) ^ s) * Real.exp ((s : ℝ) * (-lam) ^ 2 / 8) := by
    rw [div_le_iff₀ (pow_pos hnR s)] at hMGFm
    rw [← hμdef] at hMGFm
    linarith [hMGFm]
  have hsq : (-lam) ^ 2 = lam ^ 2 := by ring
  rw [hsq] at hSm
  -- uncentred sums factor out `exp(±sλμ)`
  have hUp : (∑ σ : Fin s → Fin n, Real.exp (lam * (Mint46.sampleWeight x σ : ℝ))) =
      Real.exp ((s : ℝ) * lam * μ) * (∑ σ : Fin s → Fin n,
        Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Real.exp_add]
    congr 1
    ring
  have hUm : (∑ σ : Fin s → Fin n, Real.exp ((-lam) * (Mint46.sampleWeight x σ : ℝ))) =
      Real.exp (-(s : ℝ) * lam * μ) * (∑ σ : Fin s → Fin n,
        Real.exp ((-lam) * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Real.exp_add]
    congr 1
    ring
  have hquad : Real.exp ((s : ℝ) * lam ^ 2 / 8) * Real.exp ((s : ℝ) * lam ^ 2 / 8) =
      Real.exp ((s : ℝ) * lam ^ 2 / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle : ((∑ σ : Fin s → Fin n, Real.exp (lam * (Mint46.sampleWeight x σ : ℝ))) *
        (∑ σ' : Fin s → Fin n, Real.exp (-lam * (Mint46.sampleWeight x σ' : ℝ)))) ≤
      ((n : ℝ) ^ (2 * s)) * Real.exp ((s : ℝ) * lam ^ 2 / 2) := by
    have hnonneg2 : (0 : ℝ) ≤ ∑ σ : Fin s → Fin n,
        Real.exp ((-lam) * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ)) :=
      Finset.sum_nonneg fun σ _ => Real.exp_nonneg _
    calc ((∑ σ : Fin s → Fin n, Real.exp (lam * (Mint46.sampleWeight x σ : ℝ))) *
          (∑ σ' : Fin s → Fin n, Real.exp (-lam * (Mint46.sampleWeight x σ' : ℝ))))
        = (Real.exp ((s : ℝ) * lam * μ) * (∑ σ : Fin s → Fin n,
            Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ)))) *
          (Real.exp (-(s : ℝ) * lam * μ) * (∑ σ : Fin s → Fin n,
            Real.exp ((-lam) * ((Mint46.sampleWeight x σ : ℝ) - (s : ℝ) * μ)))) := by
          rw [hUp, hUm]
      _ ≤ (Real.exp ((s : ℝ) * lam * μ) * (((n : ℝ) ^ s) * Real.exp ((s : ℝ) * lam ^ 2 / 8))) *
          (Real.exp (-(s : ℝ) * lam * μ) * (((n : ℝ) ^ s) * Real.exp ((s : ℝ) * lam ^ 2 / 8))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hSp (Real.exp_nonneg _)
          · exact mul_le_mul_of_nonneg_left hSm (Real.exp_nonneg _)
          · exact mul_nonneg (Real.exp_nonneg _) hnonneg2
          · positivity
      _ = (Real.exp ((s : ℝ) * lam * μ) * Real.exp (-(s : ℝ) * lam * μ)) *
            (((n : ℝ) ^ (2 * s)) * (Real.exp ((s : ℝ) * lam ^ 2 / 8) *
              Real.exp ((s : ℝ) * lam ^ 2 / 8))) := by
          rw [h2s]; ring
      _ = ((n : ℝ) ^ (2 * s)) * (Real.exp ((s : ℝ) * lam ^ 2 / 8) *
            Real.exp ((s : ℝ) * lam ^ 2 / 8)) := by
          have hcancel : Real.exp ((s : ℝ) * lam * μ) * Real.exp (-(s : ℝ) * lam * μ) = 1 := by
            rw [← Real.exp_add]
            have : (s : ℝ) * lam * μ + -(s : ℝ) * lam * μ = 0 := by ring
            rw [this, Real.exp_zero]
          rw [hcancel, one_mul]
      _ = ((n : ℝ) ^ (2 * s)) * Real.exp ((s : ℝ) * lam ^ 2 / 4) := by rw [hquad]
      _ ≤ ((n : ℝ) ^ (2 * s)) * Real.exp ((s : ℝ) * lam ^ 2 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have hsnn : (0 : ℝ) ≤ (s : ℝ) * lam ^ 2 := mul_nonneg hsR.le (sq_nonneg lam)
          linarith [hsnn]
  rw [decoupling_factor]
  rw [div_le_iff₀ (pow_pos hnR (2 * s))]
  exact hle.trans_eq (by ring)

/-- DISCHARGED (alias in Mint51's exact field form). -/
theorem AW15_DecouplingInequality52 : Mint51.AW15_DecouplingInequality :=
  fun n s x lam hn hs => decoupling_mgf n s x lam hn hs

/-! ## Headline: closing Mint46's sampling concentration -/

/-- DISCHARGED (headline): Hoeffding's lemma (discharged above) +
  `10 ∣ n` closes Mint46's `AW15_SamplingConcentration` (via
  Mint51's `sampling_of_mgf51`).  This is the user of the Bernoulli
  MGF in the sampling chain. -/
theorem sampling_of_bernoulli52 (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint51.sampling_of_mgf51 AW15_BernoulliMGF52 n hn hdvd x ε hε0 hε4

/-- Verdict record for Mint52. -/
theorem mint52_verdict : True := by trivial

#print axioms bernoulli_mgf
#print axioms bernstein_mgf
#print axioms decoupling_mgf
#print axioms sampling_of_bernoulli52
#print axioms mint52_verdict

end Mint52

end FrontierB3bMint
