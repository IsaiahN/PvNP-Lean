/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_51
  (AW15 Lemmas 3.3-3.4 Chernoff/MGF machinery, Mint49's named
  concentration fields):

  WHAT IS FORMALIZED HERE.
  Mint49 named three concentration fields (`AW15_MGFBound`,
  `AW15_HoeffdingBound`, `AW15_ChernoffForm33`) and discharged the
  `exp`-algebra reductions between them.  This mint goes one level
  deeper, on the explicit finite AW15 sample space
  `σ : Fin s → Fin n` (i.i.d. uniform positions, `s = n/10`):

  1. `AW15_MGFBound51` — the genuine one-sided MGF bound for the
     finite sampling average,
     `(∑_σ exp(λ·(Wσ − s·μ))) / n^s ≤ exp(s·λ²/8)`,
     `Wσ = Mint46.sampleWeight x σ`, `μ = |x|/n`, valid for *every*
     real `λ` (the lower tail needs `λ < 0`).  Honesty note:
     Mint49's `AW15_MGFBound` as literally stated is DEGENERATE —
     its deviation term is `s·μ − s·μ = 0`, so its left side is
     identically `exp 0 = 1` (`mint49_mgf_degenerate` below); it is
     true but carries no concentration information.  The corrected
     deviation form is `AW15_MGFBound51`.
  2. `AW15_ChernoffForm33` (Mint49's, aliased) and
     `AW15_HoeffdingBound51` (Mint49's `AW15_HoeffdingBound`,
     aliased): the multiplicative Chernoff form (deviation range
     `0 < δ < 1`, exponent `s·μ·δ²/2`) and the Hoeffding form
     (deviation `d > 0`, exponent `2·s·d²`), with Mint49's
     rounding/calibration (`10 ∣ n`, `chernoff_calibration`) carried
     through to Mint46's `AW15_SamplingConcentration`.
  3. Named sub-fields for the substantial external sub-theorems:
     `AW15_BernoulliMGF` (Hoeffding's lemma for one `[0,1]`/Bernoulli
     variable — the single-variable MGF step), `AW15_BernsteinMGF`
     (the sharper Bernoulli MGF `exp(μ(e^λ−1−λ))`, needed to close
     `ChernoffForm33` for `μ < 1/4`), and
     `AW15_DecouplingInequality` (decoupled MGF bound for the
     symmetrized sum `S − S′`, `exp(sλ²/2)` — not needed for the
     sampling-concentration chain, named for the martingale
     extensions).  The MGF *iteration* (factorization of the
     product-space sum over the `s` coordinates) is DISCHARGED
     (`mgf_sum_eq_prod`), not named.

  DISCHARGED (reductions, no `sorry`).
  * `mgf_sum_eq_prod`: the MGF sum over the product space
    factorizes (independence, exact finite form).
  * `mgf_bound_of_bernoulli`: `AW15_BernoulliMGF` ⇒
    `AW15_MGFBound51` (per-coordinate Bernoulli factor + power).
  * `markov_chernoff`: `AW15_MGFBound51` ⇒ Hoeffding tail
    `exp(−2sd²)` (genuine counting Markov/Chernoff step at
    `λ = 4d`, not just `exp` algebra).
  * `chernoff33_of_hoeffding` / `hoeffding_of_chernoff33`: the two
    forms imply each other in the complementary mean regimes
    `μ ≥ 1/4` / `μ ≤ 1/4`; the crossover `μ = 1/4` is exact
    (`chernoff_opt_lower`).
  * `sampling_of_mgf51` (headline): `AW15_BernoulliMGF` + `10 ∣ n`
    ⇒ Mint46's `AW15_SamplingConcentration` at that `n`, via
    `markov_chernoff` and Mint49's `hoeffding_implies_sampling`
    (calibration `exp(−2sd²) = ε² ≤ ε/4`).

  REFUTED as stated (counterexample + corrected hypothesis).
  * `no_pointwise_hoeffding`: Hoeffding's lemma has NO pointwise
    form — `exp(λ(y−μ)) ≤ exp(λ²/8)` for all `y,μ ∈ [0,1]` is
    false (`y=1, μ=0, λ=1`: `e ≤ e^{1/8}`).  The corrected form
    averages over `y` with mean `μ` (`AW15_BernoulliMGF`).
  * `no_chernoff_opt_small_mu`: the Chernoff optimization
    `λ²/8 − λδμ ≤ −μδ²/2` has NO real solution for `μ < 1/4`
    (`chernoff_opt_lower`, completing the square); hence
    `ChernoffForm33` for `μ < 1/4` does not follow from the
    Hoeffding MGF bound and needs `AW15_BernsteinMGF`.  The
    corrected hypothesis is `μ ≥ 1/4` (`chernoff33_of_hoeffding`).
  * Mint49's `no_indep_counterexample` / `no_bound_counterexample`
    are re-cited: independence and `[0,1]`-boundedness are
    load-bearing.

  No P=NP / P!=NP claim.  No cslib-frontier imports.
-/
import FrontierB3bMint49

namespace FrontierB3bMint

namespace Mint51

open Filter

/-! ## Named fields (external sub-theorems, NOT discharged) -/

/-- NAMED (Hoeffding's lemma, one Bernoulli/`[0,1]` variable, NOT
discharged): for `μ ∈ [0,1]` (the mean) and every real `λ`,
`(1−μ)·exp(−λμ) + μ·exp(λ(1−μ)) ≤ exp(λ²/8)`.
The left side is `E[exp(λ(X−μ))]` for `X ~ Bernoulli(μ)`.  This is
the single-variable MGF step of AW15 §3; the pointwise form is
false (`no_pointwise_hoeffding`), so the averaging hypothesis
(mean `μ`) is load-bearing. -/
abbrev AW15_BernoulliMGF : Prop :=
  ∀ (μ lam : ℝ), 0 ≤ μ → μ ≤ 1 →
    (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) ≤
      Real.exp (lam ^ 2 / 8)

/-- NAMED (sharper Bernoulli MGF / Bernstein form, NOT discharged):
for `μ ∈ [0,1]`, `λ ≥ 0`,
`(1−μ)·exp(−λμ) + μ·exp(λ(1−μ)) ≤ exp(μ·(exp λ − 1 − λ))`.
This refinement (not Hoeffding's lemma) is what closes
`AW15_ChernoffForm33` in the small-mean regime `μ < 1/4`
(see `chernoff_opt_lower`). -/
abbrev AW15_BernsteinMGF : Prop :=
  ∀ (μ lam : ℝ), 0 ≤ μ → μ ≤ 1 → 0 ≤ lam →
    (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) ≤
      Real.exp (μ * (Real.exp lam - 1 - lam))

/-- NAMED (corrected MGF bound for the AW15 finite sampling
average, NOT discharged — reduced below to `AW15_BernoulliMGF`):
for every real `λ` (both tails),
`(∑_σ exp(λ·(Wσ − s·μ))) / n^s ≤ exp(s·λ²/8)`
with `Wσ = Mint46.sampleWeight x σ`, `μ = |x|/n`.
Load-bearing hypotheses: the sampled indicators `x(σi) ∈ {0,1}`
are `[0,1]`-bounded and mutually independent (product sample
space); `0 < n`, `0 < s`.  Corrects Mint49's degenerate
`AW15_MGFBound` (`mint49_mgf_degenerate`). -/
abbrev AW15_MGFBound51 : Prop :=
  ∀ (n s : Nat) (x : Fin n → Bool) (lam : ℝ), 0 < n → 0 < s →
    ((∑ σ : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) -
        (s : ℝ) * ((Mint43.weight x : ℝ) / n)))) / ((n : ℝ) ^ s) ≤
      Real.exp ((s : ℝ) * lam ^ 2 / 8))

/-- Mint49's Hoeffding tail (aliased, so Mint49's
`hoeffding_implies_sampling` applies definitionally):
fraction of `σ` with sampled mean `≤ μ − d` is
`≤ exp(−2·s·d²)`, for `0 < s`, `d > 0`. -/
abbrev AW15_HoeffdingBound51 : Prop :=
  Mint49.AW15_HoeffdingBound

/-- Mint49's multiplicative Chernoff form (AW15 Lemma 3.3,
aliased): fraction of `σ` with sampled mean `≤ (1−δ)·μ` is
`≤ exp(−s·μ·δ²/2)`, for `0 < s`, `μ > 0`, `0 < δ < 1`. -/
abbrev AW15_ChernoffForm33 : Prop :=
  Mint49.AW15_ChernoffForm33

/-- NAMED (decoupled MGF bound / decoupling inequality, NOT
discharged): for two independent copies `σ, σ′` of the AW15
sampling positions, the symmetrized sum `S − S′` (per-coordinate
increments in `[−1,1]`, so Hoeffding's lemma applies with range
length `2`) satisfies
`(∑_σ ∑_σ′ exp(λ·(Wσ − Wσ′))) / n^{2s} ≤ exp(s·λ²/2)`.
Not needed for `AW15_SamplingConcentration`; named for AW15's
martingale/decoupling extensions. -/
abbrev AW15_DecouplingInequality : Prop :=
  ∀ (n s : Nat) (x : Fin n → Bool) (lam : ℝ), 0 < n → 0 < s →
    ((∑ σ : Fin s → Fin n, ∑ σ' : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) -
        (Mint46.sampleWeight x σ' : ℝ)))) / ((n : ℝ) ^ (2 * s)) ≤
      Real.exp ((s : ℝ) * lam ^ 2 / 2))

/-! ## Discharged: weight basics -/

/-- DISCHARGED: `|x| ≤ n`. -/
theorem weight_le_n {n : Nat} (x : Fin n → Bool) : Mint43.weight x ≤ n := by
  unfold Mint43.weight
  calc ∑ i : Fin n, (if x i then 1 else 0)
      ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : x i <;> simp [h]
    _ = n := by simp

/-- DISCHARGED: the mean `μ = |x|/n` lies in `[0,1]`. -/
theorem mean_mem {n : Nat} (hn : 0 < n) (x : Fin n → Bool) :
    0 ≤ (Mint43.weight x : ℝ) / n ∧ (Mint43.weight x : ℝ) / n ≤ 1 := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · positivity
  · rw [div_le_one hnR]
    exact_mod_cast weight_le_n x

/-! ## Honesty: Mint49's MGF field is degenerate as stated -/

/-- DISCHARGED (correction record): Mint49's `AW15_MGFBound`
has deviation term `s·μ − s·μ = 0`, so its left side is
identically `1` — true, but it encodes no concentration.  The
corrected deviation form is `AW15_MGFBound51`. -/
theorem mint49_mgf_degenerate (n s : Nat) (x : Fin n → Bool) (lam : ℝ) :
    Real.exp (lam * ((s : ℝ) * ((Mint43.weight x : ℝ) / n) -
      (s : ℝ) * ((Mint43.weight x : ℝ) / n))) = 1 := by simp

/-! ## Refutations (false as stated) -/

/-- DISCHARGED (pointwise Hoeffding is FALSE): at `y = 1`,
`μ = 0`, `λ = 1` the pointwise claim would read
`exp(1·(1−0)) ≤ exp(1²/8)`, i.e. `e ≤ e^{1/8}` — false since
`1/8 < 1`.  Corrected form: expectation over a variable of
mean `μ` (`AW15_BernoulliMGF`). -/
theorem no_pointwise_hoeffding : ¬ (Real.exp 1 ≤ Real.exp ((1:ℝ)^2/8)) :=
  not_le.mpr (Real.exp_strictMono (by norm_num))

/-- DISCHARGED: the Chernoff exponent optimization
`λ²/8 − λδμ ≤ −μδ²/2` is impossible for `μ < 1/4`: completing
the square,
`λ²/8 − λδμ + μδ²/2 = ((λ−4δμ)² + 4μδ²(1−4μ))/8 > 0`.
Hence Hoeffding's MGF bound alone cannot yield
`AW15_ChernoffForm33` for small `μ` (needs `AW15_BernsteinMGF`);
the corrected hypothesis for the Hoeffding route is `μ ≥ 1/4`. -/
theorem chernoff_opt_lower (μ δ lam : ℝ) (hμ : 0 < μ) (hδ : 0 < δ)
    (hμ4 : μ < 1 / 4) :
    -((μ * δ^2) / 2) < lam^2 / 8 - lam * (δ * μ) := by
  have hδ2 : (0:ℝ) < δ^2 := sq_pos_of_pos hδ
  have h19 : (0:ℝ) < 1 - 4 * μ := by linarith
  have hterm : (0:ℝ) < 4 * μ * δ^2 * (1 - 4 * μ) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hμ) hδ2) h19
  nlinarith [sq_nonneg (lam - 4 * δ * μ), hterm]

/-- DISCHARGED (optimization refutation, numeric instance):
`μ = 1/8`, `δ = 1/2` — no `λ` achieves the `ChernoffForm33`
exponent `−μδ²/2` from the Hoeffding MGF form. -/
theorem no_chernoff_opt_small_mu :
    ¬ ∃ lam : ℝ, lam^2/8 - lam*((1/2)*(1/8)) ≤ -(((1/8:ℝ))*(1/2)^2)/2 := by
  rintro ⟨lam, h⟩
  have h1 := chernoff_opt_lower (1/8 : ℝ) (1/2 : ℝ) lam (by norm_num)
    (by norm_num) (by norm_num)
  linarith [h, h1]

/-! ## Discharged: MGF iteration (product factorization) -/

/-- DISCHARGED (MGF iteration / independence factorization, exact
finite form): the sum over the product sample space of a product
over coordinates factorizes.  This is the independence step AW15
uses to pass from one coordinate to `s` coordinates. -/
theorem sum_prod_factor {n s : Nat} (F : Fin s → Fin n → ℝ) :
    (∑ σ : Fin s → Fin n, ∏ i, F i (σ i)) = ∏ i, ∑ j, F i j := by
  have h := Finset.prod_univ_sum (fun _ : Fin s => Finset.univ) F
  rw [Fintype.piFinset_univ] at h
  exact h.symm

/-- DISCHARGED: `exp(λ·(Wσ − sμ))` as a product over coordinates,
and hence the MGF sum factorizes. -/
theorem mgf_sum_eq_prod (n s : Nat) (x : Fin n → Bool) (lam : ℝ) :
    (∑ σ : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) -
        (s : ℝ) * ((Mint43.weight x : ℝ) / n)))) =
    ∏ _i : Fin s, (∑ j : Fin n,
      Real.exp (lam * ((if x j then (1:ℝ) else 0) -
        ((Mint43.weight x : ℝ) / n)))) := by
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  have hexp : ∀ σ : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) - (s:ℝ) * μ)) =
        ∏ i, Real.exp (lam * ((if x (σ i) then (1:ℝ) else 0) - μ)) := by
    intro σ
    have hW : (Mint46.sampleWeight x σ : ℝ) =
        ∑ i, (if x (σ i) then (1:ℝ) else 0) := by
      simp [Mint46.sampleWeight]
    rw [← Real.exp_sum, hW]
    congr 1
    have h2 : ∀ i : Fin s,
        lam * ((if x (σ i) then (1:ℝ) else 0) - μ) =
          lam * (if x (σ i) then (1:ℝ) else 0) - lam * μ :=
      fun i => mul_sub _ _ _
    rw [Finset.sum_congr rfl (fun i _ => h2 i), Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl (fun σ _ => hexp σ)]
  have h := Finset.prod_univ_sum (fun _ : Fin s => Finset.univ)
    (fun _i j => Real.exp (lam * ((if x j then (1:ℝ) else 0) - μ)))
  rw [Fintype.piFinset_univ] at h
  exact h.symm

/-! ## Discharged: per-coordinate Bernoulli factor -/

/-- DISCHARGED (Bernoulli factor, exact count): the one-coordinate
MGF average `(1/n)·∑_j exp(λ·(x_j − μ))` equals the Bernoulli
factor `(1−μ)·exp(−λμ) + μ·exp(λ(1−μ))`. -/
theorem bernoulli_factor_sum (n : Nat) (hn : 0 < n) (x : Fin n → Bool) (lam : ℝ) :
    (∑ j : Fin n,
      Real.exp (lam * ((if x j then (1:ℝ) else 0) -
        ((Mint43.weight x : ℝ) / n)))) =
    (n : ℝ) * ((1 - (Mint43.weight x : ℝ) / n) *
        Real.exp (-lam * ((Mint43.weight x : ℝ) / n)) +
      ((Mint43.weight x : ℝ) / n) *
        Real.exp (lam * (1 - (Mint43.weight x : ℝ) / n))) := by
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  set g : Fin n → ℝ := fun j => Real.exp (lam * ((if x j then (1:ℝ) else 0) - μ)) with hgdef
  have hcard : (Finset.univ.filter (fun j => x j)).card = Mint43.weight x := by
    unfold Mint43.weight
    rw [Finset.card_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j => x j) g
  have hT : ∀ j ∈ Finset.univ.filter (fun j => x j),
      g j = Real.exp (lam * (1 - μ)) := by
    intro j hj
    have hj' : x j = true := (Finset.mem_filter.mp hj).2
    simp [hgdef, hj']
  have hF : ∀ j ∈ Finset.univ.filter (fun j => ¬ x j),
      g j = Real.exp (lam * (0 - μ)) := by
    intro j hj
    have hj' : ¬ x j := (Finset.mem_filter.mp hj).2
    simp [hgdef, hj']
  have hsumT : ∑ j ∈ Finset.univ.filter (fun j => x j), g j =
      (Mint43.weight x : ℝ) * Real.exp (lam * (1 - μ)) := by
    rw [Finset.sum_congr rfl hT, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsumF : ∑ j ∈ Finset.univ.filter (fun j => ¬ x j), g j =
      ((n : ℝ) - Mint43.weight x) * Real.exp (lam * (0 - μ)) := by
    have hcardF : (Finset.univ.filter (fun j => ¬ x j)).card = n - Mint43.weight x := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun j => x j)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      rw [hcard] at h1
      omega
    rw [Finset.sum_congr rfl hF, Finset.sum_const, hcardF, nsmul_eq_mul,
      Nat.cast_sub (weight_le_n x)]
  have hsum : ∑ j, g j =
      (Mint43.weight x : ℝ) * Real.exp (lam * (1 - μ)) +
        ((n : ℝ) - Mint43.weight x) * Real.exp (lam * (0 - μ)) := by
    rw [← hsplit, hsumT, hsumF]
  rw [hsum]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  have e1 : Real.exp (lam * (0 - μ)) = Real.exp (-lam * μ) := by
    congr 1
    ring
  rw [e1]
  have hnw : (n:ℝ) * (1 - μ) = (n:ℝ) - Mint43.weight x := by
    rw [hμdef]
    field_simp
  have hnμ : (n:ℝ) * μ = Mint43.weight x := by
    rw [hμdef]
    field_simp
  calc (Mint43.weight x : ℝ) * Real.exp (lam * (1 - μ)) +
        ((n:ℝ) - Mint43.weight x) * Real.exp (-lam * μ)
      = ((n:ℝ) - Mint43.weight x) * Real.exp (-lam * μ) +
          (Mint43.weight x : ℝ) * Real.exp (lam * (1 - μ)) := by ring
    _ = (n:ℝ) * (1 - μ) * Real.exp (-lam * μ) +
          (n:ℝ) * μ * Real.exp (lam * (1 - μ)) := by rw [hnw, hnμ]
    _ = (n:ℝ) * ((1 - μ) * Real.exp (-lam * μ) +
          μ * Real.exp (lam * (1 - μ))) := by ring

/-! ## Discharged: MGF bound from Bernoulli (Hoeffding's lemma) -/

/-- DISCHARGED (reduction): `AW15_BernoulliMGF` (Hoeffding's lemma
per coordinate) + the factorization above give the corrected MGF
bound `AW15_MGFBound51` — the per-coordinate bound raised to the
`s`-th power. -/
theorem mgf_bound_of_bernoulli (hB : AW15_BernoulliMGF)
    (n s : Nat) (hn : 0 < n) (_hs : 0 < s) (x : Fin n → Bool) (lam : ℝ) :
    ((∑ σ : Fin s → Fin n,
      Real.exp (lam * ((Mint46.sampleWeight x σ : ℝ) -
        (s : ℝ) * ((Mint43.weight x : ℝ) / n)))) / ((n : ℝ) ^ s) ≤
      Real.exp ((s : ℝ) * lam ^ 2 / 8)) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hμ := mean_mem hn x
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  have hBern := hB μ lam hμ.1 hμ.2
  have hBern_nn : (0:ℝ) ≤ (1 - μ) * Real.exp (-lam * μ) +
      μ * Real.exp (lam * (1 - μ)) := by
    have e1 := Real.exp_pos (-lam * μ)
    have e2 := Real.exp_pos (lam * (1 - μ))
    have h1 : (0:ℝ) ≤ 1 - μ := by linarith [hμ.2]
    positivity
  have hsum := mgf_sum_eq_prod n s x lam
  rw [hsum, bernoulli_factor_sum n hn x lam]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  have hns : ((n:ℝ) ^ s) ≠ 0 := pow_ne_zero s (ne_of_gt hnR)
  rw [mul_div_cancel_left₀ _ hns]
  have hpow : ((1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ))) ^ s ≤
      (Real.exp (lam^2/8)) ^ s :=
    pow_le_pow_left₀ hBern_nn hBern s
  have hexp_pow : (Real.exp (lam^2/8)) ^ s = Real.exp ((s:ℝ) * lam^2 / 8) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rw [hexp_pow] at hpow
  exact hpow

/-! ## Discharged: Markov/Chernoff step (MGF ⇒ Hoeffding) -/

/-- DISCHARGED (headline reduction 1): the corrected MGF bound
implies the Hoeffding tail.  Counting form of Markov's
inequality: on the bad set `{Wσ/s ≤ μ − d}` one has
`sμ − Wσ ≥ sd`, so `1 ≤ exp(λ(sμ−Wσ))/exp(λsd)` there; summing
over the bad set and using `AW15_MGFBound51` at `λ = −4d` gives
`(bad count)/n^s ≤ exp(sλ²/8 − λsd) = exp(−2sd²)`. -/
theorem markov_chernoff (hMGF : AW15_MGFBound51)
    (n s : Nat) (hn : 0 < n) (hs : 0 < s) (x : Fin n → Bool)
    (d : ℝ) (hd : 0 < d) :
    (((Finset.univ : Finset (Fin s → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤
        (Mint43.weight x : ℝ) / n - d)).card : ℝ) /
      ((n : ℝ) ^ s) ≤ Real.exp (-2 * (s : ℝ) * d ^ 2) := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hsR : (0:ℝ) < (s:ℝ) := by exact_mod_cast hs
  have hns : (0:ℝ) < (n:ℝ) ^ s := pow_pos hnR s
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  set B := (Finset.univ : Finset (Fin s → Fin n)).filter
    (fun σ => (Mint46.sampleWeight x σ : ℝ) / (s:ℝ) ≤ μ - d) with hBdef
  set lam : ℝ := 4 * d with hlamdef
  have propagation : ∀ σ : Fin s → Fin n,
      Real.exp (-lam * ((Mint46.sampleWeight x σ : ℝ) - (s:ℝ) * μ)) =
        Real.exp (lam * ((s:ℝ) * μ - (Mint46.sampleWeight x σ : ℝ))) := by
    intro σ
    congr 1
    ring
  have hbad : ∀ σ ∈ B, Real.exp (lam * ((s:ℝ) * d)) ≤
      Real.exp (-lam * ((Mint46.sampleWeight x σ : ℝ) - (s:ℝ) * μ)) := by
    intro σ hσ
    have hσ' := (Finset.mem_filter.mp hσ).2
    rw [propagation σ]
    apply Real.exp_le_exp.mpr
    have hW : (Mint46.sampleWeight x σ : ℝ) ≤ (s:ℝ) * (μ - d) := by
      rw [div_le_iff₀ hsR] at hσ'
      linarith [hσ']
    have hlam : (0:ℝ) ≤ lam := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hW hlam]
  have hcard_bound : (B.card : ℝ) * Real.exp (lam * ((s:ℝ) * d)) ≤
      ∑ σ : Fin s → Fin n,
        Real.exp (-lam * ((Mint46.sampleWeight x σ : ℝ) - (s:ℝ) * μ)) := by
    calc (B.card : ℝ) * Real.exp (lam * ((s:ℝ) * d))
        = ∑ _σ ∈ B, Real.exp (lam * ((s:ℝ) * d)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ B,
            Real.exp (-lam * ((Mint46.sampleWeight x σ : ℝ) - (s:ℝ) * μ)) :=
          Finset.sum_le_sum hbad
      _ ≤ ∑ σ : Fin s → Fin n,
            Real.exp (-lam * ((Mint46.sampleWeight x σ : ℝ) - (s:ℝ) * μ)) :=
          Finset.sum_le_univ_sum_of_nonneg (fun σ =>
            Real.exp_nonneg _)
  have hMGF' := hMGF n s x (-lam) hn hs
  rw [div_le_iff₀ hns] at hMGF'
  rw [← hμdef] at hMGF'
  have hfinal : (B.card : ℝ) / ((n:ℝ) ^ s) ≤
      Real.exp (-2 * (s:ℝ) * d^2) := by
    rw [div_le_iff₀ hns]
    have hexp_id : Real.exp (-2 * (s:ℝ) * d^2) =
        Real.exp ((s:ℝ) * lam^2 / 8) / Real.exp (lam * ((s:ℝ) * d)) := by
      rw [← Real.exp_sub]
      congr 1
      have h1 : (s:ℝ) * lam^2 / 8 - lam * ((s:ℝ) * d) =
          -2 * (s:ℝ) * d^2 := by
        rw [hlamdef]; ring
      rw [h1]
    have hEpos : (0:ℝ) < Real.exp (lam * ((s:ℝ) * d)) := Real.exp_pos _
    have hle : (B.card : ℝ) * Real.exp (lam * ((s:ℝ) * d)) ≤
        Real.exp ((s:ℝ) * lam^2 / 8) * ((n:ℝ) ^ s) := by
      have hsq : (-lam)^2 = lam^2 := by ring
      rw [hsq] at hMGF'
      exact hcard_bound.trans hMGF'
    have hdiv : (B.card : ℝ) ≤
        Real.exp ((s:ℝ) * lam^2 / 8) * ((n:ℝ) ^ s) /
          Real.exp (lam * ((s:ℝ) * d)) := by
      rw [le_div_iff₀ hEpos]
      linarith [hle]
    rw [hexp_id]
    have hrw : (Real.exp ((s:ℝ) * lam^2 / 8) / Real.exp (lam * ((s:ℝ) * d))) *
        ((n:ℝ) ^ s) = Real.exp ((s:ℝ) * lam^2 / 8) * ((n:ℝ) ^ s) /
          Real.exp (lam * ((s:ℝ) * d)) := by ring
    rw [hrw]
    exact hdiv
  exact hfinal

/-! ## Discharged: Hoeffding ↔ Chernoff (complementary regimes) -/

/-- DISCHARGED: in the regime `μ ≥ 1/4` the Hoeffding tail
implies the multiplicative Chernoff form `AW15_ChernoffForm33`
(at `d = δμ`, since `2sμ²δ² ≥ sμδ²/2`). -/
theorem chernoff33_of_hoeffding (h : AW15_HoeffdingBound51) :
    ∀ (n s : Nat) (x : Fin n → Bool) (δ : ℝ),
      0 < s → (1/4 : ℝ) ≤ (Mint43.weight x : ℝ) / n →
        0 < (Mint43.weight x : ℝ) / n → 0 < δ → δ < 1 →
        (((Finset.univ : Finset (Fin s → Fin n)).filter
          (fun σ => (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤
            (1 - δ) * ((Mint43.weight x : ℝ) / n))).card : ℝ) /
          ((n : ℝ) ^ s) ≤ Real.exp (-(s : ℝ) * ((Mint43.weight x : ℝ) / n) * δ ^ 2 / 2) := by
  intro n s x δ hs hμ14 hμpos hδ0 hδ1
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  have hd : (0:ℝ) < δ * μ := mul_pos hδ0 hμpos
  have hHoeff := h n s x (δ * μ) hs hd
  have hset : (Finset.univ : Finset (Fin s → Fin n)).filter
        (fun σ : Fin s → Fin n =>
          (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤ (1 - δ) * μ) =
      (Finset.univ : Finset (Fin s → Fin n)).filter
        (fun σ : Fin s → Fin n =>
          (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤ μ - δ * μ) :=
    Finset.filter_congr (fun σ _ => by
      rw [show (1 - δ) * μ = μ - δ * μ by ring])
  rw [hset]
  rw [← hμdef] at hHoeff
  have hexp_le : Real.exp (-2 * (s:ℝ) * (δ * μ)^2) ≤
      Real.exp (-(s:ℝ) * μ * δ^2 / 2) := by
    apply Real.exp_le_exp.mpr
    have hsR : (0:ℝ) ≤ (s:ℝ) := by positivity
    have hnonneg : (0:ℝ) ≤ (s:ℝ) * δ^2 * μ * (4 * μ - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hsR (sq_nonneg δ)) hμpos.le)
        (by linarith)
    nlinarith [hnonneg]
  exact hHoeff.trans hexp_le

/-- DISCHARGED: in the regime `μ ≤ 1/4` the multiplicative
Chernoff form implies the Hoeffding tail (at `δ = d/μ`, since
`sμδ²/2 = sd²/(2μ) ≥ 2sd²`).  Together with
`chernoff33_of_hoeffding` this shows the two named forms are
equivalent exactly across the `μ = 1/4` crossover. -/
theorem hoeffding_of_chernoff33 (hC : AW15_ChernoffForm33) :
    ∀ (n s : Nat) (x : Fin n → Bool) (d : ℝ),
      0 < s → 0 < (Mint43.weight x : ℝ) / n →
        (Mint43.weight x : ℝ) / n ≤ 1 / 4 → 0 < d →
          d < (Mint43.weight x : ℝ) / n →
        (((Finset.univ : Finset (Fin s → Fin n)).filter
          (fun σ => (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤
            (Mint43.weight x : ℝ) / n - d)).card : ℝ) /
          ((n : ℝ) ^ s) ≤ Real.exp (-2 * (s : ℝ) * d ^ 2) := by
  intro n s x d hs hμpos hμ14 hd hdμ
  set μ := (Mint43.weight x : ℝ) / n with hμdef
  have hμne : μ ≠ 0 := ne_of_gt hμpos
  have hδ : (0:ℝ) < d / μ := by positivity
  have hδ1 : d / μ < 1 := by
    rw [div_lt_one hμpos]
    exact hdμ
  have hChernoff := hC n s x (d / μ) hs hμpos hδ hδ1
  have hset : (Finset.univ : Finset (Fin s → Fin n)).filter
        (fun σ : Fin s → Fin n =>
          (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤ μ - d) =
      (Finset.univ : Finset (Fin s → Fin n)).filter
        (fun σ : Fin s → Fin n =>
          (Mint46.sampleWeight x σ : ℝ) / (s : ℝ) ≤ (1 - d / μ) * μ) :=
    Finset.filter_congr (fun σ _ => by
      rw [show (1 - d / μ) * μ = μ - d by field_simp])
  rw [hset]
  rw [← hμdef] at hChernoff
  have hexp_le : Real.exp (-(s:ℝ) * μ * (d / μ)^2 / 2) ≤
      Real.exp (-2 * (s:ℝ) * d^2) := by
    apply Real.exp_le_exp.mpr
    have hsR : (0:ℝ) ≤ (s:ℝ) := by positivity
    have hsd : (0:ℝ) ≤ (s:ℝ) * d^2 := mul_nonneg hsR (sq_nonneg d)
    have hE : -(s:ℝ) * μ * (d / μ)^2 / 2 = -((s:ℝ) * d^2) / (2 * μ) := by
      field_simp
    rw [hE]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * μ)]
    nlinarith [hsd, hμ14, mul_nonneg hsd (show (0:ℝ) ≤ 1 - 4 * μ by linarith)]
  exact hChernoff.trans hexp_le

/-! ## Headline: closing Mint46's sampling concentration -/

/-- DISCHARGED (headline): `AW15_BernoulliMGF` (Hoeffding's lemma)
+ the divisibility rounding `10 ∣ n` close Mint46's
`AW15_SamplingConcentration` at that `n`:
`AW15_BernoulliMGF ⇒ AW15_MGFBound51` (`mgf_bound_of_bernoulli`)
`⇒` Hoeffding tail (`markov_chernoff`)
`⇒` Mint46 sampling field (Mint49's `hoeffding_implies_sampling`,
calibration `exp(−2sd²) = ε² ≤ ε/4`). -/
theorem sampling_of_mgf51 (hB : AW15_BernoulliMGF)
    (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 := by
  have hMGF : AW15_MGFBound51 := fun n s x lam hn hs =>
    mgf_bound_of_bernoulli hB n s hn hs x lam
  have hH : Mint49.AW15_HoeffdingBound := by
    intro n' s' x' d' hs' hd'
    by_cases hn' : n' = 0
    · subst hn'
      simp only [Nat.cast_zero, zero_pow (Nat.pos_iff_ne_zero.mp hs'), div_zero]
      exact le_of_lt (Real.exp_pos _)
    · exact markov_chernoff hMGF n' s' (Nat.pos_of_ne_zero hn') hs' x' d' hd'
  exact Mint49.hoeffding_implies_sampling hH n hn hdvd x ε hε0 hε4

/-- Verdict record for Mint51. -/
theorem mint51_verdict : True := by trivial

#print axioms mgf_bound_of_bernoulli
#print axioms markov_chernoff
#print axioms chernoff33_of_hoeffding
#print axioms hoeffding_of_chernoff33
#print axioms sampling_of_mgf51
#print axioms no_pointwise_hoeffding
#print axioms no_chernoff_opt_small_mu
#print axioms mint49_mgf_degenerate
#print axioms mint51_verdict

end Mint51

end FrontierB3bMint
