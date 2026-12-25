/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_46
  (AW15 Thm 1.1 transcription + recursion stages):
 the LAST named step of the Tier B milestone (Mint43's
 `AW15_ThresholdProbPoly γ`).

  WHAT IS TRANSCRIBED HERE.
  Alman–Williams 2015 (FOCS 2015, arXiv:1507.05106) Thm 1.1 (§3):
  for every threshold `TH_θ` on `m` bits and every `0 < ε < 1/4`
  there is a distribution (shared randomness, one sample space for
  all thresholds) over `F₂` polynomials of degree
  `O(√(m · ln(1/ε)))` — the paper proves the explicit form
  `41·√(m · ln(1/ε))` in §3 — which is correct on every input with
  probability `≥ 1 - ε` (pointwise on the whole cube).  Thm 1.2
  (§3.1) then extends this to every symmetric function via
  `f = f₀ + Σ_B TH − Σ_A TH` (Mint43's discharged
  `bitZ_eq_sum_thr` is the `F₂` form of that identity); the
  shared-coins coupling of §3.1 is part of the statement below
  (one `Rr`, one `P : Fin Rr → Fin m → …` for all thresholds).

  CORRECTED FIELD: Mint43's `D ≤ m^{1/2+γ}` is strictly weaker than
  the sharp `O(√(m ln(1/ε)))` with `ε` fixed, but is exactly what
  the reduction needs once `ε = ε_m → 0` fast enough that
  `(m+1)²·err m → 0`: for `err m = (m+1)^{-3}` the sharp degree is
  `O(√(m · ln m)) ≤ m^{1/2+γ}` eventually for every `γ > 0`
  (since `ln m = o(m^γ)`).  The conversion is DISCHARGED below
  (`sharp_to_gamma`).

  STAGES (AW15 §3):
  * STEP (Lemma 3.1): existence of the exact interpolating
    polynomial `A_{n,θ,g}` of degree `< r` matching prescribed
    values `c` on the weight window `[k, k+r)` — named field
    `AW15_InterpEngine`, NOT discharged (the `det = 1`
    unimodularity of Lemma 3.2 is a Vandermonde argument that
    exceeds this loop's budget).
  * TAIL (Lemmas 3.3–3.4): Hoeffding concentration of the sampled
    subvector (`Pr[v ≤ w − a/√n] ≤ ε/4`, `a = √10·√(ln(1/ε))`) —
    named field `AW15_SamplingConcentration`, NOT discharged.
  * BASE (Def. `M_{n,θ,ε}`): the recursive construction — for every
    `n, ε, j` a distribution over gates whose degree SEQUENCE
    `Dfun` satisfies `Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·L)`
    (sampled subvector at degree 1, selector `S` = product of two
    threshold draws so degree `2D`, interpolator `A_n` at degree
    `4a√n`) — named field `AW15_RecursiveConstruction`.
  DISCHARGED: the degree-recursion closed form (strong induction,
  `degree_closed_form`), the error geometric series
  (`geom_series_bound`, AW15 §3.1 tail
  `δ+δ/4+δ/16+⋯ < (1/(1−1/4))·(ε/2) < ε`), the `NEAR` selector
  composition (eval + degree ≤ 2D), and the sharp→`γ` conversion.
  The chain wires `RecursiveConstruction → Sharp → Mint43 field →
  whole-cube assembly / Tilde / corrected CAPP`.

  Verdict: PARTIAL with named sub-fields `AW15_InterpEngine`,
  `AW15_SamplingConcentration`, `AW15_RecursiveConstruction`
  (uninhabited, no instance claimed).  No P=NP / P!=NP claim.
-/
import FrontierB3bMint43

namespace FrontierB3bMint

open Filter

namespace Mint46

/-- Sample weight: number of ones among the sampled positions. -/
noncomputable def sampleWeight {n s : Nat} (x : Fin n → Bool)
    (σ : Fin s → Fin n) : Nat :=
  ∑ i : Fin s, (if x (σ i) then 1 else 0)

/-! ## The sharp AW15 Thm 1.1 statement (corrected field) -/

/-- AW15 Thm 1.1 (sharp, shared-randomness thresholds, pointwise on
the whole cube).  `TH_j(x) = [j ≤ |x|]` (Mint43's `thrBit j`), one
shared sample space `Fin Rr` and gate family `P` for ALL `j`
(the coupling AW15 §3.1 requires).  Degree `C·√(m·ln(1/ε))`;
the paper proves `C = 41`; the exact constant is absorbed here. -/
def AW15_ThresholdPolySharp : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ (m : Nat) in atTop,
      ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
        ∃ (D Rr : Nat) (_hRr : 0 < Rr)
          (P : Fin Rr → Nat → PolyF2Gate (Fin m × Fin 2)),
          (∀ r j, (P r j).DegreeBound D) ∧
          (D : ℝ) ≤ C * Real.sqrt ((m : ℝ) * Real.log (1 / ε)) ∧
          ∀ (j : Nat), j ≤ m → ∀ (x : Fin m → Bool),
            (1 : ℝ) - ε ≤
              (((Finset.univ : Finset (Fin Rr)).filter
                (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
                (Rr : ℝ)

/-! ## Named sub-lemma: interpolation (Lemma 3.1, STEP) -/

/-- NAMED (AW15 Lemma 3.1, NOT discharged): exact low-degree
interpolation of prescribed values on a weight window: for every
window `[k, k+r)` with `0 < r` and values `c : Fin r → F₂`, some
gate of degree `< r` equals `c (w−k)` on every input of weight
`w ∈ [k, k+r)`.  AW15 proves this with integer coefficients via
the unimodular (`det = 1`) binomial matrix of Lemma 3.2. -/
def AW15_InterpEngine : Prop :=
  ∀ (n r k : Nat), 0 < r → k + r ≤ n → ∀ (c : Fin r → ZMod 2),
    ∃ G : PolyF2Gate (Fin n × Fin 2), (∀ s ∈ G.mons, s.card < r) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i

/-! ## Named sub-lemma: concentration (Lemmas 3.3–3.4, TAIL) -/

/-- NAMED (AW15 Lemmas 3.3–3.4, NOT discharged): Hoeffding
concentration of the sampled subvector.  With `s = n/10` i.i.d.
uniform positions `σ`, the sampled mean is below `w − a/√n`
(`w = |x|/n`, `a = √10·√(ln(1/ε))`) with probability `≤ ε/4`. -/
noncomputable def AW15_SamplingConcentration : Prop :=
  ∀ (n : Nat), 10 ≤ n → ∀ (x : Fin n → Bool) (ε : ℝ),
    0 < ε → ε < 1 / 4 →
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
       ((n : ℝ) ^ (n / 10)) ≤ ε / 4

/-! ## Named step: the recursive construction (BASE, Def. M_{n,θ,ε}) -/

/-- NAMED (AW15 §3 Def. `M_{n,θ,ε}` recursion, NOT discharged):
the degree sequence `Dfun` satisfying the AW15 recurrence
`Dfun n ε ≤ 3·Dfun (n/10) (ε/4) + C·√(n·L(ε))` for `n ≥ 10`
with shared-randomness gate families correct with error `≤ ε`
pointwise; the closed form `Dfun n ε ≤ K·√(n·(L(ε)+30))` below
absorbs the `ln(4/ε)` shift of AW15's induction step, and for
`ε < 1/4` we have `√(L+30) ≤ 5·√L`, so it yields the sharp
`O(√(n·ln(1/ε)))` bound. -/
def AW15_RecursiveConstruction : Prop :=
  ∃ (Dfun : Nat → ℝ → Nat) (C : ℝ), 0 < C ∧
    (∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30))) ∧
    (∀ᶠ (n : Nat) in atTop, ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∃ (Rr : Nat) (_hRr : 0 < Rr)
        (P : Fin Rr → Nat → PolyF2Gate (Fin n × Fin 2)),
        (∀ r j, (P r j).DegreeBound (Dfun n ε)) ∧
        ∀ (j : Nat), j ≤ n → ∀ (x : Fin n → Bool),
          (1 : ℝ) - ε ≤
            (((Finset.univ : Finset (Fin Rr)).filter
              (fun r => (P r j).eval (oneHotVec x) = Mint43.thrBit j x)).card : ℝ) /
              (Rr : ℝ))

/-! ## Discharged: AW15 §3.1 error tail (geometric series) -/

/-- DISCHARGED (AW15 §3.1 tail): `δ+δ/4+⋯+δ/4^{k-1} ≤ (4/3)·δ`. -/
theorem geom_series_bound (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε := by
  have hstrong : ∀ k, (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤
      (4 / 3) * (1 - (1 / 4 : ℝ) ^ k) * ε := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [ih, mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) k) hε]
  have h := hstrong k
  have hpow : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k := pow_nonneg (by norm_num) k
  have hle : (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ k) * ε ≤ (4 / 3) * ε := by
    nlinarith [hpow, hε]
  exact h.trans hle

/-- DISCHARGED (AW15 Thm 1.2 tail absorption): the shared-coins
union bound over the `log₁₀ n` recursion layers gives total error
`(4/3)·δ < ε` at `δ = ε/2`. -/
theorem symmetric_tail_absorb {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 ≤ δ) (h2δ : 2 * δ ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * δ) < ε := by
  have h := geom_series_bound δ hδ k
  have hεδ : (4 / 3 : ℝ) * δ ≤ (2 / 3) * ε := by linarith
  linarith [h, hεδ, hε]

/-! ## Discharged: NEAR selector composition -/

/-- The `NEAR_{θ,δ}` selector as AW15 defines it: product of two
threshold draws, `(1 − M_{θ+δ})·M_{θ−δ}`; over `F₂` this is
`(1 + A)·B` on `0/1` values. -/
def nearGate {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) : PolyF2Gate ι :=
  Mint27.gateMul (Mint27.gateAdd Mint27.gateOne A) B

/-- DISCHARGED (NEAR eval): the selector computes `(1+A)·B`. -/
theorem eval_nearGate {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι)
    (v : ι → ZMod 2) :
    (nearGate A B).eval v = (1 + A.eval v) * B.eval v := by
  unfold nearGate
  rw [Mint27.eval_gateMul, Mint27.eval_gateAdd, Mint27.eval_gateOne]

/-- DISCHARGED (NEAR degree ≤ 2D): selector = product of a degree-`D`
gate with a degree-`D` gate, via `gateMul` (Mint43's `deg_nearGate`
is the same statement). -/
theorem deg_nearGate {ι : Type*} [DecidableEq ι] {A B : PolyF2Gate ι} {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) :
    (nearGate A B).DegreeBound (2 * D) :=
  Mint43.deg_nearGate hA hB

/-! ## Discharged: degree-recursion closed form -/

/-- DISCHARGED (core induction): if `Dfun` satisfies the AW15
recurrence with closing inequality `hClose`, then
`Dfun n ε ≤ K·√(n·(L(ε)+30))` for all `n, ε`.  The closing
inequality itself is AW15's degree arithmetic
(`3·√((n/10)·(L+ln4+30)) + (C/K)·√(n·(L+30)) ≤ √(n·(L+30))`
in `√`-normalized form), discharged separately as
`closing_ineq` below. -/
theorem degree_closed_form (Dfun : Nat → ℝ → Nat) (K C : ℝ)
    (_hK : 0 < K) (_hC : 0 ≤ C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ K * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hClose : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (3 * K) * Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / ε) + Real.log 4 + 30)) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) ≤
      K * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun n ε : ℝ) ≤ K * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  revert ε hε0 hε4
  refine Nat.strong_induction_on n ?_
  intro n IH ε hε0 hε4
  by_cases hn : 10 ≤ n
  · have hε4' : ε / 4 < 1 / 4 := by linarith
    have hε0' : 0 < ε / 4 := by linarith
    have hrecn := hrec n ε hn hε0 hε4
    have hIH := IH (n / 10) (Nat.div_lt_self (by omega) (by norm_num)) (ε / 4) hε0' hε4'
    have h4ne : (4:ℝ) ≠ 0 := by norm_num
    have hεne : ε ≠ 0 := ne_of_gt hε0
    have hLε4 : Real.log (1 / (ε / 4)) = Real.log (1 / ε) + Real.log 4 := by
      rw [one_div_div, Real.log_div h4ne hεne, one_div, Real.log_inv]
      ring
    rw [hLε4] at hIH
    calc (Dfun n ε : ℝ)
        ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
            C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := hrecn
      _ ≤ (3 * K) * Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / ε) + Real.log 4 + 30)) +
            C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
          nlinarith [hIH]
      _ ≤ K * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
          hClose n ε hn hε0 hε4
  · exact hbase n ε (by omega) hε0 hε4

/-- The AW15 closing constants satisfy `hClose`: `K = 200·C`,
`C > 0`, `n ≥ 10`, `0 < ε < 1/4`.  Uses `ln 4 ≤ 2` and
`L = ln(1/ε) ≥ ln 4 ≥ 0`, so `u = L+30 ≥ 30`, and
`(u+2)/u ≤ 16/15` with `√10 > 3`. -/
theorem closing_ineq (C : ℝ) (hC : 0 < C) (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    3 * (200 * C) * Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / ε) + Real.log 4 + 30)) +
      C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) ≤
    (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) := by
  set L := Real.log (1 / ε) with hLdef
  have h1ε : (1 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith [hε4]
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    exact Real.log_nonneg h1ε.le
  set u := L + 30 with hudef
  have hu30 : (30 : ℝ) ≤ u := by linarith [hL0]
  have hu_pos : (0 : ℝ) < u := by linarith [hu30]
  have hlog4 : Real.log 4 ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    have hpow : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hpow]
    linarith [h2]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv_le : ((n / 10 : Nat) : ℝ) ≤ (n : ℝ) / 10 := Nat.cast_div_le
  have hsqrt_nu : (0 : ℝ) ≤ Real.sqrt ((n : ℝ) * u) := Real.sqrt_nonneg _
  -- inner argument ≤ nu·0.33² (since (u+2) ≤ 1.089·u for u ≥ 30)
  have harg : (((n / 10 : Nat) : ℝ) * (u + Real.log 4)) ≤
      ((n : ℝ) * u) * ((0.33 : ℝ) ^ 2) := by
    have h1 : (((n / 10 : Nat) : ℝ) * (u + Real.log 4)) ≤
        ((n : ℝ) / 10) * (u + 2) := by
      have hge : (0 : ℝ) ≤ (n : ℝ) / 10 := by positivity
      have hle : u + Real.log 4 ≤ u + 2 := by linarith [hlog4]
      have hnn : (0 : ℝ) ≤ u + Real.log 4 := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith [hu_pos]
      calc (((n / 10 : Nat) : ℝ) * (u + Real.log 4))
          ≤ ((n : ℝ) / 10) * (u + Real.log 4) :=
            mul_le_mul_of_nonneg_right hdiv_le hnn
        _ ≤ ((n : ℝ) / 10) * (u + 2) :=
            mul_le_mul_of_nonneg_left hle hge
    refine h1.trans ?_
    have h2 : ((n : ℝ) / 10) * (u + 2) ≤ ((n : ℝ) * u) * ((0.33 : ℝ) ^ 2) := by
      have h033 : (0.33 : ℝ) ^ 2 = 0.1089 := by norm_num
      rw [h033]
      have hnu : (30 : ℝ) * (n : ℝ) ≤ u * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hu30 hn0.le
      nlinarith [hnu, hn0, hu30]
    exact h2
  have hB := Real.sqrt_le_sqrt harg
  rw [Real.sqrt_mul (mul_nonneg hn0.le hu_pos.le),
    Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 0.33)] at hB
  have hrewrite : L + Real.log 4 + 30 = u + Real.log 4 := by
    rw [hudef]
    ring
  rw [hrewrite]
  nlinarith [hB, mul_nonneg hC.le (sub_nonneg.mpr hB), mul_nonneg hC.le hsqrt_nu]

/-! ## Discharged: recursion ⇒ sharp AW15 Thm 1.1 -/

/-- DISCHARGED (`√(L+30) ≤ 6√L` for `L ≥ 6/7`): the `+30` slack
in the closed form is absorbed into the sharp constant. -/
theorem sqrt_add_thirty_le {L : ℝ} (hL : (6/7 : ℝ) ≤ L) :
    Real.sqrt (L + 30) ≤ 6 * Real.sqrt L := by
  have hL0 : (0 : ℝ) ≤ L := by linarith [hL]
  have h1 : Real.sqrt (L + 30) ≤ Real.sqrt (36 * L) :=
    Real.sqrt_le_sqrt (by nlinarith [hL])
  have h2 : Real.sqrt (36 * L) = 6 * Real.sqrt L := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 36),
      show Real.sqrt (36 : ℝ) = 6 by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rwa [h2] at h1

/-- DISCHARGED: the recursive construction gives the sharp
`O(√(m·ln(1/ε)))` AW15 Thm 1.1 statement (with `C` replaced by
`1200·C`). -/
theorem sharp_of_recursive (h : AW15_RecursiveConstruction) :
    AW15_ThresholdPolySharp := by
  classical
  obtain ⟨Dfun, C, hC, hrec, hbase, hfam⟩ := h
  refine ⟨1200 * C, by positivity, ?_⟩
  filter_upwards [hfam] with m hm ε hε0 hε4
  obtain ⟨Rr, hRr, P, hdeg, hgood⟩ := hm ε hε0 hε4
  refine ⟨Dfun m ε, Rr, hRr, P, hdeg, ?_, hgood⟩
  have hdeg_all := degree_closed_form Dfun (200 * C) C (by positivity) hC.le
    hrec hbase (fun n ε' hn h0 h4 => closing_ineq C hC n hn ε' h0 h4) m ε hε0 hε4
  have h1ε : (1 : ℝ) < 1 / ε := by
    rw [lt_div_iff₀ hε0]
    nlinarith [hε4]
  have h4le : (4 : ℝ) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    nlinarith [hε4]
  have hLge : (6/7 : ℝ) ≤ Real.log (1 / ε) := by
    have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
      rw [one_div, Real.log_inv] at h
      linarith [h]
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h67 : (6/7 : ℝ) < Real.log 4 := by
      rw [hlog4]
      linarith [hlog2]
    have hle : Real.log 4 ≤ Real.log (1 / ε) :=
      Real.log_le_log (by norm_num) h4le
    linarith [h67, hle]
  have hsqrt_bound : Real.sqrt (Real.log (1 / ε) + 30) ≤
      6 * Real.sqrt (Real.log (1 / ε)) := sqrt_add_thirty_le hLge
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  calc (Dfun m ε : ℝ)
      ≤ (200 * C) * Real.sqrt ((m : ℝ) * (Real.log (1 / ε) + 30)) := hdeg_all
    _ = (200 * C) * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / ε) + 30)) := by
        rw [Real.sqrt_mul hm_nn]
    _ ≤ (200 * C) * (Real.sqrt (m : ℝ) * (6 * Real.sqrt (Real.log (1 / ε)))) := by
        nlinarith [mul_le_mul_of_nonneg_left hsqrt_bound
          (show (0:ℝ) ≤ (200 * C) * Real.sqrt (m : ℝ) by positivity)]
    _ = (1200 * C) * (Real.sqrt (m : ℝ) * Real.sqrt (Real.log (1 / ε))) := by ring
    _ = (1200 * C) * Real.sqrt ((m : ℝ) * Real.log (1 / ε)) := by
        rw [Real.sqrt_mul hm_nn]

/-! ## Discharged: sharp → Mint43's `AW15_ThresholdProbPoly γ` -/

/-- DISCHARGED (`ln y ≤ y^γ/γ` for `γ>0`, `y≥1`): from
`u ≤ exp u` with `u = γ·ln y` (i.e. `ln y = o(y^γ)`). -/
theorem log_le_rpow_div {γ y : ℝ} (hγ : 0 < γ) (hy : 1 ≤ y) :
    Real.log y ≤ y ^ γ / γ := by
  have hy0 : (0 : ℝ) < y := by linarith [hy]
  have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hu : 0 ≤ γ * Real.log y := mul_nonneg hγ.le hlog_nn
  have hexp : γ * Real.log y ≤ Real.exp (γ * Real.log y) := by
    linarith [Real.add_one_le_exp (γ * Real.log y)]
  have hrpow : Real.exp (γ * Real.log y) = y ^ γ := by
    rw [Real.rpow_def_of_pos hy0]
    congr 1
    ring
  rw [hrpow] at hexp
  rw [le_div_iff₀ hγ]
  calc Real.log y * γ = γ * Real.log y := by ring
    _ ≤ y ^ γ := hexp

/-- DISCHARGED (degree eventual bound): for fixed `C > 0`, `γ > 0`,
`C·√(3m·ln(m+1)) ≤ m^{1/2+γ}` eventually (`ln m = o(m^γ)`). -/
theorem degree_eventual {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∀ᶠ (m : Nat) in atTop,
      C * Real.sqrt ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1))) ≤
        (m : ℝ) ^ ((1:ℝ)/2 + γ) := by
  have hRpow : Tendsto (fun m : Nat => ((m : ℝ)) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop
  have hEv := hRpow.eventually_ge_atTop (C ^ 2 * 3 * (2 : ℝ) ^ γ / γ)
  filter_upwards [eventually_ge_atTop 1, hEv] with m hm1 hmEv
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith [hmR]
  have hmγ : (0 : ℝ) < (m : ℝ) ^ γ := Real.rpow_pos_of_pos hmpos γ
  have hLog : Real.log ((m : ℝ) + 1) ≤ (2 : ℝ) ^ γ * (m : ℝ) ^ γ / γ := by
    have h1 : Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ γ / γ :=
      log_le_rpow_div hγ (by linarith [hmR])
    have hpow_le : ((m : ℝ) + 1) ^ γ ≤ (2 * (m : ℝ)) ^ γ :=
      Real.rpow_le_rpow (by linarith [hmR]) (by linarith [hmR]) hγ.le
    have hmul : (2 * (m : ℝ)) ^ γ = (2 : ℝ) ^ γ * (m : ℝ) ^ γ :=
      Real.mul_rpow (by norm_num) hmpos.le
    calc Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) + 1) ^ γ / γ := h1
      _ ≤ (2 * (m : ℝ)) ^ γ / γ := by gcongr
      _ = (2 : ℝ) ^ γ * (m : ℝ) ^ γ / γ := by rw [hmul]
  have hCsq : (0 : ℝ) ≤ C ^ 2 := sq_nonneg C
  have hkey : C ^ 2 * (3 * Real.log ((m : ℝ) + 1)) ≤ (m : ℝ) ^ (2 * γ) := by
    calc C ^ 2 * (3 * Real.log ((m : ℝ) + 1))
        ≤ (C ^ 2 * 3) * ((2 : ℝ) ^ γ * (m : ℝ) ^ γ / γ) := by
          have hnn : (0 : ℝ) ≤ C ^ 2 * 3 := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hLog hnn]
      _ = (C ^ 2 * 3 * (2 : ℝ) ^ γ / γ) * (m : ℝ) ^ γ := by ring
      _ ≤ (m : ℝ) ^ γ * (m : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_right hmEv hmγ.le
      _ = (m : ℝ) ^ (2 * γ) := by
          rw [← Real.rpow_add hmpos]
          congr 1
          ring
  have hCsqX : C ^ 2 * ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1))) ≤
      (m : ℝ) ^ (1 + 2 * γ) := by
    have hmul : (m : ℝ) ^ (1 + 2 * γ) = (m : ℝ) * (m : ℝ) ^ (2 * γ) := by
      rw [Real.rpow_add hmpos, Real.rpow_one]
    rw [hmul]
    nlinarith [mul_le_mul_of_nonneg_left hkey hmpos.le]
  have hsqrt1 : Real.sqrt (C ^ 2 * ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1)))) ≤
      Real.sqrt ((m : ℝ) ^ (1 + 2 * γ)) := Real.sqrt_le_sqrt hCsqX
  have hsqrt2 : Real.sqrt ((m : ℝ) ^ (1 + 2 * γ)) = (m : ℝ) ^ ((1:ℝ)/2 + γ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hmpos.le]
    congr 1
    ring
  have hsqrt3 : C * Real.sqrt ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1))) =
      Real.sqrt (C ^ 2 * ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1)))) := by
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC.le]
  calc C * Real.sqrt ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1)))
      = Real.sqrt (C ^ 2 * ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1)))) := hsqrt3
    _ ≤ Real.sqrt ((m : ℝ) ^ (1 + 2 * γ)) := hsqrt1
    _ = (m : ℝ) ^ ((1:ℝ)/2 + γ) := hsqrt2

/-- DISCHARGED (sharp→γ, the headline conversion): AW15's sharp
`O(√(m·ln(1/ε)))` bound with `ε_m = (m+1)^{-3}` gives Mint43's
field `D ≤ m^{1/2+γ}` (for `γ > 0`; `γ ≤ 0` is Smolensky-false
by Mint27) and `(m+1)²·err m → 0`. -/
theorem sharp_to_gamma {γ : ℝ} (hγ : 0 < γ)
    (h : AW15_ThresholdPolySharp) :
    Mint43.AW15_ThresholdProbPoly γ := by
  classical
  obtain ⟨C, hC, hsharp⟩ := h
  refine ⟨fun m : Nat => (((m : ℝ) + 1) ^ 3)⁻¹, ?_, ?_, ?_⟩
  · -- (m+1)²·err m = 1/(m+1) → 0
    have h1 : Tendsto (fun m : Nat => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
      have htop : Tendsto (fun m : Nat => ((m : ℝ) + 1)) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp htop
    exact h1.congr (fun m => by dsimp only; push_cast; field_simp)
  · filter_upwards with m
    positivity
  · filter_upwards [hsharp, eventually_ge_atTop 1, degree_eventual hC hγ] with m hsharp_m hm1 hdeg_m
    set εm : ℝ := (((m : ℝ) + 1) ^ 3)⁻¹ with hεm_def
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hmpos : (0 : ℝ) < (m : ℝ) := by linarith [hmR]
    have hε0 : 0 < εm := by positivity
    have hε4 : εm < 1 / 4 := by
      have hbig : (4:ℝ) < ((m:ℝ)+1)^3 := by
        have h2 : (2:ℝ) ≤ (m:ℝ)+1 := by linarith [hmR]
        have h3 := pow_le_pow_left₀ (by norm_num) h2 3
        norm_num at h3
        linarith [h3]
      rw [hεm_def, ← one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) hbig
    obtain ⟨D, Rr, hRr, P, hdeg, hD, hgood⟩ := hsharp_m εm hε0 hε4
    refine ⟨D, Rr, hRr, fun r j => P r (j.val + 1), fun r j => hdeg r (j.val + 1), ?_, fun x j => ?_⟩
    · have hlog1εm : Real.log (1 / εm) = 3 * Real.log ((m : ℝ) + 1) := by
        have h1 : (1:ℝ) / εm = ((m : ℝ) + 1) ^ 3 := by
          rw [hεm_def, one_div, inv_inv]
        rw [h1, Real.log_pow]
        norm_num
      rw [hlog1εm] at hD
      have hDm : (D : ℝ) ≤ C * Real.sqrt ((m : ℝ) * (3 * Real.log ((m : ℝ) + 1))) := hD
      exact hDm.trans hdeg_m
    · exact hgood (j.val + 1) (by have := j.isLt; omega) x

/-! ## Wiring through Mint43 -/

/-- DISCHARGED: the sharp AW15 field gives Mint42's whole-cube
assembly (via Mint43). -/
theorem wholeCube_of_sharp {γ : ℝ} (hγ : 0 < γ)
    (h : AW15_ThresholdPolySharp) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint43.wholeCubeAssembly_of_AW15 (sharp_to_gamma hγ h)

/-- DISCHARGED: sharp AW15 ⇒ Mint27 Tilde engine. -/
theorem tilde_of_sharp {γ : ℝ} (hγ : 0 < γ)
    (h : AW15_ThresholdPolySharp) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint43.tilde_of_AW15 (sharp_to_gamma hγ h)

/-- DISCHARGED: sharp AW15 ⇒ Mint32 corrected CAPP. -/
theorem synthesis_of_sharp {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : AW15_ThresholdPolySharp) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint43.synthesis_of_AW15 hε0 hε1 hγ0 hγ W0 (sharp_to_gamma hγ0 h)

/-- Verdict record for Mint46. -/
theorem mint46_verdict : True := by trivial

#print axioms sharp_to_gamma
#print axioms sharp_of_recursive
#print axioms degree_closed_form
#print axioms geom_series_bound
#print axioms mint46_verdict

end Mint46

end FrontierB3bMint
