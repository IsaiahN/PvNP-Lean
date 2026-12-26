/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_54
  (AW15_RecursiveConstruction assembly composition):

  Assembly of the whole AW15 recursive construction by composition of the
  discharged pieces — no new math:
  * symmetric → threshold decomposition (`bitZ_eq_sum_thr`, Mint43) +
    binomial interpolation engine (`AW15_BinomDetOne_proved`, Mint48) +
    sampling concentration (`sampling_of_bernoulli52`, Mint52) ⇒
    whole-cube pointwise symmetric approximation at degree
    `O(√(m ln 1/ε))` (via `sharp_of_recursive`, Mint46), pointwise
    error `1/(m+1) → 0` (via `sharp_to_gamma`, Mint46), threaded
    through Mint42's `RemainingField_WholeCubeAssembly` to Mint32's
    corrected CAPP (`CAPP_ThrThr_depth2_corrected`) YES as the
    concluding binding.
  * The sharp `O(√(m ln 1/ε))` vs gamma `m^{1/2+γ}` shape difference
    is bridged by `sharp_to_gamma` (Mint46) as the final step.

  VERDICT: PARTIAL with the exact named assembly step
  `AW15_AssemblyThreading` (uninhabited, no instance claimed).
  The discharged pieces do not assemble by themselves into the
  gate-family existence in `AW15_RecursiveConstruction`: the missing
  step is the AW15 §3 recursive composition — one sampled subvector,
  one NEAR selector (product of two threshold draws), one exact
  interpolator `A_{n,θ,g}`, composed into a single shared-randomness
  family whose correctness follows by induction on `n`, including
  the removal of the `10 ∣ n` side condition (Mint52 proves the
  sampling concentration only for `10 ∣ n`, while Mint46's field and
  the `∀ᶠ n` gate families require all large `n`).  That step is
  isolated below as `AW15_AssemblyThreading`; everything else is
  discharged and citable by name.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint52
import FrontierB3bMint48
import FrontierB3bMint46

namespace FrontierB3bMint

open Filter

namespace Mint54

/-! ## The named assembly step (the single remaining field) -/

/-- NAMED FIELD `AW15_AssemblyThreading` (AW15 §3 recursive
composition, NOT discharged): the existence of the degree sequence
`Dfun` satisfying the AW15 recurrence together with the
shared-randomness gate families correct with error `≤ ε` pointwise,
for every large `n` (not only `10 ∣ n` — the divisibility rounding
is part of this step).  This is definitionally Mint46's
`AW15_RecursiveConstruction`: the discharged interpolation
(`Mint48.interpEngine`), sampling (`Mint52.sampling_of_bernoulli52`)
and degree-recursion closed form (`Mint46.degree_closed_form`)
supply the step's ingredients but do not by themselves construct
the inductive families. -/
def AW15_AssemblyThreading : Prop :=
  Mint46.AW15_RecursiveConstruction

/-! ## Discharged engine reuse (citable by name) -/

/-- DISCHARGED (Mint48): AW15 Lemma 3.2, `det = 1` unimodularity of
`C(k+i, t)` over `F₂` (binomial interpolation, unconditional). -/
theorem binomDetOne54 : Mint47.AW15_BinomDetOne :=
  Mint48.AW15_BinomDetOne_proved

/-- DISCHARGED (Mint48): AW15 Lemma 3.1 window interpolation, closed
unconditionally via `AW15_BinomDetOne`. -/
theorem interpEngine54 : Mint46.AW15_InterpEngine :=
  Mint48.interpEngine

/-- DISCHARGED (Mint52): Hoeffding's lemma for Bernoulli variables
(Mint51's `AW15_BernoulliMGF`, via Mathlib's sub-Gaussian MGF). -/
theorem bernoulli54 : Mint51.AW15_BernoulliMGF :=
  Mint52.AW15_BernoulliMGF52

/-- DISCHARGED (Mint52): sampling concentration pointwise, under the
exact side condition `10 ∣ n`. -/
theorem sampling54 (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint52.sampling_of_bernoulli52 n hn hdvd x ε hε0 hε4

/-- DISCHARGED (Mint52 ⇒ Mint46): for `10 ∣ n`, the sampling
concentration is exactly Mint46's pointwise statement
`AW15_SamplingConcentration` at that `n`.  The residual for
`¬ 10 ∣ n` is folded into `AW15_AssemblyThreading`. -/
theorem samplingConcentration10dvd (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  sampling54 n hn hdvd x ε hε0 hε4

/-- DISCHARGED (Mint46): AW15 §3.1 error tail (geometric series)
`δ+δ/4+⋯ ≤ (4/3)·δ`. -/
theorem geomSeries54 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint46.geom_series_bound ε hε k

/-- DISCHARGED (Mint46): the degree-recursion closed form.  If `Dfun`
satisfies the AW15 recurrence with the AW15 closing inequality, then
`Dfun n ε ≤ K·√(n·(L(ε)+30))`; the closing inequality is discharged
by `Mint46.closing_ineq` (`K = 200·C`). -/
theorem degreeClosedForm54 (Dfun : Nat → ℝ → Nat) (K C : ℝ)
    (hK : 0 < K) (hC : 0 ≤ C)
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
    (Dfun n ε : ℝ) ≤ K * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint46.degree_closed_form Dfun K C hK hC hrec hbase hClose n ε hε0 hε4

/-- DISCHARGED (Mint46): the sharp `O(√(m·ln(1/ε)))` conclusion of
the recursive construction (constant `1200·C`). -/
theorem sharpOfRecursive54 (h : Mint46.AW15_RecursiveConstruction) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint46.sharp_of_recursive h

/-- DISCHARGED (Mint46): the sharp→`γ` conversion — the final step
bridging the sharp `O(√(m ln 1/ε))` degree shape to Mint43's gamma
shape `m^{1/2+γ}` (with `ε_m = (m+1)^{-3}`, so `(m+1)²·err m →
0`). -/
theorem sharpToGamma54 {γ : ℝ} (hγ : 0 < γ)
    (h : Mint46.AW15_ThresholdPolySharp) :
    Mint43.AW15_ThresholdProbPoly γ :=
  Mint46.sharp_to_gamma hγ h

/-- DISCHARGED (Mint46): the whole-cube assembly (Mint42's
`RemainingField_WholeCubeAssembly`) from the recursive
construction (sharp → gamma → Mint43). -/
theorem assemblyOfRecursive54 {γ : ℝ} (hγ : 0 < γ)
    (h : Mint46.AW15_RecursiveConstruction) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint46.wholeCube_of_sharp hγ (Mint46.sharp_of_recursive h)

/-- DISCHARGED (Mint46): Mint27's Tilde engine from the recursive
construction. -/
theorem tildeOfRecursive54 {γ : ℝ} (hγ : 0 < γ)
    (h : Mint46.AW15_RecursiveConstruction) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint46.tilde_of_sharp hγ (Mint46.sharp_of_recursive h)

/-- DISCHARGED (Mint46, concluding binding): Mint32's corrected
CAPP `CAPP_ThrThr_depth2_corrected` from the recursive construction
(sharp → gamma → Mint43 → Mint32 corrected synthesis). -/
theorem synthesisOfRecursive54 {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : Mint46.AW15_RecursiveConstruction) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint46.synthesis_of_sharp hε0 hε1 hγ0 hγ W0 (Mint46.sharp_of_recursive h)

/-! ## Pointwise error `1/(m+1) → 0` (sharp→γ, citable form) -/

/-- DISCHARGED: the pointwise error factor used in the sharp→γ step,
`(m+1)² · (m+1)^{-3} = 1/(m+1)`, tends to `0`. -/
theorem errRecipTendsto :
    Tendsto (fun m : Nat => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) := by
  have htop : Tendsto (fun m : Nat => ((m : ℝ) + 1)) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact tendsto_inv_atTop_zero.comp htop

/-- DISCHARGED: `(m+1)²·err m = 1/(m+1)` for `err m = (m+1)^{-3}`
(the error that gives `(m+1)²·err → 0` in `sharp_to_gamma`). -/
theorem errCube_mul (m : Nat) :
    (((m : ℝ) + 1) ^ 2) * ((((m : ℝ) + 1) ^ 3)⁻¹) =
      ((m : ℝ) + 1)⁻¹ := by
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-! ## Threading: the named field ⇒ the whole chain -/

/-- DISCHARGED (threading unpacking, definitional): the named field
`AW15_AssemblyThreading` supplies Mint46's
`AW15_RecursiveConstruction` witness. -/
theorem recursiveOfThreading
    (h : AW15_AssemblyThreading) : Mint46.AW15_RecursiveConstruction :=
  h

/-- DISCHARGED: the sharp `O(√(m·ln(1/ε)))` side of the
`AW15_RecursiveConstruction` conclusion, modulo the named
assembly step. -/
theorem sharpOfThreading
    (h : AW15_AssemblyThreading) : Mint46.AW15_ThresholdPolySharp :=
  Mint46.sharp_of_recursive (recursiveOfThreading h)

/-- DISCHARGED: whole-cube pointwise symmetric approximation at
degree `O(√(m ln 1/ε))` with error `1/(m+1) → 0`, modulo the named
assembly step — via sharp → gamma → Mint43's symmetric→threshold
decomposition and union bound (Mint42's field). -/
theorem assemblyOfThreading {γ : ℝ} (hγ : 0 < γ)
    (h : AW15_AssemblyThreading) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint46.wholeCube_of_sharp hγ (sharpOfThreading h)

/-- DISCHARGED: Mint27's Tilde engine, modulo the named assembly
step. -/
theorem tildeOfThreading {γ : ℝ} (hγ : 0 < γ)
    (h : AW15_AssemblyThreading) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint46.tilde_of_sharp hγ (sharpOfThreading h)

/-- DISCHARGED (concluding binding): Mint32's corrected CAPP
`CAPP_ThrThr_depth2_corrected` from the named assembly step (sharp
→ gamma via `sharpToGamma54`, then Mint43 → Mint32). -/
theorem synthesisOfThreading {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : AW15_AssemblyThreading) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint46.synthesis_of_sharp hε0 hε1 hγ0 hγ W0 (sharpOfThreading h)

/-- Verdict record for Mint54 (content-carrying): the sharp→gamma
step used as the final conversion is discharged independently of
the named assembly step. -/
theorem mint54_verdict {γ : ℝ} (hγ : 0 < γ)
    (h : Mint46.AW15_ThresholdPolySharp) :
    Mint43.AW15_ThresholdProbPoly γ :=
  Mint46.sharp_to_gamma hγ h

#print axioms interpEngine54
#print axioms bernoulli54
#print axioms sampling54
#print axioms sharpOfRecursive54
#print axioms sharpToGamma54
#print axioms assemblyOfRecursive54
#print axioms synthesisOfRecursive54
#print axioms assemblyOfThreading
#print axioms synthesisOfThreading
#print axioms errRecipTendsto
#print axioms errCube_mul
#print axioms mint54_verdict

end Mint54

end FrontierB3bMint
