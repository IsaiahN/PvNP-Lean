/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_71
  (`CorrectedBudget70` attempt — the probabilistic sharp form,
  Mint46 `AW15_ThresholdPolySharp`):

  WHAT THIS MINT DOES (PARTIAL with one named sub-field):

  Mint70 refuted the *exact* full-range route to the AW15
  `O(√(m ln 1/ε))` degree budget and named the corrected
  (probabilistic) hypothesis `CorrectedBudget70`.  This mint
  attempts that corrected form and interfaces everything that
  can be discharged in one loop:

  * (a) Randomized family construction, CLOSED except the core.
    The sample + NEAR + interpolated per-bit gates one-step
    composition is isolated as the single named field
    `SharpProbabilisticConstruction71 := Mint57.AW15_AssemblyThreading_core`
    — the AW15 §3 recursive one-step correctness (sampling tail +
    NEAR window + exact interpolation threaded pointwise over the
    whole cube).  Everything around it is discharged here and
    citable from this file: sampling for all `n` (`sampling_all_n71`,
    via Mint57's `10 ∣ n` removal from Mint52's Bernoulli MGF),
    Hoeffding (`hoeffding71`), the NEAR selector eval/degree
    (`near_eval71`, `near_comp_degree71`), the interpolation engine
    (`interp_engine71`, Mint48 via Mint57), the threading induction
    (`recursive71_of_construction`, Mint57's strong induction on `n`
    where the core is used as the step), and Mint46's recursion /
    degree closed form / stage / error bound machinery.

  * (b) Degree accounting within the sharp budget, DISCHARGED.
    `degree_closed_form71` (Mint57, with Mint46 `closing_ineq`
    discharged at `K = 200·C`) and `corrected71_of_construction` /
    `sharp71_of_construction` (degree `1200·C·√(m ln(1/ε))` via
    Mint46 `sharp_of_recursive`).  Mint70's refutation boundary is
    reproved as interface: `exact_lower_bound71` (exact degree
    `= n` for `thrBit 1`), `subwindow71` (degree `= r − 1` is the
    *window* width), `sqrt_impossible71` (no exact gate meets the
    `√` budget).  Below the `√` line exact is impossible, so the
    probabilistic error — not exactness — is the target, and the
    sharp probabilistic family does not contradict Mint70: its
    hypothesis is a `≥ 1 − ε` good fraction per `x`, never the
    `∀ x` exactness that Mint70 refutes.

  * (c) Error additivity into Mint42's whole-cube assembly wiring,
    DISCHARGED modulo the named field.
    `geom_series71` / `tail_absorb71` (Mint46's `δ+δ/4+⋯ ≤ (4/3)δ`
    recurrence error), `union_bound71` / `per_bit71` /
    `per_bit_tends_zero71` (Mint49's `(m+1)²` bad-event additivity),
    `gamma71_of_construction` (sharp → gamma), and
    `assembly71_of_construction` (Mint42's
    `RemainingField_WholeCubeAssembly`), `tilde71_of_construction`,
    `synthesis71_of_construction`, threading into Mint42's field.

  Verdict: PARTIAL with named sub-field
  `SharpProbabilisticConstruction71` (the Mint57 one-step core).
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint70
import FrontierB3bMint57
import FrontierB3bMint52
import FrontierB3bMint49

open Filter

namespace FrontierB3bMint

namespace Mint71

/-! ## The single named sub-field (a) -/

/-- NAMED FIELD `SharpProbabilisticConstruction71` (NOT discharged):
the AW15 §3 one-step recursive composed family — sample + NEAR +
interpolated per-bit gates threaded pointwise over the whole cube.
Definitionally Mint57's `AW15_AssemblyThreading_core`: degree
sequence `Dfun` satisfying the AW15 recurrence/base bounds, exact
base families for `n < 10`, and the one-step composition (from a
correct family at `n/10` with error `ε/4` to a correct
shared-randomness family at `n` with error `ε`, degree `≤ Dfun n ε`).
Its ingredients are all discharged below; the threaded pointwise
correctness of the composed family is the part exceeding this loop.
This is exactly Mint70's `CorrectedBudget70`
(`Mint46.AW15_ThresholdPolySharp`) in its recursive form. -/
def SharpProbabilisticConstruction71 : Prop :=
  Mint57.AW15_AssemblyThreading_core

/-- The named field is definitionally Mint57's core. -/
theorem construction71_iff_core :
    SharpProbabilisticConstruction71 ↔ Mint57.AW15_AssemblyThreading_core :=
  Iff.rfl

/-- Mint70's corrected hypothesis is Mint46's sharp probabilistic
statement — the conclusion of the named field below. -/
theorem corrected71_iff_sharp :
    Mint70.CorrectedBudget70 ↔ Mint46.AW15_ThresholdPolySharp :=
  Mint70.corrected_budget70_iff

/-! ## (a) Sampling closed interface (Mint52 Bernoulli MGF) -/

/-- DISCHARGED (Hoeffding, Bernoulli form — Mint52's headline):
`(1−μ)·exp(−λμ) + μ·exp(λ(1−μ)) ≤ exp(λ²/8)` for `μ ∈ [0,1]`. -/
theorem bernoulli71 (μ lam : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (1 - μ) * Real.exp (-lam * μ) + μ * Real.exp (lam * (1 - μ)) ≤
      Real.exp (lam ^ 2 / 8) :=
  Mint52.bernoulli_mgf μ lam hμ0 hμ1

/-- DISCHARGED (Mint52's field in Mint51's exact form). -/
theorem bernoulli_field71 : Mint51.AW15_BernoulliMGF :=
  Mint52.AW15_BernoulliMGF52

/-- DISCHARGED (Mint49 Hoeffding bound, unconditional — Mint57). -/
theorem hoeffding71 : Mint49.AW15_HoeffdingBound :=
  Mint57.hoeffding57

/-- DISCHARGED (sampling concentration for all `n ≥ 10`, Mint57's
`10 ∣ n` removal via `s = ⌈n/10⌉`): sampled subvector mean below
`w − a/√n` with fraction `≤ ε/4`. -/
theorem sampling_all_n71 (n : Nat) (hn : 10 ≤ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (Mint57.ceilDiv10 n) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((Mint57.ceilDiv10 n : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (Mint57.ceilDiv10 n)) ≤ ε / 4 :=
  Mint57.sampling57_all_n n hn x ε hε0 hε4

/-- DISCHARGED (Mint52 recovered for `10 ∣ n`): the `⌈n/10⌉` form
reduces to Mint52's `n/10` sampling statement. -/
theorem sampling_dvd71 (n : Nat) (hn : 10 ≤ n) (hdvd : 10 ∣ n)
    (x : Fin n → Bool) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (((Finset.univ : Finset (Fin (n / 10) → Fin n)).filter
      (fun σ => (Mint46.sampleWeight x σ : ℝ) / ((n / 10 : Nat) : ℝ) ≤
        (Mint43.weight x : ℝ) / n -
          (Real.sqrt 10 * Real.sqrt (Real.log (1 / ε))) / Real.sqrt n)).card : ℝ) /
      ((n : ℝ) ^ (n / 10)) ≤ ε / 4 :=
  Mint57.sampling57_recovers_dvd n hn hdvd x ε hε0 hε4

/-! ## (a) NEAR selector + interpolation engine -/

/-- DISCHARGED (NEAR eval: selector computes `(1+A)·B` — Mint46). -/
theorem near_eval71 {ι : Type*} [DecidableEq ι] (A B : PolyF2Gate ι) (v : ι → ZMod 2) :
    (Mint46.nearGate A B).eval v = (1 + A.eval v) * B.eval v :=
  Mint46.eval_nearGate A B v

/-- DISCHARGED (NEAR degree ≤ 2D — Mint46). -/
theorem near_degree71 {ι : Type*} [DecidableEq ι] {A B : PolyF2Gate ι} {D : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) :
    (Mint46.nearGate A B).DegreeBound (2 * D) :=
  Mint46.deg_nearGate hA hB

/-- DISCHARGED (composed one-step degree `≤ 2D + r` — Mint57). -/
theorem near_comp_degree71 {ι : Type*} [DecidableEq ι]
    {A B G : PolyF2Gate ι} {D r : Nat}
    (hA : A.DegreeBound D) (hB : B.DegreeBound D) (hG : G.DegreeBound r) :
    (Mint27.gateMul (Mint46.nearGate A B) G).DegreeBound (2 * D + r) :=
  Mint57.nearCompDegree57 hA hB hG

/-- DISCHARGED (window interpolation engine — Mint48 via Mint57,
unconditional). -/
theorem interp_engine71 : Mint46.AW15_InterpEngine :=
  Mint57.interpDegree57

/-! ## (b) Degree accounting within the sharp budget -/

/-- DISCHARGED (degree-recursion closed form with the closing
inequality discharged by `Mint46.closing_ineq`, `K = 200·C` — Mint57). -/
theorem degree_closed_form71 (Dfun : Nat → ℝ → Nat) (C : ℝ)
    (hC : 0 < C)
    (hrec : ∀ (n : Nat) (ε : ℝ), 10 ≤ n → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ 3 * (Dfun (n / 10) (ε / 4) : ℝ) +
        C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (hbase : ∀ (n : Nat) (ε : ℝ), n < 10 → 0 < ε → ε < 1 / 4 →
      (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)))
    (n : Nat) (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    (Dfun n ε : ℝ) ≤ (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint57.degree_closed_form57 Dfun C hC hrec hbase n ε hε0 hε4

/-- DISCHARGED (closing inequality itself — Mint46, `K = 200·C`). -/
theorem closing_ineq71 (C : ℝ) (hC : 0 < C) (n : Nat) (hn : 10 ≤ n)
    (ε : ℝ) (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    3 * (200 * C) * Real.sqrt (((n / 10 : Nat) : ℝ) * (Real.log (1 / ε) + Real.log 4 + 30)) +
      C * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) ≤
    (200 * C) * Real.sqrt ((n : ℝ) * (Real.log (1 / ε) + 30)) :=
  Mint46.closing_ineq C hC n hn ε hε0 hε4

/-- DISCHARGED (Mint70's refutation boundary, interface):
exact full-range degree is `n` — the sharp probabilistic family
carries error `ε > 0`, so this exact lower bound does not apply to
it and is not contradicted by it. -/
theorem exact_lower_bound71 (n : Nat) (hn : 1 ≤ n)
    (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat) (hdeg : G.DegreeBound D)
    (hexact : ∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) :
    n ≤ D :=
  Mint70.exact_degree_ge_n70 n hn G D hdeg hexact

/-- DISCHARGED (Mint70 subwindow budget): degree `r − 1` is the
window width — the sharp budget is met by sampling a narrow window,
never by an exact full-range gate. -/
theorem subwindow71 (n r k : Nat) (hr : 0 < r) (c : Fin r → ZMod 2) :
    ∃ G : PolyF2Gate (Fin n × Fin 2), G.DegreeBound (r - 1) ∧
      ∀ (x : Fin n → Bool) (i : Fin r), Mint43.weight x = k + i.val →
        G.eval (oneHotVec x) = c i :=
  Mint70.subwindow_interp70 n r k hr c

/-- DISCHARGED (Mint70: no exact gate meets the `√` budget,
eventually) — hence the target must be probabilistic error. -/
theorem sqrt_impossible71 {C : ℝ} (hC : 0 < C) {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε < 1 / 4) :
    ∀ᶠ (n : Nat) in atTop,
      ¬ ∃ (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat),
        G.DegreeBound D ∧
        (∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) ∧
        (D : ℝ) ≤ C * Real.sqrt ((n : ℝ) * Real.log (1 / ε)) :=
  Mint70.exact_family_sqrt_impossible70 hC hε0 hε4

/-- DISCHARGED (sharp `O(√(m ln(1/ε)))` budget from Mint46's
recursion — Mint46 `sqrt_add_thirty_le` absorbs the `+30` slack). -/
theorem sharp71_of_recursive (h : Mint46.AW15_RecursiveConstruction) :
    Mint46.AW15_ThresholdPolySharp :=
  Mint46.sharp_of_recursive h

/-! ## (c) Error additivity -/

/-- DISCHARGED (AW15 §3.1 error tail — Mint46):
`δ+δ/4+⋯+δ/4^{k-1} ≤ (4/3)·δ`. -/
theorem geom_series71 (ε : ℝ) (hε : 0 ≤ ε) (k : Nat) :
    (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε :=
  Mint46.geom_series_bound ε hε k

/-- DISCHARGED (union bound over `k` bad events — Mint49). -/
theorem union_bound71 (k n s : Nat) (hn : 0 < n) (B : Fin k → Finset (Fin s → Fin n)) (δ : ℝ)
    (hB : ∀ i, ((B i).card : ℝ) / ((n : ℝ) ^ s) ≤ δ) :
    (((Finset.univ.biUnion B).card : ℝ) / ((n : ℝ) ^ s)) ≤ k * δ :=
  Mint49.union_bound_finset k n s hn B δ hB

/-- DISCHARGED (per-bit error plug: `(m+1)²·(m+1)^{-3} = 1/(m+1)` — Mint49). -/
theorem per_bit71 (m : Nat) :
    ((m + 1 : Nat) : ℝ) ^ 2 * ((((m : ℝ) + 1) ^ 3))⁻¹ = 1 / ((m : ℝ) + 1) :=
  Mint49.per_bit_error_plug m

/-- DISCHARGED (per-bit pointwise error tends to `0` — Mint49). -/
theorem per_bit_tends_zero71 :
    Tendsto (fun m : Nat => ((m : ℝ) + 1)⁻¹) atTop (nhds 0) :=
  Mint49.per_bit_error_tends_zero

/-! ## Threading: the named field ⇒ the whole sharp chain -/

/-- DISCHARGED (threading induction): the named field yields
Mint46's recursive construction (Mint57 strong induction on `n`). -/
theorem recursive71_of_construction
    (h : SharpProbabilisticConstruction71) : Mint46.AW15_RecursiveConstruction :=
  Mint57.recursive_of_core57 h

/-- DISCHARGED: named field ⇒ sharp AW15 / Mint70's corrected
hypothesis (degree `1200·C·√(m ln(1/ε))`, pointwise error `≤ ε`). -/
theorem sharp71_of_construction
    (h : SharpProbabilisticConstruction71) : Mint46.AW15_ThresholdPolySharp :=
  Mint57.sharp_of_core57 h

/-- DISCHARGED: named field ⇒ Mint70's `CorrectedBudget70`. -/
theorem corrected71_of_construction
    (h : SharpProbabilisticConstruction71) : Mint70.CorrectedBudget70 :=
  Mint70.sharp_of_recursive70 (recursive71_of_construction h)

/-- DISCHARGED: named field ⇒ Mint43 gamma form. -/
theorem gamma71_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : SharpProbabilisticConstruction71) :
    Mint43.AW15_ThresholdProbPoly γ :=
  Mint57.gamma_of_core57 hγ h

/-- DISCHARGED (Mint42 wiring): named field ⇒ whole-cube assembly. -/
theorem assembly71_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : SharpProbabilisticConstruction71) :
    Mint42.RemainingField_WholeCubeAssembly γ :=
  Mint57.assembly_of_core57 hγ h

/-- DISCHARGED: whole-cube assembly ⇒ Mint33 symmetric threshold
bits (Mint42 wiring). -/
theorem symm71_of_assembly (γ : ℝ)
    (h : Mint42.RemainingField_WholeCubeAssembly γ) :
    Mint33.RemainingField_SymmThresholdBits γ :=
  Mint42.symmThresholdBits_of_assembly γ h

/-- DISCHARGED: named field ⇒ Mint27 Tilde engine. -/
theorem tilde71_of_construction {γ : ℝ} (hγ : 0 < γ)
    (h : SharpProbabilisticConstruction71) :
    Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ :=
  Mint57.tilde_of_core57 hγ h

/-- DISCHARGED: named field ⇒ Mint32 corrected CAPP. -/
theorem synthesis71_of_construction {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (W0 : Nat) (h : SharpProbabilisticConstruction71) :
    Mint32.CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint57.synthesis_of_core57 hε0 hε1 hγ0 hγ W0 h

/-- Verdict record for Mint71 (content-carrying): the discharged
engines (sampling + interp + error tail + exact bound + sharp
budget) without assuming the named field. -/
theorem mint71_verdict :
    Mint49.AW15_HoeffdingBound ∧
    Mint46.AW15_InterpEngine ∧
    (∀ (ε : ℝ), 0 ≤ ε → ∀ (k : Nat),
      (∑ i ∈ Finset.range k, (1 / 4 : ℝ) ^ i * ε) ≤ (4 / 3) * ε) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (G : PolyF2Gate (Fin n × Fin 2)) (D : Nat),
      G.DegreeBound D →
      (∀ (x : Fin n → Bool), G.eval (oneHotVec x) = Mint43.thrBit 1 x) → n ≤ D) ∧
    (SharpProbabilisticConstruction71 → Mint46.AW15_ThresholdPolySharp) :=
  ⟨Mint57.hoeffding57, Mint57.interpDegree57,
    fun ε hε k => Mint46.geom_series_bound ε hε k,
    fun n hn G D hdeg hexact => Mint70.exact_degree_ge_n70 n hn G D hdeg hexact,
    fun h => Mint57.sharp_of_core57 h⟩

#print axioms bernoulli71
#print axioms hoeffding71
#print axioms sampling_all_n71
#print axioms near_comp_degree71
#print axioms interp_engine71
#print axioms degree_closed_form71
#print axioms exact_lower_bound71
#print axioms sqrt_impossible71
#print axioms sharp71_of_recursive
#print axioms geom_series71
#print axioms union_bound71
#print axioms recursive71_of_construction
#print axioms assembly71_of_construction
#print axioms mint71_verdict

end Mint71

end FrontierB3bMint
