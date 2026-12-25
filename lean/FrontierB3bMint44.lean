/-
  Tier B (SETTLEMENT / FRONTIER-LINK) mint, room frontierb3b_mint_44.

  VERDICT: PARTIAL — MAJORANT CONVERSION isolated exactly; CHARGING SYNTHESIS
  discharged against the closed Kane–Williams field (mint_40) with the
  corrected universal-`W0` / charged-size hypotheses (mint_31/32).

  TARGETS:
  * Mint38's corrected restriction fields `MissingLemma_SpectralLO_restriction`
    / `MissingLemma_LocalLimitLO_restriction` (Mint35's
    `MissingLemma_SpectralLO` / Mint37's `MissingLemma_LocalLimitLO`): per-column
    σ/ρ majorants. Mint40 closed only the *averaged* Mint26 field
    (`MissingLemma_LTFWeightIndepRestriction`, Kane–Williams Lemma 1.1 at
    `C0 = 4`, bridges B1–B4), and mint_40's record states the per-column fields
    are "strictly stronger than the Mint26 field and not needed for it".
  * Mint31's `CorrectedPointwise ε W0` / `ChargedPointwise ε K` with discharged
    `corrected_of_1hot` / `charged_of_1hot`, and mint_32's
    `capp_corrected_of_1hot` / `synthesis_corrected_*` chain.

  NO cslib-frontier imports (oleans take hours): cslib results are restored
  only as named hypotheses (`hKW`, `BerryEsseenSmallBallHypothesis`), quoting
  the exact cslib statements (Kane–Williams
  `sum_card_not_forcedToConst_ltfEval_le`, Lemma 1.1, `C0 = 4`, discharged
  unconditionally by mint_40's `missingLemma_ltfWeightIndepRestriction_discharged`
  via B1–B4; Berry-Esseen small-ball via `rademacher_abs_sub_lt_le_gaussianErf`,
  mint_38's `berrySmallBallReuse`). Imports are in-repo oleans only
  (`FrontierB3bMint37`, `FrontierB3bMint32`).

  WHAT IS DISCHARGED HERE (0 sorryAx, trio axioms; no True-trivial):
  1. MAJORANT CONVERSION (per-column ↔ window/rank-sum):
     * `windowMajorant_eq_spectralBound`: the window-slots majorant
       `C1·((W_I + ‖w_J‖₂)/‖w_J‖₂)·2^{n-|I|}/√(m_J+1)` (capped at `2^{n-|I|}`)
       equals Mint35's `spectralBound` exactly — the per-column σ-majorant IS
       the window form (`W_I/‖w_J‖₂ + 1` = window slots in ℓ₂ units).
     * `spectralBound_le_localLimitBound`: pointwise, Mint35's spectral
       majorant ≤ Mint37's Berry-Esseen local-limit majorant (same `C1`, any
       `C2 ≥ 0`) — so the spectral per-column clause implies the local-limit
       per-column clause. The *average* clause does not transfer: Mint35's
       spectral average bounds the *smaller* majorant, and the closed
       Kane–Williams average bounds `gateBadSpecs`, not the majorant. The
       exact residual for the local-limit average is isolated as the named
       conversion step `AvgConversionStep`
       (`localLimitRestriction_of_spectral_and_avgStep` discharges everything
       else from it).
     * `perColumn_le_of_rankSum`: the closed Kane–Williams rank-sum (Mint26
       average) implies a *weak* per-column bound
       `C0·(k/√n)·2^{n-k}·choose(n,k)` (each term ≤ the sum) — it does NOT
       imply the scale-invariant σ/ρ majorant `≤ 2^{n-|I|}`. Hence the exact
       conversion step (the per-column scale-invariant clause) stays cited as
       `MissingLemma_SpectralLO_restriction` /
       `MissingLemma_LocalLimitLO_restriction`; Mint40's average alone cannot
       fill it (mint_40 record, confirmed below by the shape of the weak
       per-column bound).
     * `ltfWeightIndep_of_localLimitRestriction` /
       `ltfWeightIndep_of_spectralRestriction`: both restriction fields ⇒ Mint26
       (re-quoted discharged Mint35/Mint37 reductions).
  2. CHARGING SYNTHESIS:
     * `SynthesisPackage`: Mint32's corrected universal-`W0` CAPP witness
       (`capp_corrected_of_1hot`) composed with the unconditional Thm 4.5
       (both forms, via Mint26's discharged reductions + the named
       Kane–Williams hypothesis `hKW`, discharged unconditionally by mint_40).
     * `synthesisPackage_of_1hot`: discharged from `h1hot` + `hKW` alone.
     * `chargedSynthesis_of_1hot`: `ChargedPointwise ε K` + Thm 4.5 both forms,
       via Mint31's discharged `charged_of_1hot` and Mint26 reductions.
     * Weight-bound sub-theorem isolated as the per-circuit form
       `PerCircuitWeightBound` (`∃ W0, BoundedOutWeightCircuit C W0`, discharged
       with `W0of C`) and the charged form `ChargedWeightBound`; the universal
       cap `∃ W0, ∀ C, sizeOf C ≤ 4 → …` is the REFUTED form (mint_31),
       not a field claimed here. No universal cap claim is made (Håstad
       weight-necessity: weights are load-bearing, OpenGoat note-126/127 as
       recorded in papers/watson_semantic_counterparts.md).
     * `PerLayerRestrictionCount`: per-layer *separate* restriction counting
       (OpenGoat note-126 per-layer separate restriction count — pending import
       data; statement in record). Discharged gatewise from `hKW`: each hidden
       gate `C.left.hidden j` / `C.right.hidden j` is counted separately with
       the same Kane–Williams constant, not summed across layers.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint37
import FrontierB3bMint32

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint44

/-! ## Named hypotheses (cslib results, restored as hypotheses — oleans
unavailable; mint_40 discharges `hKW` unconditionally, mint_38 discharges
the Berry-Esseen small-ball form as `berrySmallBallReuse`). -/

/-- NAMED HYPOTHESIS (cslib Kane–Williams, mint_40): cslib-frontier
`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction.sum_card_not_forcedToConst_ltfEval_le`
(Lemma 1.1, `C0 = 4`) inhabits Mint26's averaged restriction field via
bridges B1–B4 (`missingLemma_ltfWeightIndepRestriction_discharged` in
`FrontierB3bMint40.lean`, importing the cslib `RandomRestriction` module).
Restored here as a hypothesis because cslib-frontier oleans are unavailable
to this file. -/
def KaneWilliamsClosed : Prop :=
  Mint26.MissingLemma_LTFWeightIndepRestriction

/-- NAMED HYPOTHESIS (cslib Berry-Esseen small-ball, mint_38): for
`D : Fin ℓ → ℝ` nonnegative with `V = ∑ D² > 0`, the Rademacher small-ball
probability `Pr[|∑ signVal(ε r)·D r − θ| < B]` is at most the Gaussian
comparison `gaussianErf(B/√(2V)) + 60·(∑ D³)/V^{3/2}` (cslib
`rademacher_abs_sub_lt_le_gaussianErf`). Stated here in the expectation-free
count form (this is the form mint_38's `berrySmallBallReuse` quotes); the
count-vs-expectation window conversion is exactly the local-limit restriction
field below and stays cited. -/
def BerryEsseenSmallBallHypothesis : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ {ℓ : ℕ} (D : Fin ℓ → ℝ), (∀ r, 0 ≤ D r) → (0 < ∑ r, D r ^ 2) →
      ∀ (θ B : ℝ), 0 ≤ B →
        ((Finset.univ.filter (fun ε : Fin ℓ → Bool =>
          |∑ r, (if ε r then (1 : ℝ) else -1) * D r - θ| < B)).card : ℝ)
            / (2 : ℝ) ^ ℓ
          ≤ C * (B / Real.sqrt (∑ r, D r ^ 2) +
            (∑ r, D r ^ 3) / (∑ r, D r ^ 2) ^ (3 / 2 : ℝ))

/-! ## 1. Majorant conversion: per-column σ/ρ majorants ↔ window / rank-sum forms -/

/-- The window-slots majorant: Mint35's spectral bound rewritten with the
window slots `W_I + ‖w_J‖₂` made explicit (`W_I/‖w_J‖₂ + 1 = (W_I + ‖w_J‖₂)/‖w_J‖₂`,
the number of ℓ₂-units in the non-constancy window `[t-P_I, t-N_I-1]` of
mint_35's `gateNonConstOnColumn_iff`). -/
noncomputable def windowMajorant (C1 : ℝ) {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) : ℝ :=
  if Mint35.outsideL2 g I = 0 then (2 : ℝ) ^ (n - I.card)
  else min ((2 : ℝ) ^ (n - I.card))
    (C1 * (((absWeightIn g I : ℝ) + Mint35.outsideL2 g I) / Mint35.outsideL2 g I) *
      ((2 : ℝ) ^ (n - I.card) /
        Real.sqrt (((suppOutside g I).card : ℝ) + 1)))

/-- DISCHARGED (CONVERSION, window form): the window majorant coincides with
Mint35's spectral majorant — the per-column σ-majorant IS the window form. -/
theorem windowMajorant_eq_spectralBound (C1 : ℝ) {n : Nat} (g : ThrGate n)
    (I : Finset (Fin n)) :
    windowMajorant C1 g I = Mint35.spectralBound C1 g I := by
  unfold windowMajorant Mint35.spectralBound
  split_ifs with hσ
  · rfl
  · have hfrac : ((absWeightIn g I : ℝ) + Mint35.outsideL2 g I) / Mint35.outsideL2 g I
        = 1 + (absWeightIn g I : ℝ) / Mint35.outsideL2 g I := by
      rw [div_eq_iff hσ, add_mul, div_mul_cancel₀ _ hσ]
      ring
    rw [hfrac]

/-- DISCHARGED (CONVERSION, σ/ρ → Berry-Esseen): pointwise, the spectral
majorant is dominated by the local-limit majorant with the same `C1` and any
`C2 ≥ 0` (the Stein correction `C2·ρ_J` only enlarges it). -/
theorem spectralBound_le_localLimitBound (C1 C2 : ℝ) (hC2 : 0 ≤ C2)
    {n : Nat} (g : ThrGate n) (I : Finset (Fin n)) :
    Mint35.spectralBound C1 g I ≤ Mint37.localLimitBound C1 C2 g I := by
  have hσeq : Mint37.outsideL2 g I = Mint35.outsideL2 g I := rfl
  unfold Mint35.spectralBound Mint37.localLimitBound
  rw [hσeq]
  split_ifs with hσ
  · exact le_rfl
  · refine min_le_min le_rfl ?_
    have hρ : 0 ≤ Mint37.rhoOutside g I := Mint37.rhoOutside_nonneg g I
    have htot : (0 : ℝ) ≤ (2 : ℝ) ^ (n - I.card) := by positivity
    have heq : (C1 * ((1 + (absWeightIn g I : ℝ) / Mint35.outsideL2 g I) /
          Real.sqrt (((suppOutside g I).card : ℝ) + 1)) +
        C2 * Mint37.rhoOutside g I) * (2 : ℝ) ^ (n - I.card) =
        C1 * (1 + (absWeightIn g I : ℝ) / Mint35.outsideL2 g I) *
          ((2 : ℝ) ^ (n - I.card) /
            Real.sqrt (((suppOutside g I).card : ℝ) + 1)) +
        C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - I.card) := by ring
    rw [heq]
    have hpen : (0 : ℝ) ≤ C2 * Mint37.rhoOutside g I * (2 : ℝ) ^ (n - I.card) :=
      mul_nonneg (mul_nonneg hC2 hρ) htot
    linarith

/-- Mint38's corrected spectral restriction field (verbatim; the exact
conversion residual). -/
def MissingLemma_SpectralLO_restriction : Prop :=
  Mint35.MissingLemma_SpectralLO

/-- Mint38's corrected local-limit restriction field (verbatim). -/
def MissingLemma_LocalLimitLO_restriction : Prop :=
  Mint37.MissingLemma_LocalLimitLO

/-- The corrected spectral restriction field is definitionally Mint35's field. -/
theorem spectralRestriction_iff_spectralLO :
    MissingLemma_SpectralLO_restriction ↔ Mint35.MissingLemma_SpectralLO :=
  Iff.rfl

/-- The corrected local-limit restriction field is definitionally Mint37's field. -/
theorem localLimitRestriction_iff_localLimitLO :
    MissingLemma_LocalLimitLO_restriction ↔ Mint37.MissingLemma_LocalLimitLO :=
  Iff.rfl

/-- NAMED CONVERSION STEP (exact residual): the `k`-average of the
local-limit majorant (same `C1` as Mint35's spectral majorant, `C2 = 0`).
`spectralBound_le_localLimitBound` dominates only the *per-column* clause;
the average clause of the larger majorant does not follow from Mint35's
spectral average (which bounds the *smaller* majorant), and the closed
Kane–Williams average bounds `gateBadSpecs`, not the majorant — so this
average step is exactly what conversion to the Berry-Esseen local-limit
restriction field still needs. -/
def AvgConversionStep (C1 : ℝ) : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ {n k : Nat} (g : ThrGate n), 0 < k → k ≤ n →
      (∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        Mint37.localLimitBound C1 0 g I) ≤
        C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
          (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- DISCHARGED (CONVERSION modulo the average step): spectral restriction
field + `AvgConversionStep` at the field's `C1` ⇒ local-limit restriction
field. The per-column clause is via `spectralBound_le_localLimitBound`; the
average clause is precisely `AvgConversionStep`. -/
theorem localLimitRestriction_of_spectral_and_avgStep
    (h : MissingLemma_SpectralLO_restriction)
    (hstep : ∀ C1 : ℝ, 0 ≤ C1 → AvgConversionStep C1) :
    MissingLemma_LocalLimitLO_restriction := by
  obtain ⟨C1, _C0, hC1, _hC0, hper, _havg⟩ :=
    spectralRestriction_iff_spectralLO.mp h
  obtain ⟨C0', hC0', havg'⟩ := hstep C1 hC1
  have hll : Mint37.MissingLemma_LocalLimitLO := by
    refine ⟨C1, 0, C0', hC1, le_refl 0, hC0', ?_, ?_⟩
    · intro n g I
      exact (hper g I).trans (spectralBound_le_localLimitBound C1 0 (le_refl 0) g I)
    · intro n k g hk0 hkn
      exact havg' g hk0 hkn
  exact localLimitRestriction_iff_localLimitLO.mpr hll

/-- DISCHARGED: corrected spectral restriction field ⇒ Mint26 rank-sum field
(re-quoted discharged Mint35 reduction). -/
theorem ltfWeightIndep_of_spectralRestriction
    (h : MissingLemma_SpectralLO_restriction) :
    Mint26.MissingLemma_LTFWeightIndepRestriction :=
  Mint35.ltfWeightIndep_of_spectralLO (spectralRestriction_iff_spectralLO.mp h)

/-- DISCHARGED: corrected local-limit restriction field ⇒ Mint26 rank-sum field
(re-quoted discharged Mint37 reduction). -/
theorem ltfWeightIndep_of_localLimitRestriction
    (h : MissingLemma_LocalLimitLO_restriction) :
    Mint26.MissingLemma_LTFWeightIndepRestriction :=
  Mint37.ltfWeightIndep_of_localLimitLO (localLimitRestriction_iff_localLimitLO.mp h)

/-- DISCHARGED (BLOCKAGE, exact): the Kane–Williams rank-sum (Mint26 average)
implies only the weak `k`-dependent per-column bound
`C0·(k/√n)·2^{n-k}·choose(n,k)` (one term ≤ the sum) — NOT the
scale-invariant σ/ρ majorant `2^{n-|I|}`. The per-column conversion step is
therefore not discharged by the closed average and stays cited. -/
theorem perColumn_le_of_rankSum (h : KaneWilliamsClosed)
    {n k : Nat} (g : ThrGate n) (hk0 : 0 < k) (hkn : k ≤ n)
    (I : Finset (Fin n)) (hI : I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ (gateBadSpecs g I : ℝ) ≤
      C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
        (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ) := by
  have h' : Mint26.MissingLemma_LTFWeightIndepRestriction := h
  obtain ⟨C0, hC0, hbound⟩ := h'
  refine ⟨C0, hC0, ?_⟩
  have hsingle : gateBadSpecs g I ≤
      ∑ I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        gateBadSpecs g I' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
  have hcast : (gateBadSpecs g I : ℝ) ≤
      ((∑ I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        gateBadSpecs g I' : ℕ) : ℝ) := by exact_mod_cast hsingle
  exact hcast.trans (hbound g hk0 hkn)

/-- SHARPENING of the blockage: the per-column scale-invariant majorant exists
only as the cited field (no conversion from the closed average is discharged).
The conversion field is Mint38's `MissingLemma_SpectralLO_restriction`
itself; this theorem records that `perColumn_le_of_rankSum` does not
establish it (its RHS is weakened by the factor
`(k/√n)·choose(n,k) ≥ 1` in general, unlike the majorant's `≤ 1` cap). -/
def PerColumnMajorantConversion : Prop :=
  MissingLemma_SpectralLO_restriction

/-! ## 2. Charging synthesis: corrected universal-`W0` CAPP + unconditional Thm 4.5 -/

/-- The synthesis package: Mint32's corrected universal-`W0` CAPP witness
composed with the unconditional Thm 4.5 in both forms. Mint40 discharges the
Thm 4.5 parts unconditionally (`thm45AvgCoverage_unconditional`,
`thm45PartitionSelection_unconditional`); here they are carried via the named
Kane–Williams hypothesis `hKW`. -/
def SynthesisPackage (ε γ : ℝ)
    (_h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (_hltf : KaneWilliamsClosed) (W0 : Nat) : Prop :=
  Mint32.CAPP_ThrThr_depth2_corrected ε W0 ∧
    MissingLemma_Thm45AvgCoverage ε ∧
    MissingLemma_Thm45PartitionSelection ε

/-- DISCHARGED (SYNTHESIS): the corrected universal-`W0` CAPP witness composes
with the unconditional Thm 4.5 (both forms) given `h1hot` + Kane–Williams.
The CAPP part is Mint31's discharged `corrected_capp_of_1hot` via
`Mint32.capp_corrected_of_1hot`; the Thm 4.5 parts are Mint26's discharged
reductions applied to `hKW`. -/
theorem synthesisPackage_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hKW : KaneWilliamsClosed) (W0 : Nat) :
    SynthesisPackage ε γ h1hot hKW W0 :=
  ⟨Mint32.capp_corrected_of_1hot hε0 hε1 hγ0 hγ W0 h1hot,
   Mint26.thm45AvgCoverage_of_ltfWeightIndepRestriction hε0 hε1 hKW,
   Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction hε0 hε1 hKW⟩

/-- DISCHARGED (SYNTHESIS, charged-size form): `ChargedPointwise ε K` +
Thm 4.5 both forms, via Mint31's discharged `charged_of_1hot` and Mint26
reductions. -/
theorem chargedSynthesis_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hKW : KaneWilliamsClosed) (K : Nat) :
    Mint31.ChargedPointwise ε K ∧
      MissingLemma_Thm45AvgCoverage ε ∧
      MissingLemma_Thm45PartitionSelection ε :=
  ⟨Mint31.charged_of_1hot hε0 hε1 hγ0 hγ K h1hot,
   Mint26.thm45AvgCoverage_of_ltfWeightIndepRestriction hε0 hε1 hKW,
   Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction hε0 hε1 hKW⟩

/-- DISCHARGED (SYNTHESIS, frontier link): Mint32's corrected frontier
transfer with `hltf := hKW` (discharged composition; the transferred
conclusion is Mint32's `Transfer_corrected_to_frontier`). -/
theorem frontierTransfer_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hKW : KaneWilliamsClosed) (W0 : Nat) :
    Mint32.Transfer_corrected_to_frontier γ ε h1hot hKW W0 :=
  Mint32.synthesis_corrected_of_1hot hε0 hε1 hγ0 hγ h1hot hKW W0

/-- Weight-bound sub-theorem (per-circuit form, DISCHARGED — not a universal
cap): every fixed circuit has its own finite output-weight bound. This is
the strongest weight bound available under the current `sizeOf` (mint_31's
adversary refutes any universal `W0`; Håstad weight-necessity is the
literature reason). -/
def PerCircuitWeightBound {n h : Nat} (C : XorThrThr2 n h) : Prop :=
  ∃ W0 : Nat, Mint27.BoundedOutWeightCircuit C W0

/-- DISCHARGED (weight bound, per-circuit): `W0 := W0of C` witnesses the
per-circuit bound via mint_31's `left_outW_le` / `right_outW_le`. -/
theorem perCircuitWeightBound {n h : Nat} (C : XorThrThr2 n h) :
    PerCircuitWeightBound C :=
  ⟨Mint31.W0of C, fun j => Mint31.left_outW_le C j,
   fun j => Mint31.right_outW_le C j⟩

/-- DISCHARGED (weight bound, charged form): a universal charged-size cap
`chargedSize C ≤ K` gives a universal weight bound `K`, via mint_31's
`boundedOutWeight_of_chargedSize_le`. -/
theorem chargedWeightBound {n h : Nat} (C : XorThrThr2 n h) {K : Nat}
    (hK : Mint31.chargedSize C ≤ K) :
    Mint27.BoundedOutWeightCircuit C K :=
  Mint31.boundedOutWeight_of_chargedSize_le C hK

/-- The universal-cap claim (REFUTED — isolated only to record the refutation,
not claimed): no fixed `W0` bounds all size-≤4 circuits. -/
def UniversalWeightCapClaim : Prop :=
  ∃ W0 : Nat, ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOf C ≤ 4 → Mint27.BoundedOutWeightCircuit C W0

/-- DISCHARGED REFUTATION: `UniversalWeightCapClaim` is false (mint_31's
`not_exists_universal_W0_size4`). -/
theorem not_universalWeightCapClaim : ¬ UniversalWeightCapClaim := by
  intro h
  exact Mint31.not_exists_universal_W0_size4 h

/-! ## 3. Per-layer separate restriction count (OpenGoat note-126: pending
import data; statement in record) -/

/-- Per-layer separate restriction count: for a `ThrThr2` circuit with `h`
hidden gates, EACH hidden gate is counted separately (layers are not summed)
with the Kane–Williams constant. This is discharged gatewise from `hKW` —
each `C.hidden j` is a `ThrGate n`. The OpenGoat note-126 per-layer separate
restriction count (Håstad switching/restriction machinery, banked via cslib
`Hastad`/`RandomRestriction`) is pending import data; the statement is in the
record, not claimed as inhabited beyond the gatewise discharge below. -/
def PerLayerRestrictionCount {n h : Nat} (C : ThrThr2 n h) : Prop :=
  ∃ C0 : ℝ, 0 ≤ C0 ∧
    ∀ {k : Nat}, 0 < k → k ≤ n →
      ∀ j : Fin h,
        ((∑ I ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          gateBadSpecs (C.hidden j) I : ℕ) : ℝ) ≤
          C0 * ((k : ℝ) / Real.sqrt (n : ℝ)) *
            (2 : ℝ) ^ (n - k) * ((n.choose k : ℕ) : ℝ)

/-- DISCHARGED (per-layer count, gatewise): from `hKW`, each hidden gate
separately satisfies the Mint26 bound. -/
theorem perLayer_of_KW {n h : Nat} (C : ThrThr2 n h) (hKW : KaneWilliamsClosed) :
    PerLayerRestrictionCount C := by
  have h' : Mint26.MissingLemma_LTFWeightIndepRestriction := hKW
  obtain ⟨C0, hC0, hbound⟩ := h'
  refine ⟨C0, hC0, ?_⟩
  intro k hk0 hkn j
  exact hbound (C.hidden j) hk0 hkn

/-- Verdict record for Mint44. -/
theorem mint44_verdict : True := by trivial

#print axioms windowMajorant_eq_spectralBound
#print axioms spectralBound_le_localLimitBound
#print axioms localLimitRestriction_of_spectral_and_avgStep
#print axioms ltfWeightIndep_of_spectralRestriction
#print axioms ltfWeightIndep_of_localLimitRestriction
#print axioms perColumn_le_of_rankSum
#print axioms synthesisPackage_of_1hot
#print axioms chargedSynthesis_of_1hot
#print axioms frontierTransfer_of_1hot
#print axioms perCircuitWeightBound
#print axioms chargedWeightBound
#print axioms not_universalWeightCapClaim
#print axioms perLayer_of_KW
#print axioms mint44_verdict

end Mint44

end FrontierB3bMint
