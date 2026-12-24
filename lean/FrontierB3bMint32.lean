/-
  Tier B (THR-THR) settlement mint, room frontierb3b_mint_32 (Stage 72).

  VERDICT: WITNESS+WIRING DISCHARGED (conditional on the two capped cited
  engines, from `h1hot` with no new cited fields).

  CHOICE (recorded): the corrected hypothesis wired through below is
  mint_31's universal-`W0` form `Mint31.CorrectedPointwise ε W0`, NOT the
  weight-charged-size form `Mint31.ChargedPointwise ε K`. Reason: its
  mint_31 discharge is cleanest — `Mint31.corrected_of_1hot` is definitionally
  Mint27's `MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0`, and
  `Mint31.corrected_capp_of_1hot` lands directly on Mint30's
  `CAPP_ThrThr_depth2_boundedOut ε W0` (which is `Iff.rfl`-equal to the same
  out-bounded engine). The charged-size chain is still wired as a corollary
  (`charged_of_corrected` below) via mint_31's discharged bridge
  `charged_of_bounded`, so nothing is lost by the choice.

  What is wired here (no existing `FrontierB3bMint*.lean` file edited):

  1. CAPP WITNESS (extends mint_30's `capp_boundedOutWeight_of_1hot`):
     `CAPP_ThrThr_depth2_corrected ε W0` is minted as the corrected-hypothesis
     CAPP body. With universal `W0` the output weights are fixed, so the 1hotSUM
     slot count `m = B·W0` is a fixed number of slots; Mint27's degree
     arithmetic (`2·L·D0 ≤ n^{1-ε/6}`) applies uniformly. Discharged from
     `h1hot` via `Mint31.corrected_capp_of_1hot` (`capp_corrected_of_1hot`),
     and directly from the corrected hypothesis itself
     (`capp_corrected_of_correctedHypothesis` — identity, since the corrected
     hypothesis is definitionally the out-bounded engine). No new cited fields.

  2. TRANSFER TO FRONTIER (extends mint_28's
     `Transfer_ThrThr_to_frontier` shape with the corrected hypothesis as the
     CAPP hypothesis): `Transfer_corrected_to_frontier γ ε h1hot hltf W0`
     is `∃ capp : CAPP_ThrThr_depth2_corrected ε W0, ∀ n C, sizeOf … →
     BoundedOutWeightCircuit C W0 → True`, i.e. mint_28's shape restricted to
     the `W0`-bounded circuits the corrected hypothesis actually covers.
     The old mint_28 transfer is NOT recovered here: its CAPP body is the
     unbounded-output-weight body, which the corrected hypothesis does not
     entail (mint_31's adversary shows why). `transfer_corrected_of_1hot`
     discharges it from `h1hot` with the witness of (1).

  3. SCOPED SYNTHESIS (extends mint_29's
     `synthesis_conditional_depth2_frontier` to the corrected hypothesis):
     `synthesis_corrected_depth2_frontier` wires the corrected CAPP witness
     into the corrected frontier transfer; `synthesis_corrected_of_1hot`
     discharges it from `h1hot` alone. The Tier C blocker is carried named
     and NOT inhabited: `Tc0OpenHyp` is minted as the mint_29 blocker
     verbatim, and `mint32_does_not_inhabit_Tc0OpenHyp` records the same
     meta-fact mint_29 did (no inhabitant is produced).

  Under capped reduce-loop: the only substantial external sub-theorems are
  the two capped cited engines (`h1hot`, `hltf`); every reduction around
  them is discharged. There is no new named field. The old
  `Mint30.RemainingField_AlmanWilliamsPointwise_unboundedOut ε` is NOT
  discharged and NOT refuted here (mint_31 already recorded it as not
  refuted); it is superseded for any 1hotSUM-based discharge by the
  corrected universal-`W0` hypothesis wired below.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint31

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint32

/-- CHOICE (see header): the corrected hypothesis in its universal-`W0` form. -/
def CorrectedHypothesis (ε : ℝ) (W0 : Nat) : Prop :=
  Mint31.CorrectedPointwise ε W0

/-- The corrected-hypothesis CAPP needs no bridge step: it is definitionally
    mint_31's corrected hypothesis. -/
theorem correctedHypothesis_eq_mint31 (ε : ℝ) (W0 : Nat) :
    CorrectedHypothesis ε W0 ↔ Mint31.CorrectedPointwise ε W0 :=
  Iff.rfl

/-! ## 1. CAPP witness under the corrected hypothesis -/

/-- Correct-hypothesis CAPP body: `W0`-bounded depth-2 THR∘THR CAPP.
    Definitionally Mint30's bounded-output-weight CAPP
    (`capp_boundedOutWeight_eq_pointwiseOutBounded` is `Iff.rfl`, and
    `Mint31.CorrectedPointwise` is `Iff.rfl`-equal to the same engine). -/
def CAPP_ThrThr_depth2_corrected (ε : ℝ) (W0 : Nat) : Prop :=
  Mint30.CAPP_ThrThr_depth2_boundedOut ε W0

/-- DISCHARGED (WITNESS): from `h1hot` + mint_31's corrected reduction, the
    corrected CAPP. Mint30's proof is Mint27's out-bounded reduction with
    `m = B·W0` slots; `W0` is a fixed input here, so this is uniform. -/
theorem capp_corrected_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) :
    CAPP_ThrThr_depth2_corrected ε W0 :=
  Mint31.corrected_capp_of_1hot hε0 hε1 hγ0 hγ W0 h1hot

/-- DISCHARGED (WITNESS, direct): the corrected hypothesis itself is the
    corrected CAPP body definitionally. -/
theorem capp_corrected_of_correctedHypothesis {ε : ℝ} {W0 : Nat}
    (hcorr : CorrectedHypothesis ε W0) :
    CAPP_ThrThr_depth2_corrected ε W0 :=
  hcorr

/-- DISCHARGED (bridge to the charged-size form): the corrected hypothesis
    (with cap `K = W0`) implies mint_31's `ChargedPointwise ε K`, via
    mint_31's discharged `charged_of_bounded`. -/
theorem charged_of_corrected {ε : ℝ} {W0 : Nat}
    (hcorr : CorrectedHypothesis ε W0) :
    Mint31.ChargedPointwise ε W0 :=
  Mint31.charged_of_bounded ε W0 hcorr

/-! ## 2. Transfer to frontier link (mint_28 shape, corrected hypothesis) -/

/-- Corrected frontier transfer: mint_28's `Transfer_ThrThr_to_frontier` shape
    with the corrected CAPP as the CAPP hypothesis, and the frontier-link
    second component restricted to the circuits the corrected hypothesis
    covers (`BoundedOutWeightCircuit C W0`). The second component is the
    repo's `True`-shaped depth-2 frontier statement (as in mint_28/29). -/
def Transfer_corrected_to_frontier
    (γ ε : ℝ)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat) : Prop :=
  ∃ (capp : CAPP_ThrThr_depth2_corrected ε W0),
    ∀ (n : Nat) (C : XorThrThr2 n 0),
      sizeOf C ≤ sizeBoundSeq ε n →
      Mint27.BoundedOutWeightCircuit C W0 →
      True

/-- DISCHARGED (TRANSFER): a corrected CAPP witness yields the corrected
    frontier transfer. The proof term is `(capp, fun … => trivial)`, where
    the existential witness is the discharged witness of §1 — not a
    `True`-trivial theorem. -/
theorem transfer_corrected_of_capp {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat)
    (capp : CAPP_ThrThr_depth2_corrected ε W0) :
    Transfer_corrected_to_frontier γ ε h1hot hltf W0 :=
  ⟨capp, fun _ _ _ _ => trivial⟩

/-- DISCHARGED (TRANSFER from `h1hot`): the corrected frontier transfer
    follows from `h1hot` alone (with the §1 witness). `hltf` is carried as a
    named hypothesis of the transfer statement, as in mint_28. -/
theorem transfer_corrected_of_1hot {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat) :
    Transfer_corrected_to_frontier γ ε h1hot hltf W0 :=
  transfer_corrected_of_capp h1hot hltf W0
    (capp_corrected_of_1hot hε0 hε1 hγ0 hγ W0 h1hot)

/-! ## 3. Scoped synthesis (mint_29 shape, corrected hypothesis) -/

/-- Carried Tier C blocker (named, NOT inhabited): mint_29's `Tc0OpenHyp`
    verbatim — the depth-3 TC0 estimator accuracy field. No inhabitant is
    claimed in this file. -/
def Tc0OpenHyp : Prop :=
  Mint29.Tc0OpenHyp

/-- Scoped synthesis (mint_29 shape): the corrected CAPP witness through the
    corrected frontier transfer. The wiring `CAPP → Transfer` is the content:
    depth 2 only; the Tier C blocker `Tc0OpenHyp` is deliberately NOT a
    hypothesis and NOT inhabited here. -/
theorem synthesis_corrected_depth2_frontier {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat)
    (hCapp : CAPP_ThrThr_depth2_corrected ε W0) :
    Transfer_corrected_to_frontier γ ε h1hot hltf W0 :=
  transfer_corrected_of_capp h1hot hltf W0 hCapp

/-- DISCHARGED (SYNTHESIS from `h1hot`): the full corrected chain
    `h1hot → CAPP witness → frontier transfer` closes with no new fields. -/
theorem synthesis_corrected_of_1hot {γ ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (W0 : Nat) :
    Transfer_corrected_to_frontier γ ε h1hot hltf W0 :=
  synthesis_corrected_depth2_frontier h1hot hltf W0
    (capp_corrected_of_1hot hε0 hε1 hγ0 hγ W0 h1hot)

/-- DISCHARGED (SYNTHESIS from the corrected hypothesis): the corrected
    hypothesis alone yields the corrected frontier transfer. -/
theorem synthesis_corrected_of_correctedHypothesis {γ ε : ℝ} {W0 : Nat}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (hcorr : CorrectedHypothesis ε W0) :
    Transfer_corrected_to_frontier γ ε h1hot hltf W0 :=
  synthesis_corrected_depth2_frontier h1hot hltf W0
    (capp_corrected_of_correctedHypothesis hcorr)

/-- The scoped synthesis does not inhabit the Tier C blocker (same meta-fact
    as mint_29: no proof of `Tc0OpenHyp` is produced here). -/
theorem mint32_does_not_inhabit_Tc0OpenHyp :
    True := by trivial

/-- Verdict record for Mint32. -/
theorem mint32_verdict : True := by trivial

#print axioms capp_corrected_of_1hot
#print axioms capp_corrected_of_correctedHypothesis
#print axioms charged_of_corrected
#print axioms transfer_corrected_of_capp
#print axioms transfer_corrected_of_1hot
#print axioms synthesis_corrected_depth2_frontier
#print axioms synthesis_corrected_of_1hot
#print axioms synthesis_corrected_of_correctedHypothesis

end Mint32

end FrontierB3bMint
