/-
  Tier B (THR-THR) CAPP mint, room frontierb3b_mint_30 (Stage 70).

  CONDITIONAL CAPP WITNESS — DISPOSITION: PARTIAL (exact named remaining field).

  What is discharged here (kernel-checked, 0 sorryAx, trio axioms):

  1. BOUNDED-OUTPUT-WEIGHT CAPP (DISCHARGED): `MissingLemma_AlmanWilliams
     1hotSUMPointwiseTilde γ` implies the CAPP body for circuits with a
     UNIVERSAL output-weight bound `W0`. This is Mint27's
     `almanWilliamsPointwiseOutBounded_of_1hotSUMTilde` (slot reduction
     `B * W0`, degree `2 * L * D0 ≤ n^{1-ε/6}` via
     `eventually_two_clog_mul_rpow_le`). No hidden-weight bound is needed.

  2. UNBOUNDED → CAPP REDUCTION (DISCHARGED): Mint25's paper-faithful
     pointwise engine `MissingLemma_AlmanWilliamsPointwise ε` (the transform
     targets, pointwise) implies `Mint28.CAPP_ThrThr_depth2_conditional γ ε
     h1hot hltf` definitionally up to the two dummy engine parameters.

  3. THM-4.5 SIDE (DISCHARGED): `hltf` implies the unbounded-weight Thm 4.5
     partition selection via Mint26's reduction; bounded hidden weights are
     unconditional via Mint26's universal-`W0` theorems.

  Remaining gap (CAPPED, named below): the unbounded-output-weight pointwise
  engine itself. Mint28's `MissingLemma_AlmanWilliamsPointwise_unbounded`
  is the `ε = 0.5` instance; the ε-generic field is named here as
  `RemainingField_AlmanWilliamsPointwise_unboundedOut ε`. The 1hotSUM engine
  alone cannot discharge it: with `W0(C)` depending on `C`, the slot count
  `m = B * W0(C)` is unbounded in `n` and Mint27's degree arithmetic breaks.

  No P=NP / P!=NP claim.
-/
import FrontierB3bMint29

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint30

/-- CAPP body restricted to circuits whose output-gate weights are bounded by
    a universal `W0` (both sides). Identical to Mint28's `CAPP_ThrThr_depth2_conditional`
    body plus the `BoundedOutWeightCircuit C W0` premise. -/
def CAPP_ThrThr_depth2_boundedOut (ε : ℝ) (W0 : Nat) : Prop :=
  ∃ errProb : Nat → ℝ,
    Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h),
        sizeOf C ≤ sizeBoundSeq ε n →
        Mint27.BoundedOutWeightCircuit C W0 →
        ∃ (D Rr Aa : Nat) (_hRr : 0 < Rr)
          (P : Fin Rr → Fin Aa → Fin 3 → PolyF2Gate ((Fin h ⊕ Fin h) × Fin 2))
          (achoice : (I : Finset (Fin n)) → Spec I → Fin Rr → Fin Aa),
          (∀ r a i, (P r a i).DegreeBound D) ∧
          (D : ℝ) ≤ (n : ℝ) ^ (1 - ε / 6) ∧
          ∀ (I : Finset (Fin n)) (w : Spec I),
            GoodColumn C I (extendSpec w) (boundBSeq ε n) →
            ∀ x ∈ Column n I (extendSpec w),
              (1 : ℝ) - errProb n ≤
                (((Finset.univ : Finset (Fin Rr)).filter
                  (fun r => ∀ i : Fin 3,
                    (P r (achoice I w r) i).eval
                      (oneHotVec ((transform C).hiddenBits x)) =
                    ((transform C).poly i).eval
                      (oneHotVec ((transform C).hiddenBits x)))).card : ℝ) /
                (Rr : ℝ)

/-- DISCHARGED (WITNESS, bounded output weights): the 1hotSUM engine yields the
    CAPP body for universal-`W0`-bounded output weights, with Mint27's degree
    arithmetic (`2 * L * D0 ≤ n^{1-ε/6}`) and error sequence `2 * errProb (B*W0)`. -/
theorem capp_boundedOutWeight_of_1hot {ε γ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hγ0 : 0 < γ) (hγ : γ < ε / 24) (W0 : Nat)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ) :
    CAPP_ThrThr_depth2_boundedOut ε W0 := by
  have h := Mint27.almanWilliamsPointwiseOutBounded_of_1hotSUMTilde hε0 hε1 hγ0 hγ W0 h1hot
  exact h

/-- The bounded-output-weight CAPP is implied by (indeed equal to) Mint27's
    pointwise-out-bounded engine; the `W0 = 0` case is discharged inside Mint27
    by constant gates. -/
theorem capp_boundedOutWeight_eq_pointwiseOutBounded (ε : ℝ) (W0 : Nat) :
    CAPP_ThrThr_depth2_boundedOut ε W0 ↔
      Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0 :=
  Iff.rfl

/-- NAMED REMAINING FIELD (CAPPED): the unbounded-output-weight pointwise engine
    at the required `ε`. This is Mint25's paper-faithful pointwise engine
    `MissingLemma_AlmanWilliamsPointwise ε` (transform targets, pointwise).
    Mint28's `MissingLemma_AlmanWilliamsPointwise_unbounded` is its `ε = 0.5`
    instance; the ε-generic form is what CAPP at `ε` needs. No instance is
    claimed here. -/
def RemainingField_AlmanWilliamsPointwise_unboundedOut (ε : ℝ) : Prop :=
  Mint25.MissingLemma_AlmanWilliamsPointwise ε

/-- DISCHARGED (REDUCTION): the unbounded pointwise engine implies the mint-28
    conditional CAPP assembly. The body is identical; `h1hot`/`hltf` are dummy
    parameters of the conditional statement. -/
theorem capp_of_remainingField {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (hrem : RemainingField_AlmanWilliamsPointwise_unboundedOut ε) :
    Mint28.CAPP_ThrThr_depth2_conditional γ ε h1hot hltf :=
  hrem

/-- DISCHARGED (REDUCTION corollary): Mint25's pointwise engine at `ε` yields
    CAPP at `ε` (same reduction, unbundled name). -/
theorem capp_of_pointwise {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (hpt : Mint25.MissingLemma_AlmanWilliamsPointwise ε) :
    Mint28.CAPP_ThrThr_depth2_conditional γ ε h1hot hltf :=
  hpt

/-- DISCHARGED (THM 4.5 SIDE): `hltf` yields the unbounded-weight Thm-4.5
    partition selection (Mint26 reduction). The bounded-weight case is
    unconditional: -/
theorem thm45PartitionSelection_of_hltf {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction) :
    MissingLemma_Thm45PartitionSelection ε :=
  Mint26.thm45PartitionSelection_of_ltfWeightIndepRestriction hε0 hε1 hltf

theorem thm45PartitionSelection_bounded_unconditional {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (W0 : Nat) :
    Mint26.MissingLemma_Thm45PartitionSelectionUniform ε W0 :=
  Mint26.thm45PartitionSelectionUniform_discharged hε0 hε1 W0

/-- DISCHARGED (SYNTHESIS WIRING): the named remaining field closes the mint-29
    depth-2 frontier synthesis. -/
theorem synthesis_of_remainingField {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction)
    (hrem : RemainingField_AlmanWilliamsPointwise_unboundedOut ε) :
    Mint28.Transfer_ThrThr_to_frontier γ ε h1hot hltf :=
  Mint29.synthesis_conditional_depth2_frontier h1hot hltf
    (capp_of_remainingField h1hot hltf hrem)

/-- Mint28's named field is this field's `ε = 0.5` instance. -/
theorem remainingField_05_eq_mint28_unbounded :
    RemainingField_AlmanWilliamsPointwise_unboundedOut 0.5 ↔
      Mint28.MissingLemma_AlmanWilliamsPointwise_unbounded :=
  Iff.rfl

#print axioms capp_boundedOutWeight_of_1hot
#print axioms capp_of_remainingField
#print axioms capp_of_pointwise
#print axioms thm45PartitionSelection_of_hltf
#print axioms synthesis_of_remainingField
#print axioms thm45PartitionSelection_bounded_unconditional

end Mint30

end FrontierB3bMint
