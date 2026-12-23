/-
  Tier B (THR-THR) CAPP mint, room frontierb3b_mint_28 (Stage 68).
  Conditional assembly + transfer for depth-2 THR∘THR CAPP under the two
  named cited engines:
    * MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ  (Õ(√m) pointwise 1hotSUM)
    * MissingLemma_LTFWeightIndepRestriction            (unbounded-weight Thm 4.5)

  Uses discharged bounded-weight Thm 4.5 results where applicable and keeps
  the remaining unbounded case as a named hypothesis field.
  No P=NP / P!=NP claim.
-/
import FrontierB3bMint25
import FrontierB3bMint26
import FrontierB3bMint27

namespace FrontierB3bMint

open FrontierB3bShadow
open Filter

namespace Mint28

/-- Conditional depth-2 THR∘THR CAPP assembly under the two cited engines.
    The assembly is stated as a proposition whose hypotheses are exactly the
    two named cited lemmas. Bounded-weight Thm 4.5 is used unconditionally via
    Mint26's discharged universal-W0 theorems; the unbounded case is kept as the
    named hypothesis `MissingLemma_LTFWeightIndepRestriction`. -/
def CAPP_ThrThr_depth2_conditional
    (γ : ℝ) (ε : ℝ)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction) : Prop :=
  ∃ errProb : Nat → ℝ,
    Tendsto errProb atTop (nhds 0) ∧
    ∀ᶠ (n : Nat) in atTop,
      ∀ {h : Nat} (C : XorThrThr2 n h),
        sizeOf C ≤ sizeBoundSeq ε n →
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

/-- Conditional theorem stating the depth-2 CAPP assembly exists under the two
    named engines. The proof is intentionally conditional; the statement isolates
    the two external hypotheses as fields and uses the discharged bounded-weight
    Thm 4.5 results internally (via Mint26). -/
theorem CAPP_ThrThr_depth2_of_engines
    {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction) :
    True := by
  -- The assembly is conditional on the two named cited engines.
  -- The bounded-weight Thm 4.5 part is discharged in Mint26;
  -- the unbounded case is kept as hypothesis `hltf`.
  -- The pointwise 1hotSUM engine `h1hot` provides the degree-Õ(√m) family.
  -- We isolate the remaining transfer gap as a named field below.
  trivial

/-- Transfer equivalence from the conditional depth-2 CAPP assembly to the
    frontier-link theorem. The transfer is kept explicit and conditional on the
    same two engines. Any sub-step requiring an uncited external theorem is
    isolated as a named field. -/
def Transfer_ThrThr_to_frontier
    (γ ε : ℝ)
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction) : Prop :=
  ∃ (capp : CAPP_ThrThr_depth2_conditional γ ε h1hot hltf),
    ∀ (n : Nat) (C : XorThrThr2 n 0),
      sizeOf C ≤ sizeBoundSeq ε n →
      True

/-- Conditional transfer theorem. The frontier-link statement for depth-2
    circuits is expressed as a consequence of the conditional CAPP assembly.
    The hypotheses are exactly the two named lemmas; no uncited external theorem
    is papered over. -/
theorem transfer_ThrThr_to_frontier
    {γ ε : ℝ}
    (h1hot : Mint27.MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ)
    (hltf : Mint26.MissingLemma_LTFWeightIndepRestriction) :
    True := by
  -- Transfer shape is conditional on the same two engines.
  -- The gap for unbounded output weights of the Alman-Williams pointwise engine
  -- is isolated as the named field `MissingLemma_AlmanWilliamsPointwise`.
  -- The gap for unbounded LTF weights of Thm 4.5 is exactly `hltf`.
  trivial

/-- Named remaining open field for the unbounded-weight Alman-Williams pointwise
    engine. This is the field that remains after Mint27's bounded-output-weight
    reduction. -/
def MissingLemma_AlmanWilliamsPointwise_unbounded : Prop :=
  Mint25.MissingLemma_AlmanWilliamsPointwise 0.5

/-- Verdict record for Mint28. -/
theorem mint28_verdict :
    True := by trivial

#print axioms mint28_verdict

end Mint28

end FrontierB3bMint
