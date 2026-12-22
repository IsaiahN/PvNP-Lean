import SlotIIAtom

/-!
# Frontier TC0 shadow (loop_tc0_candidates_02, chain item B3c)

CONDITIONAL-ONLY skeleton. This file creates the Tier C slot named
in papers/loop_tc0_candidates_01.md item C7 and binds the round-2
candidate v2 shapes as NAMED hypothesis structures. It formalizes
NO external theorem, constructs NO algorithm, claims NO circuit
lower bound, and claims nothing about P vs NP. No instance of any
hypothesis structure below is claimed or constructed.

Provenance: candidate shapes are generated in
papers/loop_tc0_candidates_02.md and tested there against ground
checks 1-5. Every structure here is one named missing lemma
(MissingLemma_*) whose field is exactly the unproven step that
the corresponding ground check refused. Sister files
FrontierTierShadow.lean (CappThrThrHyp, CappRuntimeShape,
Tc0OpenHyp) and BridgeEquivShadow.lean (Williams transfer fields)
are read-only inputs, not imported and not edited; their shapes
are mirrored over abstract Circ/inputLen/acceptProb parameters,
the same standalone pattern as FrontierTierShadow itself.

Tier C slot (C7 repair, shape only): Tc0OpenHyp in the sister
file carries only openStatement : ¬ ∀ n, hasTc0 n. Below,
Tc0EstimatorHyp adds the CappThrThrHyp-form fields at abstract
depth (estimate, err with Tendsto to 0, runtime, accurate) and
Tc0SlotHyp bundles estimator + named transfer field. The slot
existing as a term is not an instance: no inhabitant is given.
-/

namespace FrontierTC0Shadow

/-- Runtime shape mirroring CappRuntimeShape of the sister file:
some `0 < ε < δ < 1`, `0 < c₀`, constant `M`, with
`t n ≤ M * 2^(n - c₀ * n^δ) + M` (real shadow, constants suppressed). -/
def Tc0RuntimeShape (t : Nat → Nat) : Prop :=
  ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ M : Nat, ∀ n,
      (t n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- Abstract negated separation shape, mirroring Tc0SeparationShape. -/
def NoTc0Shape (hasTc0 : Nat → Prop) : Prop :=
  ¬ ∀ n, hasTc0 n

/-! ## Tier C estimator slot (C7: hypotheses only, no instance) -/

/-- NAMED Tier C estimator hypothesis over an abstract circuit
type at arbitrary depth: deterministic estimate function, error
tending to 0, runtime in Tc0RuntimeShape, and accuracy against
the abstract acceptProb. The depth-d acceptProb definition itself
is a slot parameter here, not modelled. No instance claimed. -/
structure Tc0EstimatorHyp (Circ : Type) (inputLen : Circ → Nat)
    (acceptProb : Circ → ℝ) where
  estimate : Circ → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ, |estimate C - acceptProb C| ≤ err (inputLen C)

/-- CONDITIONAL projection: accuracy field of the named slot only. -/
theorem tc0_estimate_accurate_conditional {Circ : Type} {inputLen : Circ → Nat}
    {acceptProb : Circ → ℝ} (H : Tc0EstimatorHyp Circ inputLen acceptProb)
    (C : Circ) : |H.estimate C - acceptProb C| ≤ H.err (inputLen C) :=
  H.accurate C

/-- CONDITIONAL projection: runtime field of the named slot only. -/
theorem tc0_estimate_runtime_conditional {Circ : Type} {inputLen : Circ → Nat}
    {acceptProb : Circ → ℝ} (H : Tc0EstimatorHyp Circ inputLen acceptProb) :
    Tc0RuntimeShape H.runtime :=
  H.fast

/-- Named Tier C transfer field (mirrors ThrThrLowerHyp.transfer
of the sister file and WilliamsSepTransferHyp.transfer of
BridgeEquivShadow): fast runtime implies the negated separation
shape. The diagonalization content is carried by this field. -/
structure Tc0TransferHyp (t : Nat → Nat) (hasTc0 : Nat → Prop) where
  transfer : Tc0RuntimeShape t → NoTc0Shape hasTc0

/-- CONDITIONAL derivation: slot estimator plus named transfer
field give the negated separation shape. Hypothesis composition
only; proves neither the estimator nor the separation. -/
theorem tc0_slot_conditional {Circ : Type} {inputLen : Circ → Nat}
    {acceptProb : Circ → ℝ} {hasTc0 : Nat → Prop}
    (H : Tc0EstimatorHyp Circ inputLen acceptProb)
    (Ht : Tc0TransferHyp H.runtime hasTc0) : NoTc0Shape hasTc0 :=
  Ht.transfer H.fast

/-! ## Round-2 named missing lemmas (one per refused ground step)

Each structure below is exactly the unproven step named in
loop_tc0_candidates_02.md. Fields are the conclusions the
candidate would need; nothing here asserts them. -/

/-- C1 (Family A v2, round 2): a deterministically computable
restriction family whose average restricted acceptance
probability approximates acceptProb to err, at the stated
runtime bound. The randomized sampling form (success
probability over fresh restrictions) is deliberately absent:
the skeleton estimator form is deterministic. -/
structure MissingLemma_ExplicitRestrictionFamilyHyp (Circ : Type)
    (inputLen : Circ → Nat) (acceptProb : Circ → ℝ) where
  avgProb : Circ → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ, |avgProb C - acceptProb C| ≤ err (inputLen C)

/-- CONDITIONAL projection of the C1 missing-lemma field only. -/
theorem explicitRestrictionFamily_conditional {Circ : Type}
    {inputLen : Circ → Nat} {acceptProb : Circ → ℝ}
    (H : MissingLemma_ExplicitRestrictionFamilyHyp Circ inputLen acceptProb)
    (C : Circ) : |H.avgProb C - acceptProb C| ≤ H.err (inputLen C) :=
  H.accurate C

/-- C2 (Family A v2 zoom): middle-wire restriction at depth d
reduces to a depth-(d-1) estimator CircPrev whose estimate
equals the weighted acceptance probability to err. The
weighting (pattern probabilities of the middle layer) is part
of the named missing step, not a field proved here. -/
structure MissingLemma_MidWireRestrictionHyp (Circ CircPrev : Type)
    (inputLen : Circ → Nat) (inputLenPrev : CircPrev → Nat)
    (acceptProb : Circ → ℝ) where
  restrict : Circ → CircPrev
  estimatePrev : CircPrev → ℝ
  err : Nat → ℝ
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ,
    |estimatePrev (restrict C) - acceptProb C| ≤ err (inputLen C)

/-- CONDITIONAL projection of the C2 missing-lemma field only. -/
theorem midWireRestriction_conditional {Circ CircPrev : Type}
    {inputLen : Circ → Nat} {inputLenPrev : CircPrev → Nat}
    {acceptProb : Circ → ℝ}
    (H : MissingLemma_MidWireRestrictionHyp Circ CircPrev inputLen inputLenPrev acceptProb)
    (C : Circ) :
    |H.estimatePrev (H.restrict C) - acceptProb C| ≤ H.err (inputLen C) :=
  H.accurate C

/-- C8 (binding constraint for both A v2 rounds): the
decorrelation step. A depth-(d-1) estimator applied to the
restricted circuit is accurate for the ORIGINAL acceptProb,
i.e. middle variables may be treated as the inputs of the
recursion. Stated as its own field so a future candidate must
discharge it separately from the estimator fields. -/
structure MissingLemma_MiddleDecorrelationHyp (Circ CircPrev : Type)
    (inputLen : Circ → Nat) (acceptProb : Circ → ℝ) where
  toPrev : Circ → CircPrev
  acceptProbPrev : CircPrev → ℝ
  err : Nat → ℝ
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ,
    |acceptProbPrev (toPrev C) - acceptProb C| ≤ err (inputLen C)

/-- CONDITIONAL projection of the C8 missing-lemma field only. -/
theorem middleDecorrelation_conditional {Circ CircPrev : Type}
    {inputLen : Circ → Nat} {acceptProb : Circ → ℝ}
    (H : MissingLemma_MiddleDecorrelationHyp Circ CircPrev inputLen acceptProb)
    (C : Circ) :
    |H.acceptProbPrev (H.toPrev C) - acceptProb C| ≤ H.err (inputLen C) :=
  H.accurate C

/-- C3 (Family B v2): counting assignments by the weighted sum
of depth-(d-1) outputs, as an exact or err-accurate count
function at Tc0RuntimeShape cost. This is the joint-distribution
step that replaces both the 2^m output-vector enumeration and
the (2W+1)-group recursion of round 1. -/
structure MissingLemma_SumConstraintCountHyp (Circ : Type)
    (inputLen : Circ → Nat) (sumCount : Circ → ℝ) where
  countEst : Circ → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ, |countEst C - sumCount C| ≤ err (inputLen C)

/-- CONDITIONAL projection of the C3 missing-lemma field only. -/
theorem sumConstraintCount_conditional {Circ : Type}
    {inputLen : Circ → Nat} {sumCount : Circ → ℝ}
    (H : MissingLemma_SumConstraintCountHyp Circ inputLen sumCount)
    (C : Circ) : |H.countEst C - sumCount C| ≤ H.err (inputLen C) :=
  H.accurate C

/-- C4 (Family B v2 side condition): a polynomial weight-range
bound W C ≤ (inputLen C)^k for a fixed exponent k, over an
abstract weight-range function W. Round 1 recorded that no
such field exists in the sister datatype (weight bit-length
not modelled); this binds the needed form only. -/
structure MissingLemma_WeightBoundHyp (Circ : Type)
    (inputLen W : Circ → Nat) (k : Nat) where
  bound : ∀ C : Circ, W C ≤ (inputLen C) ^ k

/-- CONDITIONAL projection of the C4 missing-lemma field only. -/
theorem weightBound_conditional {Circ : Type} {inputLen W : Circ → Nat}
    {k : Nat} (H : MissingLemma_WeightBoundHyp Circ inputLen W k)
    (C : Circ) : W C ≤ (inputLen C) ^ k :=
  H.bound C

/-- C5 (Family B v2 real-polynomial zoom): a real polynomial
approximation to the abstract acceptance probability with
per-circuit error eta, where eta is required to satisfy
eta inputLen tends to 0 faster than 1/(inputLen^c) for the
candidate's c; here only the Tendsto form of the error field
is bound, the rate relation to c is part of the named step
in the record. No opened source states this for THR gates. -/
structure MissingLemma_RealThrApproxHyp (Circ : Type)
    (inputLen : Circ → Nat) (acceptProb : Circ → ℝ) where
  approxProb : Circ → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ, |approxProb C - acceptProb C| ≤ err (inputLen C)

/-- CONDITIONAL projection of the C5 missing-lemma field only. -/
theorem realThrApprox_conditional {Circ : Type} {inputLen : Circ → Nat}
    {acceptProb : Circ → ℝ}
    (H : MissingLemma_RealThrApproxHyp Circ inputLen acceptProb)
    (C : Circ) : |H.approxProb C - acceptProb C| ≤ H.err (inputLen C) :=
  H.accurate C

#print axioms tc0_estimate_accurate_conditional
#print axioms tc0_estimate_runtime_conditional
#print axioms tc0_slot_conditional
#print axioms explicitRestrictionFamily_conditional
#print axioms midWireRestriction_conditional
#print axioms middleDecorrelation_conditional
#print axioms sumConstraintCount_conditional
#print axioms weightBound_conditional
#print axioms realThrApprox_conditional

end FrontierTC0Shadow
