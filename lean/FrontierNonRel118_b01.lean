/-
  ROOM nonrel_118 / BATCH 01 -- ARITHMETIZATION / GapP-STYLE POLYNOMIAL-SIGN
  MECHANISM AGAINST `OrderPredicate110` (grounded Lean room, kernel-graded).

  USER DIRECTION (verbatim choice): "do the prove and the non relativizing
  construct in separate rooms" -- this room is the NON-RELATIVIZING
  CONSTRUCT: a direct attack on OrderPredicate110 / PPSubsetPCeqP48 that does
  NOT import from another research field, using a genuinely non-relativizing
  technique available in our cslib-frontier cone.

  SOLE IN-REPO IMPORT: FrontierCountingFiber114_b02.
  [A] SLIDERULE / HOW TOLERANCE fixed in advance: 3 compile attempts x 180 s
      wall-clock per batch (2 batches declared before first compile) under
      lean-build-slot.ps1 -Owner nonrel-118; no re-widening;
      refusal_runtime_budget_118_b<nn> booked on overrun, no 4th compile.
  [B] Monty-Hall fractional coverage is search only, never a proof obligation.
  [C] unbundle-vs-import are two independent moves when a compound residue is
      two named errors; neither move is collapsed into the other.
  [D] closure declared as a formal condition per room; the universe outside it
      is unclosed and a compound of infinity.

  FIXED TARGET AND TOLERANCE [A] (never widened):
  `OrderPredicate110` (`lean/FrontierThreshold110.lean:70`): granularity 1,
  additive 0, Set.univ, fixed polynomial degree k, separate [bits]/[actions]
  over Theorem 58.2 N = 2^n full-read floor (unboundedSharpSAT101).

  ANTI-ALIAS RULE: every definition below is authored from the GapP-style
  canonical signed-sum mechanism; NO def is an alias of OrderPredicate110,
  PPSubsetPCeqP48, thresholdComparisonEQ49, ExactCertShape k, HalfCertShape k,
  ValiantReceiptAbsence36 (hAbs), or PEqNP40 -> PPEqP43 (hPP). Neither hAbs
  nor hPP is inhabited or used as a hypothesis. No unconditional P = NP or
  P != NP claim.
-/
import FrontierCountingFiber114_b02

namespace FrontierNonRel118_b01

open FrontierCountingFiber114_02
open FrontierKernelSweep101_10
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC42
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false
set_option linter.style.haveILetI false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for nonrel_118 b01. -/
def ClosureGamma118 : Prop :=
  FrontierCountingFiber114_02.ClosureGamma114

/-- WITNESS OF `ClosureGamma118`: no hypothesis, no added constant. -/
theorem closureGamma118 : ClosureGamma118 :=
  FrontierCountingFiber114_02.closureGamma114

end ClosureDeclaration

section ArithmetizationMechanism

/-- THE CANONICAL WITNESS SLICE: one Boolean assignment per index cell of the
    `encCNF`-length certificate, the exact slice on which
    `SharpSAT.acceptCount_verifier` counts `#SAT` with multiplicity 1. -/
abbrev CanonicalSlice118 (m : ℕ) : Type := Fin m → Bool

/-- THE POLYNOMIAL-TIME SUMMAND (the only degree-bounded component available
    from `encCNF`/`SharpSAT`): granularity-1 indicator of the canonical
    counting verifier on a slice assignment. -/
def canonicalAcceptSum118 (m : ℕ) (C : CNF ℕ) : ℕ :=
  ∑ f : CanonicalSlice118 m,
    propIndicator114 (SharpSAT.verifier (C, List.ofFn f) = true)

/-- THE GAPP-STYLE SIGNED SUM over the same canonical slice, with an arbitrary
    integer weighting `sgn`. Arithmetization of the `#P` function by a signed
    polynomial over the verifier's accepting fiber. -/
def gapWitnessSum118 (m : ℕ) (C : CNF ℕ)
    (sgn : CanonicalSlice118 m → ℤ) : ℤ :=
  ∑ f : CanonicalSlice118 m,
    sgn f * (if SharpSAT.verifier (C, List.ofFn f) = true then (1 : ℤ) else 0)

/-- THE CANONICAL ALL-POSITIVE GAPP SIGN: the unique weighting supplied by
    `SharpSAT.acceptCount_verifier` (no negative weights, hence no GapP
    cancellation can be manufactured from the verifier alone). -/
def canonicalFiberSign118 (m : ℕ) (C : CNF ℕ) : ℤ :=
  gapWitnessSum118 m C (fun _ => 1)

/-- KERNEL-CHECKED EXACT LANDING ON `#SAT` (granularity 1, additive 0):
    the canonical all-positive witness sum equals `SharpSAT C` via
    `SharpSAT.acceptCount_verifier`. This is a `#P`-completeness receipt,
    NOT a polynomial-time evaluator. -/
theorem canonicalAcceptSum118_eq_sharpSAT (C : CNF ℕ) :
    canonicalAcceptSum118 (encCNF C).length C = SharpSAT C := by
  classical
  unfold canonicalAcceptSum118
  rw [sum_propIndicator_eq_card_filter]
  have h := SharpSAT.acceptCount_verifier C
  simpa only [acceptCount] using h

/-- KERNEL-CHECKED ARITHMETIZATION IDENTITY: the integer signed sum at the
    all-+1 weighting is exactly the canonical `#SAT` count. -/
theorem gapWitnessSum118_canonical (C : CNF ℕ) :
    gapWitnessSum118 (encCNF C).length C (fun _ => 1) =
      (canonicalAcceptSum118 (encCNF C).length C : ℤ) := by
  classical
  unfold gapWitnessSum118 canonicalAcceptSum118
  push_cast
  refine Finset.sum_congr rfl ?_
  intro f _
  by_cases h : SharpSAT.verifier (C, List.ofFn f) = true <;>
    simp [h, propIndicator114]

/-- THE EXACT GAPP LANDING: `canonicalFiberSign118` is `(SharpSAT C : ℤ)`. -/
theorem canonicalFiberSign118_eq_sharpSAT (C : CNF ℕ) :
    canonicalFiberSign118 (encCNF C).length C = (SharpSAT C : ℤ) := by
  rw [canonicalFiberSign118, gapWitnessSum118_canonical,
    canonicalAcceptSum118_eq_sharpSAT]

/-- THE EXACT FAILING TERM OF MECHANISM 1 (sign nonnegativity): the canonical
    certificate space has no negative weights, so its GapP sign is a constant
    `≥ 0` and can never separate `q ≤ SharpSAT C` by sign cancellation. -/
theorem canonicalFiberSign118_nonneg (C : CNF ℕ) :
    0 ≤ canonicalFiberSign118 (encCNF C).length C := by
  rw [canonicalFiberSign118_eq_sharpSAT]
  exact_mod_cast (Nat.zero_le (SharpSAT C))

/-- KERNEL-CHECKED REDUCTION OF THE SIGN PREDICATE TO THE ORDER TARGET:
    `0 ≤ canonicalFiberSign118 - q ↔ q ≤ SharpSAT C`. Evaluating this sign in
    fixed polynomial degree k IS `OrderPredicate110` at granularity 1; the
    arithmetization changes the syntax, not the unpaid count. -/
theorem gapSignOrder118 (C : CNF ℕ) (q : ℕ) :
    0 ≤ canonicalFiberSign118 (encCNF C).length C - (q : ℤ) ↔
      q ≤ SharpSAT C := by
  rw [canonicalFiberSign118_eq_sharpSAT]
  omega

/-- THE ONLY DEGREE-BOUNDED COMPONENT: the canonical verifier (summand) is
    polynomial-time computable; the finite sum over `2^m` assignments is not. -/
theorem canonicalVerifier_deg118 :
    ∃ k : ℕ, ComputableInPolyDeg k SharpSAT.verifier
      (encProd encCNF encBits) encBool :=
  (computableInPolyTime_iff_exists_polyDeg).1
    SharpSAT.computableInPolyTime_verifier

/-- NON-RELATIVIZING SUBSTRATE WITNESS (kernel-checked): the canonical
    verifier rejects any `true` bit at a non-first-occurrence position, the
    structural property of `encCNF`'s variable list that makes the fiber
    multiplicity 1. An arbitrary oracle has no such property. -/
theorem canonical_nonFirst_false118 (C : CNF ℕ) (w : List Bool) (i : ℕ)
    (hi : i < w.length) (hfirst : SharpSAT.isFirst C i = false)
    (hcan : SharpSAT.canonical C w = true) : w.getD i false = false := by
  have h := (SharpSAT.canonical_eq_true_iff.mp hcan) i hi
  by_cases hw : w.getD i false = false
  · exact hw
  · have hwt : w.getD i false = true := by
      cases h' : w.getD i false <;> simp_all
    exact False.elim (by simpa [hfirst] using (h hwt))

/-- KERNEL-CHECKED `omega` COUNTEREXAMPLE (exact equality gives no order):
    an equality oracle answer `SharpSAT C = K` supplies no order information
    at any `q > K`, so arithmetizing equality does not arithmetize the
    threshold. -/
theorem equality_gives_no_order118 (C : CNF ℕ) (K q : ℕ)
    (hC : SharpSAT C = K) (hq : K < q) : ¬ q ≤ SharpSAT C := by
  omega

/-- STRONGER FORM: no CNF of count `K` witnesses the order at `q > K`. -/
theorem equality_oracle_not_order118 (K q : ℕ) (hq : K < q) :
    ¬ ∃ C : CNF ℕ, SharpSAT C = K ∧ q ≤ SharpSAT C := by
  rintro ⟨C, hC, hle⟩
  omega

/-- SEPARATE `[bits]`/`[actions]` PRICE of an equality-oracle search over
    all `2^p` binary targets: description costs `p` bits, finding the tie
    costs `2^p` actions. No sum of currencies (Fig 12 :125-126). -/
theorem eqQueryPrice118 (p : ℕ) :
    (Finset.range (2 ^ p)).card = 2 ^ p ∧
      Fintype.card (CanonicalSlice118 p) = 2 ^ p := by
  simp

/-- THEOREM 58.2 `N = 2^n` FULL-READ FLOOR against Mechanism 1:
    `unboundedSharpSAT101` produces a CNF with count above any `w`, while the
    canonical GapP sign is exactly that unbounded count. -/
theorem arithmetization_full_read_floor118 (w : ℕ) :
    ∃ C : CNF ℕ,
      w < SharpSAT C ∧
      canonicalFiberSign118 (encCNF C).length C = (SharpSAT C : ℤ) := by
  obtain ⟨C, hC⟩ := unboundedSharpSAT101 w
  exact ⟨C, hC, canonicalFiberSign118_eq_sharpSAT C⟩

/-- EXPLICIT NON-BRIDGE LEDGER (kernel-checked price/identity shape):
    Mechanism 1 lands exactly on `#SAT` at granularity 1 and additive 0, but
    every theorem above is a finite-cardinality / signed-sum identity, NOT a
    degree-`k` order decider on `Set.univ`. `OrderPredicate110`,
    `PPSubsetPCeqP48`, `thresholdComparisonEQ49`, `HalfCertShape k`, `hAbs`
    and `hPP` are NEVER inhabited and NEVER used as hypotheses. -/
theorem arithmetization_nonbridge118 (w : ℕ) :
    (∃ C : CNF ℕ,
      w < SharpSAT C ∧
      canonicalFiberSign118 (encCNF C).length C = (SharpSAT C : ℤ)) ∧
    (∃ k : ℕ, ComputableInPolyDeg k SharpSAT.verifier
      (encProd encCNF encBits) encBool) :=
  ⟨arithmetization_full_read_floor118 w, canonicalVerifier_deg118⟩

end ArithmetizationMechanism

section Calibration

#print axioms closureGamma118
#print axioms canonicalAcceptSum118
#print axioms gapWitnessSum118
#print axioms canonicalFiberSign118
#print axioms canonicalAcceptSum118_eq_sharpSAT
#print axioms gapWitnessSum118_canonical
#print axioms canonicalFiberSign118_eq_sharpSAT
#print axioms canonicalFiberSign118_nonneg
#print axioms gapSignOrder118
#print axioms canonicalVerifier_deg118
#print axioms canonical_nonFirst_false118
#print axioms equality_gives_no_order118
#print axioms equality_oracle_not_order118
#print axioms eqQueryPrice118
#print axioms arithmetization_full_read_floor118
#print axioms arithmetization_nonbridge118

end Calibration

end FrontierNonRel118_b01
