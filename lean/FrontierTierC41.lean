/-
  Tier C (SETTLEMENT / GENERATIVE, Tier C41) — the single remaining bridge
  condition `MissingUnarySharpBridge40`. MODE: grounded. User word: "Try to
  work on tier C."

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = in-repo TierC up to
  `FrontierTierC40` + TierB CLOSED (`3a4d9136`) + cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as
  `ClosureGamma41`, witnessed by `closureGamma41`. `hAbs : ValiantReceiptAbsence36`,
  `MissingSharpCountToPNeNP40` and `MissingUnarySharpBridge40` are NEVER inhabited
  in this room; the first two are explicitly OUT of scope.

  SINGLE ROOM QUESTION: Does `MissingUnarySharpBridge40 ≡ ValiantSharpBridge36 ≡
  (ValiantReceiptAbsence36 → TierC34SharpCount)` hold, or is it unremovable in
  `closure(Γ)`?

  VERDICT: EQUIVALENCE DISCHARGED (kernel-checked) + GENUINE-ABSENCE BOOKING.
  Two independent moves ([C]):

    (1) UNBUNDLE / NEW-BOND. The existential in `ValiantSharpBridge36` is
        illusory: `bridge_witness_iff_canonical41` proves every witness G with
        `ValiantCountFrame G ∧ EffectiveCountClosure G` forces the canonical
        `AdmBitProgClass` witness and hence `TierC34SharpCount`. The exact
        binary-to-unary bond needed to derive `TierC34SharpCount` from the
        binary `#P`-complete exhibit `zeroSatCount39` is named as
        `BinaryToUnaryBridge41 := AdmBitProgClass satCircuit →
        ZeroSatFP39 zeroSatCount39`, and `bridge_iff_binaryToUnaryBridge41`
        proves it is EQUIVALENT to `MissingUnarySharpBridge40` (classical
        case split on `hAbs` via `valiantReceiptAbsence36_iff_zeroSatSharpCount39`).
        The generated unary-indexed candidate `UnaryIndexedBridge41` prices
        description bits in `encCNF` and actions in `encUnary` (matching
        `AdmBitProg.cost`); `unaryIndexedBridge41_refutes_absence` proves that
        any such bridge modulo `BinomialMajorityAtom38` refutes `hAbs`, so it
        is unavailable under the room's condition. Neither refuted canonical
        component is repaired.

    (2) IMPORT-OR-ABSENCE / OBSTRUCTION. Generalizing tierc-38's finite
        witnesses: `zero_count_obstruction41` and `no_count_preserving_map41`
        show that NO function whatsoever (computable or not) preserves counts
        from `zeroSatCount39` / `SharpThreeSAT` into `fun n => ⌊satCircuit n⌋₊`
        (at `[[]]`, `0` vs `≥ 1`); `not_FP_pow2_encNat41` and
        `aligned_vs_binary_price41` price the unary-vs-binary runtime mismatch
        for `.pow2 .id` (`2^n` in `encUnary` poly-time, not in `encNat` FP).
        The terminal booking is EXACT on both sides:
        `not_bridge_iff_absence_and_admit41` proves
        `¬ MissingUnarySharpBridge40 ↔ ValiantReceiptAbsence36 ∧
        AdmBitProgClass satCircuit`. So refuting the bridge would require
        proving `#P ⊄ FP` AND a poly-cost program for `satCircuit`, while
        proving it requires the binary-to-unary bond above. Both are external
        to `closure(Γ)`: genuine absence, not an unprovable-in-principle
        mathematical falsehood.

  SLIDERULE ([A]): fixed budget 3 compile attempts x 180 s wall-clock under
  `lean-build-slot.ps1`; refusal booked on drift, never re-widened. Monty-Hall
  fractional coverage ([B]) is search only. NO proof of `hAbs`, NO proof of
  `MissingSharpCountToPNeNP40`, NO re-issue of `TierCSharp`, NO rebanding of
  `BinaryRuntimeAdequate`, NO free oracle atom, NO `native_decide`, NO
  unconditional P=NP/P!=NP claim. No other `FrontierTierC*.lean` or
  `FrontierB3bMint*.lean` file is edited.
-/
import FrontierTierC40

namespace FrontierTierC

namespace TierC41

open FrontierTierC.TierC39
open FrontierTierC.TierC38
open FrontierTierC.TierC37
open FrontierTierC.TierC36
open FrontierTierC.TierC35
open FrontierTierC.TierC34
open FrontierTierC.TierC15
open FrontierB3bMint
open FrontierB3bMint.Mint153
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC40`, Tier B CLOSED at `3a4d9136`, and the pinned
    cslib-frontier revision. Declared as a formal condition per room; the
    universe outside it is unclosed. -/
def ClosureGamma41 : Prop :=
  TierC40.ClosureGamma40

/-- WITNESS OF `ClosureGamma41`: no hypothesis, no added axiom. -/
theorem closureGamma41 : ClosureGamma41 :=
  TierC40.closureGamma40

end ClosureDeclaration

section Equivalence

/-- DISCHARGED (definition): the booked term IS `ValiantSharpBridge36`. -/
theorem missingUnarySharpBridge40_iff_valiantSharpBridge36 :
    TierC40.MissingUnarySharpBridge40 ↔ ValiantSharpBridge36 :=
  Iff.rfl

/-- DISCHARGED (tierc-40 canonical witness chain, from tierc-35/36/37):
    `MissingUnarySharpBridge40` is EXACTLY `hAbs → TierC34SharpCount`, with no
    outer `hAbs` hypothesis. -/
theorem missingUnarySharpBridge40_iff_absence_imp_sharpCount :
    TierC40.MissingUnarySharpBridge40 ↔
      (ValiantReceiptAbsence36 → TierC34SharpCount) :=
  TierC40.canonicalWitness_chain40.2.2

/-- DISCHARGED: the requested three-way identification in one term. -/
theorem missingUnarySharpBridge40_three_way41 :
    TierC40.MissingUnarySharpBridge40 ↔
      ValiantSharpBridge36 ∧ (ValiantReceiptAbsence36 → TierC34SharpCount) := by
  constructor
  · intro h
    exact ⟨missingUnarySharpBridge40_iff_valiantSharpBridge36.1 h,
      missingUnarySharpBridge40_iff_absence_imp_sharpCount.1 h⟩
  · rintro ⟨h, _⟩
    exact missingUnarySharpBridge40_iff_valiantSharpBridge36.2 h

end Equivalence

section UnbundleBridge

/-- UNBUNDLE (MOVE 1a): the existential quantifier over `G` in
    `ValiantSharpBridge36` carries NO extra freedom. Any `G` satisfying the
    frame and effective closure forces `TierC34SharpCount`, which is exactly
    the canonical `AdmBitProgClass` witness condition (tierc-37). Hence no
    alternative class built from the binary `zeroSatCount39` exhibit can avoid
    the unary sharp field by changing `G`. -/
theorem bridge_witness_iff_canonical41 :
    (∃ G : (Nat → ℝ) → Prop, ValiantCountFrame G ∧ EffectiveCountClosure G) ↔
      (ValiantCountFrame AdmBitProgClass ∧ EffectiveCountClosure AdmBitProgClass) := by
  constructor
  · rintro ⟨G, hFrame, hClosure⟩
    exact admBitProgClass_witness_iff37.2 (valiant_receipt_imp_sharpCount G hFrame hClosure)
  · intro h
    exact ⟨AdmBitProgClass, h⟩

/-- THE NEW-BOND CANDIDATE (MOVE 1b): the exact binary-to-unary transfer that
    would derive `TierC34SharpCount` from the binary `#P`-complete exhibit
    `zeroSatCount39`. It prices the two worlds in their own currencies:
    `AdmBitProgClass` (poly-unary structural cost) on the left, cslib binary
    `ComputableInPolyTime _ encCNF encNat` on the right. -/
def BinaryToUnaryBridge41 : Prop :=
  AdmBitProgClass satCircuit → ZeroSatFP39 zeroSatCount39

/-- DISCHARGED (classical unbundling): the bridge condition is EXACTLY the new
    bond. Forward: if `hAbs`, `TierC34SharpCount` makes the antecedent false;
    if `¬ hAbs`, the tierc-40 equivalence gives `ZeroSatFP39 zeroSatCount39`
    outright. Reverse: compose the bond with tierc-39's transfer of `hAbs`. -/
theorem bridge_iff_binaryToUnaryBridge41 :
    TierC40.MissingUnarySharpBridge40 ↔ BinaryToUnaryBridge41 := by
  rw [missingUnarySharpBridge40_iff_absence_imp_sharpCount]
  constructor
  · intro h hSat
    by_cases hAbs : ValiantReceiptAbsence36
    · exact False.elim ((h hAbs) hSat)
    · have hZ : ZeroSatFP39 zeroSatCount39 := by
        have hiff := TierC40.valiantReceiptAbsence36_iff_zeroSatSharpCount39
        exact not_not.mp (fun hp => hAbs (hiff.2 hp))
      exact hZ
  · intro hBond hAbs hSat
    exact valiantReceiptAbsence_imp_zeroSatSharpCount39 hAbs (hBond hSat)

end UnbundleBridge

section UnaryIndexedCandidate

/-- THE GENERATED UNARY-INDEXED BRIDGE CANDIDATE (MOVE 1c). Description price
    is paid in binary (`encCNF` input to `r`); action price is paid in unary
    (`encUnary` output of `r`, matching `AdmBitProg.cost`'s polynomial in the
    VALUE `n`). No repair of M1 (count-preserving map into `satCircuit`) or M2
    (compiler into binary FP) is attempted. -/
def UnaryIndexedBridge41 : Prop :=
  ∃ r : CNF ℕ → Nat, ComputableInPolyTime r encCNF encUnary ∧
    ∃ p : AdmBitProg, (∃ K c, ∀ n, p.cost n ≤ c * (n + 1) ^ K) ∧
      ∀ φ, zeroSatCount39 φ = p.eval (r φ)

/-- DISCHARGED: any such unary-indexed emulator of the binary exhibit compiles
    (via tierc-38's aligned compiler modulo the binomial-majority atom) into a
    binary poly-time algorithm for `SharpThreeSAT`, hence REFUTES `hAbs`. So
    under the room's formal condition this generated candidate is unavailable;
    the residue is the exact bond `BinaryToUnaryBridge41`, not a new exhibit. -/
theorem unaryIndexedBridge41_refutes_absence (hAdm : BinomialMajorityAtom38)
    (hU : UnaryIndexedBridge41) : ¬ ValiantReceiptAbsence36 := by
  intro hAbs
  obtain ⟨r, hr, p, hpoly, hpres⟩ := hU
  have hpUnary : ComputableInPolyTime (fun n => p.eval n) encUnary encNat :=
    alignedRuntimeCompiler_core38 hAdm p hpoly
  have hComp : ComputableInPolyTime zeroSatCount39 encCNF encNat := by
    have hc : ComputableInPolyTime (fun φ => p.eval (r φ)) encCNF encNat :=
      hpUnary.comp hr
    have hfun : (fun φ : CNF ℕ => p.eval (r φ)) = zeroSatCount39 := by
      funext φ
      exact (hpres φ).symm
    rwa [hfun] at hc
  have hSharpComp : ComputableInPolyTime SharpThreeSAT encCNF encNat := by
    have hc : ComputableInPolyTime (fun φ => zeroSatCount39 (guardThree39 φ))
        encCNF encNat :=
      hComp.comp computableInPolyTime_guardThree39
    have hfun : (fun φ : CNF ℕ => zeroSatCount39 (guardThree39 φ)) = SharpThreeSAT := by
      funext φ
      by_cases hg : φ.all (fun c => decide (c.length ≤ 3)) = true
      · rw [show guardThree39 φ = φ by simp [guardThree39, hg]]
        exact zeroSatCount39_eq_sharpThreeSAT_of_width φ hg
      · rw [show guardThree39 φ = ([[]] : CNF ℕ) by simp [guardThree39, hg]]
        rw [zeroSatCount39_emptyClause]
        simp [SharpThreeSAT, hg]
    rwa [hfun] at hc
  exact hAbs hSharpComp

end UnaryIndexedCandidate

section FiniteObstructions

/-- MOVE 2a: FINITE ZERO-COUNT OBSTRUCTION, generalized from tierc-38's M1 to
    the new binary exhibit and to ARBITRARY maps (no computability hypothesis).
    At `[[]]`, `zeroSatCount39 [[]] = 0` while `⌊satCircuit n⌋₊ ≥ 1` for all n. -/
theorem zero_count_obstruction41 (r : CNF ℕ → ℕ) :
    zeroSatCount39 ([[]] : CNF ℕ) ≠ ⌊satCircuit (r ([[]] : CNF ℕ))⌋₊ := by
  rw [zeroSatCount39_emptyClause]
  have hpos := satCircuit_floor_pos38 (r ([[]] : CNF ℕ))
  omega

/-- MOVE 2a (corollary): NO count-preserving map from `zeroSatCount39` into
    `fun n => ⌊satCircuit n⌋₊` exists, computable or not. -/
theorem no_count_preserving_map41 :
    ¬ ∃ r : CNF ℕ → ℕ, ∀ φ, zeroSatCount39 φ = ⌊satCircuit (r φ)⌋₊ := by
  rintro ⟨r, hpres⟩
  exact zero_count_obstruction41 r (hpres [[]])

/-- MOVE 2b: the single program `.pow2 .id` is NOT binary-poly-time under
    `encNat`/`encNat`, by cslib's output-length bound and
    `TierC3.exists_pow_gt_mul` (verbatim finite witness from tierc-38). -/
theorem not_FP_pow2_encNat41 :
    ¬ ComputableInPolyTime (fun n : Nat => 2 ^ n) encNat encNat := by
  intro hPT
  obtain ⟨c, d, hbd⟩ := encNat_size_le_time_of_polyTime38 hPT
  obtain ⟨m, hm⟩ := FrontierTierC.TierC3.exists_pow_gt_mul d c
  have hsizePow : Nat.size (2 ^ (2 ^ m - 1)) = 2 ^ m := by
    rw [Nat.size_pow, Nat.sub_add_cancel]
    exact Nat.one_le_pow m 2 (by norm_num)
  have hsizeArg : Nat.size (2 ^ m - 1) ≤ m :=
    Nat.size_le.mpr (Nat.sub_lt (by positivity) (by norm_num))
  have hle := hbd (2 ^ m - 1)
  rw [hsizePow] at hle
  have hpoly : c * (Nat.size (2 ^ m - 1) + 1) ^ d ≤ c * (m + 1) ^ d :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
  omega

/-- MOVE 2b (price separation, Fig 14 :153-155): the same program is
    poly-time when the description is paid in `encUnary` (length n, matching
    `AdmBitProg.cost`), but not when paid in `encNat` (length log₂ n). The two
    prices are separate terms, never averaged. -/
theorem aligned_vs_binary_price41 (hAdm : BinomialMajorityAtom38) :
    ComputableInPolyTime (fun n : Nat => 2 ^ n) encUnary encNat ∧
      ¬ ComputableInPolyTime (fun n : Nat => 2 ^ n) encNat encNat :=
  ⟨pow2_id_polyTime_unary38 hAdm, not_FP_pow2_encNat41⟩

/-- Both tierc-38 canonical bridge components remain unconditionally refuted. -/
theorem canonical_components_refuted41 :
    ¬ MissingParsimoniousReduction37 ∧ ¬ MissingRuntimeCompiler37 :=
  ⟨not_missing_parsimoniousReduction37, not_missing_runtimeCompiler37⟩

end FiniteObstructions

section ExactAbsenceBooking

/-- THE TERMINAL ABSENCE IS EXACT ON BOTH SIDES. Refuting
    `MissingUnarySharpBridge40` would require proving BOTH
    `ValiantReceiptAbsence36` (`#P ⊄ FP`) AND `AdmBitProgClass satCircuit` (a
    poly-cost program for the sharp count). Neither is available in
    `closure(Γ)`, so the bridge is neither provable nor refutable here. -/
theorem not_bridge_iff_absence_and_admit41 :
    ¬ TierC40.MissingUnarySharpBridge40 ↔
      ValiantReceiptAbsence36 ∧ AdmBitProgClass satCircuit := by
  rw [missingUnarySharpBridge40_iff_absence_imp_sharpCount]
  constructor
  · intro h
    have hA : ValiantReceiptAbsence36 := by
      by_contra hnA
      exact h (fun hAbs => False.elim (hnA hAbs))
    refine ⟨hA, ?_⟩
    by_contra hnSat
    exact h (fun _ => hnSat)
  · rintro ⟨hA, hSat⟩ hImp
    exact (hImp hA) hSat

/-- VERDICT RECORD (conditional on `hAbs`, never inhabited in `closure(Γ)`):
    the three-way equivalence, the exact binary-to-unary bond, the refuted
    unary-indexed candidate, both finite obstructions, and the exact absence. -/
theorem tierc41_verdict (hAbs : ValiantReceiptAbsence36) :
    ClosureGamma41 ∧
      (TierC40.MissingUnarySharpBridge40 ↔ ValiantSharpBridge36) ∧
      (TierC40.MissingUnarySharpBridge40 ↔
        (ValiantReceiptAbsence36 → TierC34SharpCount)) ∧
      (TierC40.MissingUnarySharpBridge40 ↔ BinaryToUnaryBridge41) ∧
      ((∃ G : (Nat → ℝ) → Prop, ValiantCountFrame G ∧ EffectiveCountClosure G) ↔
        (ValiantCountFrame AdmBitProgClass ∧ EffectiveCountClosure AdmBitProgClass)) ∧
      (BinomialMajorityAtom38 → UnaryIndexedBridge41 →
        ¬ ValiantReceiptAbsence36) ∧
      (¬ ∃ r : CNF ℕ → ℕ, ∀ φ, zeroSatCount39 φ = ⌊satCircuit (r φ)⌋₊) ∧
      ¬ MissingParsimoniousReduction37 ∧ ¬ MissingRuntimeCompiler37 ∧
      (¬ TierC40.MissingUnarySharpBridge40 ↔
        ValiantReceiptAbsence36 ∧ AdmBitProgClass satCircuit) := by
  refine ⟨closureGamma41,
    missingUnarySharpBridge40_iff_valiantSharpBridge36,
    missingUnarySharpBridge40_iff_absence_imp_sharpCount,
    bridge_iff_binaryToUnaryBridge41,
    bridge_witness_iff_canonical41,
    unaryIndexedBridge41_refutes_absence,
    no_count_preserving_map41,
    canonical_components_refuted41.1,
    canonical_components_refuted41.2,
    not_bridge_iff_absence_and_admit41⟩

end ExactAbsenceBooking

section Calibration

#print axioms closureGamma41
#print axioms missingUnarySharpBridge40_iff_valiantSharpBridge36
#print axioms missingUnarySharpBridge40_iff_absence_imp_sharpCount
#print axioms missingUnarySharpBridge40_three_way41
#print axioms bridge_witness_iff_canonical41
#print axioms bridge_iff_binaryToUnaryBridge41
#print axioms unaryIndexedBridge41_refutes_absence
#print axioms zero_count_obstruction41
#print axioms no_count_preserving_map41
#print axioms not_FP_pow2_encNat41
#print axioms aligned_vs_binary_price41
#print axioms canonical_components_refuted41
#print axioms not_bridge_iff_absence_and_admit41
#print axioms tierc41_verdict

end Calibration

end TierC41

end FrontierTierC
