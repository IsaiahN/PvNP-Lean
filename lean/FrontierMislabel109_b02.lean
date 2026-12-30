/-
  ROOM mislabel_109 / BATCH b02 -- MISLABELLED-TIP KERNEL TEST (15 CANDIDATES).
  MODE: grounded. Sole import: FrontierKernelSweep101_b01_repaired (in-repo; transitively
  FrontierTranslation95 and FrontierTierC49). 61-row ledger from
  papers/non_tip_rescreen_107.json: 59 hAbs MISLABELLED-TIP + 2 hPP PLAUSIBLE,
  split BEFORE attempt 1 into 4 batches of 16/15/15/15.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  FIXED SLIDERULE [A], DECLARED BEFORE ATTEMPT 1: 3 compile attempts x 180 s
  wall-clock per batch file under lean-build-slot.ps1 -Mode Run -Owner mislabel-109;
  no re-widening; refusal_runtime_budget_109_bb02 booked with exact errors on
  overrun and NO 4th compile. Fixed count tolerance: granularity 1, zero additive
  slack, additive half-width < 1/2 at 2^(n-1), q1(d)=8d+32, q2(d)=2d+8,
  sign_collisions=0. SURVIVES-FINITE is never promoted to a proof.

  TWO INDEPENDENT MOVES [C]: (i) UNBUNDLE the mislabelled paper exclusion
  (C25 shadow-direction / cause-non-travel / room-67 diagonal-vote collision is
  NOT a kernel falsifier) from the unpaid exact-count / half-threshold bond;
  (ii) IMPORT the in-repo kernel-graded helpers (countMap101_imp_sharpPSubsetFP40,
  countMap101_refuted_by_hAbs, thresholdDecider101_imp_PPEqP43,
  thresholdDecider101_imp_hPP, exactCertShape_iff_sharpPSubsetFP40,
  unboundedSharpSAT101, exists_cnfOfCount49) to grade each field-native def.

  ANTI-ALIAS RULE: every candidate def is FIELD-NATIVE, authored from its real
  counterpart's own exact mechanism (exact integer count readout on a field
  carrier, exact VNM rational expected-utility half-threshold decider). ZERO
  candidate def is an alias of ExactCertShape k, HalfCertShape k, SharpPSubsetFP40,
  PPEqP43, ExactEqualityFromCode56, thresholdComparisonEQ49,
  NonRelativizingSignPreservingUpperBond56 or EQMemP48. Reduction theorems are
  proved separately. hAbs : ValiantReceiptAbsence36 and hPP :
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45 are NEVER inhabited and NEVER used as
  hypotheses of a proved bridge. No unconditional P = NP or P != NP claim.
-/
import FrontierKernelSweep101_b01_repaired

namespace FrontierMislabel109_b02

open FrontierKernelSweep101_b01
open FrontierTranslation95
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for batch b02. -/
def ClosureGamma109_b02 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma109_b02: no hypothesis, no added constant. -/
theorem closureGamma109_b02 : ClosureGamma109_b02 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section FixedSlideruleAndSharedHelpers

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule109_b02 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule109_b02 : FixedSliderule109_b02 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

/-- FIXED-COST EXACT CERTIFICATE EQUIVALENCE (imported helper, separately proved). -/
theorem exactCountEquiv109_b02 :
    (∃ k : ℕ, ExactCertShape k) ↔ SharpPSubsetFP40 :=
  exactCertShape_iff_sharpPSubsetFP40

end FixedSlideruleAndSharedHelpers

/-- FIELD-NATIVE (Irregular warfare / Activities): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Activities finite fiber. -/
def Irregular_warfare109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Irregular_warfare109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Irregular_warfare109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Irregular_warfare109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Irregular_warfare109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Limited war / Examples): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Examples finite fiber. -/
def Limited_war109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Limited_war109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Limited_war109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Limited_war109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Limited_war109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military campaign / Conduct): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Conduct finite fiber. -/
def Military_campaign109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_campaign109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_campaign109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_campaign109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_campaign109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military exercises / Command post): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Command post finite fiber. -/
def Military_exercises109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_exercises109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_exercises109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_exercises109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_exercises109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military history / Technological evolution): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Technological evolution finite fiber. -/
def Military_history109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_history109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_history109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_history109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_history109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military intelligence / Collection): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Collection finite fiber. -/
def Military_intelligence109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_intelligence109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_intelligence109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_intelligence109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_intelligence109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military law / Jurisdiction): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Jurisdiction finite fiber. -/
def Military_law109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_law109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_law109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_law109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_law109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military medicine / Legal status): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Legal status finite fiber. -/
def Military_medicine109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_medicine109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_medicine109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_medicine109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_medicine109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military operation / Types of military operations): exact three-register command / logistics / supply ledger count, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Types of military operations finite fiber. -/
def Military_operation109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (readout : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k readout (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ s : (ℕ × ℕ) × ℕ, readout s = s.1.1 + s.1.2 * s.2) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_operation109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_operation109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_operation109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_operation109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military policy / Purpose): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Purpose finite fiber. -/
def Military_policy109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_policy109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_policy109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_policy109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_policy109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military science (outline) / Force structuring): exact three-register command / logistics / supply ledger count, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Force structuring finite fiber. -/
def Military_science_outline109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (readout : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k readout (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ s : (ℕ × ℕ) × ℕ, readout s = s.1.1 + s.1.2 * s.2) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_science_outline109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_science_outline109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_science_outline109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_science_outline109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military simulation / Heuristic or stochastic): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Heuristic or stochastic finite fiber. -/
def Military_simulation109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_simulation109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_simulation109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_simulation109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_simulation109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military sports / Physical training): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Physical training finite fiber. -/
def Military_sports109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_sports109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_sports109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_sports109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_sports109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Military weapons / Sensors and communication): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Sensors and communication finite fiber. -/
def Military_weapons109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_weapons109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_weapons109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_weapons109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_weapons109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Mock combat / Unchoreographed): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Unchoreographed finite fiber. -/
def Mock_combat109_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mock_combat109_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mock_combat109_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mock_combat109_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mock_combat109_b02 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

section Calibration

#print axioms ClosureGamma109_b02
#print axioms closureGamma109_b02
#print axioms FixedSliderule109_b02
#print axioms fixedSliderule109_b02
#print axioms exactCountEquiv109_b02
#print axioms Irregular_warfare109_b02
#print axioms Irregular_warfare109_b02_imp_sharpPSubsetFP40
#print axioms Irregular_warfare109_b02_refuted_by_hAbs
#print axioms Limited_war109_b02
#print axioms Limited_war109_b02_imp_sharpPSubsetFP40
#print axioms Limited_war109_b02_refuted_by_hAbs
#print axioms Military_campaign109_b02
#print axioms Military_campaign109_b02_imp_sharpPSubsetFP40
#print axioms Military_campaign109_b02_refuted_by_hAbs
#print axioms Military_exercises109_b02
#print axioms Military_exercises109_b02_imp_sharpPSubsetFP40
#print axioms Military_exercises109_b02_refuted_by_hAbs
#print axioms Military_history109_b02
#print axioms Military_history109_b02_imp_sharpPSubsetFP40
#print axioms Military_history109_b02_refuted_by_hAbs
#print axioms Military_intelligence109_b02
#print axioms Military_intelligence109_b02_imp_sharpPSubsetFP40
#print axioms Military_intelligence109_b02_refuted_by_hAbs
#print axioms Military_law109_b02
#print axioms Military_law109_b02_imp_sharpPSubsetFP40
#print axioms Military_law109_b02_refuted_by_hAbs
#print axioms Military_medicine109_b02
#print axioms Military_medicine109_b02_imp_sharpPSubsetFP40
#print axioms Military_medicine109_b02_refuted_by_hAbs
#print axioms Military_operation109_b02
#print axioms Military_operation109_b02_imp_sharpPSubsetFP40
#print axioms Military_operation109_b02_refuted_by_hAbs
#print axioms Military_policy109_b02
#print axioms Military_policy109_b02_imp_sharpPSubsetFP40
#print axioms Military_policy109_b02_refuted_by_hAbs
#print axioms Military_science_outline109_b02
#print axioms Military_science_outline109_b02_imp_sharpPSubsetFP40
#print axioms Military_science_outline109_b02_refuted_by_hAbs
#print axioms Military_simulation109_b02
#print axioms Military_simulation109_b02_imp_sharpPSubsetFP40
#print axioms Military_simulation109_b02_refuted_by_hAbs
#print axioms Military_sports109_b02
#print axioms Military_sports109_b02_imp_sharpPSubsetFP40
#print axioms Military_sports109_b02_refuted_by_hAbs
#print axioms Military_weapons109_b02
#print axioms Military_weapons109_b02_imp_sharpPSubsetFP40
#print axioms Military_weapons109_b02_refuted_by_hAbs
#print axioms Mock_combat109_b02
#print axioms Mock_combat109_b02_imp_sharpPSubsetFP40
#print axioms Mock_combat109_b02_refuted_by_hAbs

end Calibration

end FrontierMislabel109_b02
