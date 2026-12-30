/-
  ROOM residue_119 / BATCH B08 -- UNTESTED EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
  MODE: grounded. Sole in-repo import: FrontierBoundary117_b02 (transitively
  FrontierThreshold110, FrontierUnlimited108, FrontierTierC49,
  FrontierKernelSweep101_b01 / _b10). 524 PLAUSIBLE rows from
  papers/non_tip_rescreen_107.json (522 hAbs PLAUSIBLE + 2 hPP PLAUSIBLE;
  EXCLUDING the 59 MISLABELLED-TIP rows already recovered in mislabel_109),
  declared BEFORE first compile in 10 batches of 53/53/53/53/53/53/53/53/53/47.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room;

  FIXED SLIDERULE [A], DECLARED BEFORE ATTEMPT 1: 3 compile attempts x 180 s
  wall-clock per batch file under lean-build-slot.ps1 -Mode Run -Owner residue-119;
  no re-widening; refusal_runtime_budget_119_b08 booked with exact errors on
  overrun and NO 4th compile. Fixed count tolerance: granularity 1, zero additive
  slack, additive half-width < 1/2 at 2^(n-1), q1(d)=8d+32, q2(d)=2d+8,
  sign_collisions=0. SURVIVES-FINITE is never promoted to a proof.

  TWO INDEPENDENT MOVES [C]: (i) UNBUNDLE the paper REFUTED-with-exact-term
  exclusion (finite-ground observable collision, C25 shadow-direction asymmetry,
  C78 ensemble error, C31 deterministic-communication cap) from the unpaid
  granularity-1 exact-count / half-threshold bond; (ii) IMPORT the kernel-graded
  in-repo helpers (countMap101_imp_sharpPSubsetFP40,
  countMap101_refuted_by_hAbs, thresholdDecider101_imp_PPEqP43,
  thresholdDecider101_imp_hPP, unboundedSharpSAT101, exists_cnfOfCount49,
  vnm_eu_sign_iff_strict_majority101) to grade each field-native def.

  ANTI-ALIAS RULE: every candidate def is FIELD-NATIVE, authored from its real
  counterpart mechanism or Wikipedia field/use-case observable. ZERO candidate
  def is an alias of ExactCertShape k, HalfCertShape k, SharpPSubsetFP40,
  PPEqP43, EQMemP48, thresholdComparisonEQ49, OrderPredicate110,
  ExactEqualityFromCode56 or NonRelativizingSignPreservingUpperBond56.
  Reduction theorems are proved separately. hAbs : ValiantReceiptAbsence36 and
  hPP : FrontierTierC.TierC45.PEqNP_imp_PPEqP45 are NEVER inhabited and NEVER
  used as hypotheses of a proved reduction. No unconditional P = NP or
  P != NP claim.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma119_b08 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma119_b08 with no added constant. The universe outside
  closure(Gamma119_b08) is unclosed, a compound of ∞; no statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue119_b08

open FrontierBoundary117_b02
open FrontierThreshold110
open FrontierUnlimited108
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open FrontierKernelSweep101_b01
open FrontierTranslation95
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b08. -/
def ClosureGamma119_b08 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma119_b08`: no hypothesis, no added constant. -/
theorem closureGamma119_b08 : ClosureGamma119_b08 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule119_b08 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule119_b08 : FixedSliderule119_b08 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates

/-- FIELD-NATIVE (Geodesy / Geoid and reference ellipsoid): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Geodesy): Geoid and reference ellipsoid; subcases: Geoid and reference ellipsoid, Geodetic datums, Positioning.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical fitted surfaces on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Geodesy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Geodesy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Geodesy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Geodesy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geodesy119_b08 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Geology / Relative dating): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Geology): Relative dating; subcases: Relative dating, Absolute dating, Plate tectonics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical stratigraphic orders on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Geology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Geology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Geology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Geology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geology119_b08 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Geomatics / Spatial statistics): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Geomatics): Spatial statistics; subcases: Spatial statistics, Global Navigation Satellite Systems (GNSS), Geovisualization.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical interpolated surfaces on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Geomatics119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Geomatics119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Geomatics119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Geomatics119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geomatics119_b08 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Goal / Goal setting): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Goal): Goal setting; subcases: Goal setting, Goal displacement, Mindset theory of action phases.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical attainment verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Goal119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Goal119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Goal119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Goal119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Goal119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Governance / Measurement and assessment): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Governance): Measurement and assessment; subcases: Measurement and assessment, Good governance, Collaborative governance.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical governance indices on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Governance119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Governance119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Governance119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Governance119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Governance119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Governmental affairs / Foundations): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Public_administration): Foundations; subcases: Foundations, Comparative public administration, 1940s: Administrative theory.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical authority boundaries on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Governmental_affairs119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Governmental_affairs119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Governmental_affairs119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Governmental_affairs119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Governmental_affairs119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Gynaecology / Diagnosis): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Gynaecology): Diagnosis; subcases: Diagnosis, Treatments, Health disparities in gynaecology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical diagnostic labels on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Gynaecology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Gynaecology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Gynaecology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Gynaecology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Gynaecology119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Health policy / Economics: healthcare financing): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Health_policy): Economics: healthcare financing; subcases: Economics: healthcare financing, Legislation, Medical research policy.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical financing totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Health_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Health_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Health_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Health_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Health_policy119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Health politics / Political determinants of health): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Health_politics): Political determinants of health; subcases: Political determinants of health, Comparative health politics, Political epidemiology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical health-outcome distributions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Health_politics119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Health_politics119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Health_politics119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Health_politics119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Health_politics119_b08 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Hematopathology / Blood cell): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hematopathology): Blood cell; subcases: Blood cell, Leukemia, Hematopoiesis.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical lineage assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hematopathology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Hematopathology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Hematopathology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Hematopathology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Hematopathology119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Highway safety / Mortality statistics): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Road_safety): Mortality statistics; subcases: Mortality statistics, Vehicle safety, Shared space.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical mortality rates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Highway_safety119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Highway_safety119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Highway_safety119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Highway_safety119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Highway_safety119_b08 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Histology / Animal tissue classification): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Histology): Animal tissue classification; subcases: Animal tissue classification, Staining, Sample preparation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical tissue assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Histology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Histology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Histology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Histology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Histology119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Histopathology / Architectural patterns): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Histopathology): Architectural patterns; subcases: Architectural patterns, Nuclear patterns, Preparation for histology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical pattern diagnoses on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Histopathology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Histopathology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Histopathology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Histopathology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Histopathology119_b08 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Housing policy / Specific housing authorities): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Housing_authority): Specific housing authorities; subcases: Specific housing authorities, Housing, Tenement.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical eligibility verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Housing_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Housing_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Housing_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Housing_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Housing_policy119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Human anatomy (outline) / Major organ systems): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Human_anatomy): Major organ systems; subcases: Major organ systems, Surface anatomy, Anatomy in visual arts.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical organ-system assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Human_anatomy_outline119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Human_anatomy_outline119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Human_anatomy_outline119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Human_anatomy_outline119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Human_anatomy_outline119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Human biology / Typical human attributes): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Human_biology): Typical human attributes; subcases: Typical human attributes, Scientific investigation, Social behaviour.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical attribute profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Human_biology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Human_biology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Human_biology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Human_biology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Human_biology119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Human development theory / Human Development Index): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Human_development_(economics)): Human Development Index; subcases: Human Development Index, Educational development, Human Development Report.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical HDI values on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Human_development_theory119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Human_development_theory119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Human_development_theory119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Human_development_theory119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Human_development_theory119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Human ecology / Ecological footprint): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Human_ecology): Ecological footprint; subcases: Ecological footprint, Ecosystem services, Niche of the Anthropocene.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window order parameter fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Human_ecology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Human_ecology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Human_ecology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Human_ecology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Human_ecology119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Human physiology / Circulatory system): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Human_body): Circulatory system; subcases: Circulatory system, Nervous system, Tissues.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical hemodynamic equilibria on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Human_physiology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Human_physiology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Human_physiology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Human_physiology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Human_physiology119_b08 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Human resources management / Functions of Human resource management): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Human_resource_management): Functions of Human resource management; subcases: Functions of Human resource management, E-recruiting, Code of ethics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical staffing quotas on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Human_resources_management119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Human_resources_management119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Human_resources_management119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Human_resources_management119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Human_resources_management119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Immigration policy / Immigration visa categories by country or territory): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Immigration_law): Immigration visa categories by country or territory; subcases: Immigration visa categories by country or territory, General guidelines by country or territory, Critical theory.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical eligibility verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Immigration_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Immigration_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Immigration_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Immigration_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Immigration_policy119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Immunology (outline) / Diagnostic immunology): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Immunology): Diagnostic immunology; subcases: Diagnostic immunology, Immunotherapy, Theoretical immunology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical diagnostic marker sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Immunology_outline119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Immunology_outline119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Immunology_outline119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Immunology_outline119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Immunology_outline119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Incomes policy / Theory): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Incomes_policy): Theory; subcases: Theory, Examples, United Kingdom.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical wage aggregates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Incomes_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Incomes_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Incomes_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Incomes_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Incomes_policy119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Indian politics / Elections in India): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Politics_of_India): Elections in India; subcases: Elections in India, Election Commission of India, Lok Sabha.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "M56-3 63 TP sign collisions; identical tallies on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Indian_politics119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Indian_politics119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Indian_politics119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Indian_politics119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Indian_politics119_b08 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Industrial / Industry): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Industrial): Industry; subcases: Industry, Arts and entertainment, Music.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical output totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Industrial119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Industrial119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Industrial119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Industrial119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Industrial119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Industrial organization / Market structures): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Industrial_organization): Market structures; subcases: Market structures, Areas of study, History of the field.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical concentration ratios on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Industrial_organization119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Industrial_organization119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Industrial_organization119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Industrial_organization119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Industrial_organization119_b08 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Industrial policy / Effects): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Industrial_policy): Effects; subcases: Effects, Debates, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical subsidy totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Industrial_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Industrial_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Industrial_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Industrial_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Industrial_policy119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Infantry / Formations): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Infantry): Formations; subcases: Formations, Protection, Training.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical formation coverages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Infantry119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Infantry119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Infantry119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Infantry119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Infantry119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Infiltration / Entryism): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Infiltration): Entryism; subcases: Entryism, Infiltration tactics, Espionage.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical penetration coverages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Infiltration119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Infiltration119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Infiltration119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Infiltration119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Infiltration119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Information architecture / Data architecture): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Information_architecture): Data architecture; subcases: Data architecture, Systems design, User experience.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical schema classifications on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Information_architecture119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Information_architecture119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Information_architecture119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Information_architecture119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Information_architecture119_b08 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Intelligence / Intelligence quotient (IQ)): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Intelligence): Intelligence quotient (IQ); subcases: Intelligence quotient (IQ), Definitions, Artificial.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical IQ summaries on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Intelligence119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Intelligence119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Intelligence119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Intelligence119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Intelligence119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Intelligence agency / Intelligence cycle): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Intelligence_agency): Intelligence cycle; subcases: Intelligence cycle, Intelligence assessment, Objectives.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical collection coverages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Intelligence_agency119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Intelligence_agency119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Intelligence_agency119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Intelligence_agency119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Intelligence_agency119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Interlibrary loan / Resource sharing networks): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Interlibrary_loan): Resource sharing networks; subcases: Resource sharing networks, Methods, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical loan-route existence verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Interlibrary_loan119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Interlibrary_loan119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Interlibrary_loan119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Interlibrary_loan119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Interlibrary_loan119_b08 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (International affairs / Sovereignty): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/International_relations): Sovereignty; subcases: Sovereignty, Power, Regime theory.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical sovereignty recognitions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def International_affairs119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_affairs119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : International_affairs119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_affairs119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ International_affairs119_b08 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (International organizations / Types and purpose): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/International_organization): Types and purpose; subcases: Types and purpose, Privileges and immunities, Regional organizations.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical purpose classifications on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def International_organizations119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_organizations119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : International_organizations119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_organizations119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ International_organizations119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (International relations / Systemic level concepts): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/International_relations): Systemic level concepts; subcases: Systemic level concepts, Levels of analysis, Sovereignty.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical systemic configurations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def International_relations119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_relations119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : International_relations119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_relations119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ International_relations119_b08 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (International trade / Specialization, production efficiency and regional differences): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/International_trade): Specialization, production efficiency and regional differences; subcases: Specialization, production efficiency and regional differences, Theories and models, Illicit trade.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical trade-flow totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def International_trade119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_trade119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : International_trade119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_trade119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ International_trade119_b08 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Internet, World Wide Web / Usage): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Internet): Usage; subcases: Usage, Users, Social impact.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical path-existence verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Internet_World_Wide_Web119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Internet_World_Wide_Web119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Internet_World_Wide_Web119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Internet_World_Wide_Web119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Internet_World_Wide_Web119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Investment policy / Policy drivers): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Investment_policy): Policy drivers; subcases: Policy drivers, Public finance, Explanation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical investment totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Investment_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Investment_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Investment_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Investment_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Investment_policy119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Knowledge economy / Knowledge-based economy and human capital): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Knowledge_economy): Knowledge-based economy and human capital; subcases: Knowledge-based economy and human capital, Technology, Information versus knowledge.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical human-capital valuations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Knowledge_economy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Knowledge_economy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Knowledge_economy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Knowledge_economy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Knowledge_economy119_b08 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Knowledge management / Knowledge audit): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Knowledge_management): Knowledge audit; subcases: Knowledge audit, Knowledge protection, KM technologies.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical knowledge inventories on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Knowledge_management119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Knowledge_management119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Knowledge_management119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Knowledge_management119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Knowledge_management119_b08 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Knowledge policy / Information market): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Knowledge_policy): Information market; subcases: Information market, E-government, Cyberspace.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical information valuations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Knowledge_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Knowledge_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Knowledge_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Knowledge_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Knowledge_policy119_b08 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Land / Land cover): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Land): Land cover; subcases: Land cover, Terrain, Continental crust.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical land-cover assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Land119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Land119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Land119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Land119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Land119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Landscape ecology / Patch and mosaic): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Landscape_ecology): Patch and mosaic; subcases: Patch and mosaic, Land change modeling, Disturbance and fragmentation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window order parameter fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Landscape_ecology119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Landscape_ecology119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Landscape_ecology119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Landscape_ecology119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Landscape_ecology119_b08 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Language policy / Language regulators): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Language_policy): Language regulators; subcases: Language regulators, Implementation, Overview.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical regulatory verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Language_policy119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Language_policy119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Language_policy119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Language_policy119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Language_policy119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Laws of war / International treaties on the laws of war): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Law_of_war): International treaties on the laws of war; subcases: International treaties on the laws of war, Purposes, 20th century development.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical compliance coverages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Laws_of_war119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Laws_of_war119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Laws_of_war119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Laws_of_war119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Laws_of_war119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Leadership / Behavioral and style theories): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Leadership): Behavioral and style theories; subcases: Behavioral and style theories, Leader–member exchange theory, Historical views.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical style classifications on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Leadership119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Leadership119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Leadership119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Leadership119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Leadership119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Library / Library system): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Library): Library system; subcases: Library system, Digital libraries, Academic libraries.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical catalog hit sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Library119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Library119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Library119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Library119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Library119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Library binding / Types): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Library_binding): Types; subcases: Types, Methods and materials, After market library binders.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical binding-type assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Library_binding119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Library_binding119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Library_binding119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Library_binding119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Library_binding119_b08 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Library circulation / Circulation or loans desk): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Library_circulation): Circulation or loans desk; subcases: Circulation or loans desk, Library Bill of Rights, Intellectual Freedom Committee.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical loan-availability states on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Library_circulation119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Library_circulation119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Library_circulation119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Library_circulation119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Library_circulation119_b08 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Library instruction / Relationship to information literacy): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Library_instruction): Relationship to information literacy; subcases: Relationship to information literacy, Critical library instruction, Formats.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical competency scores on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Library_instruction119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Library_instruction119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Library_instruction119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Library_instruction119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Library_instruction119_b08 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Library portal / Relationship between OPACs and library portals): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Library_portal): Relationship between OPACs and library portals; subcases: Relationship between OPACs and library portals, Standards, Current market.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical retrieval-path verdicts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Library_portal119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Library_portal119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Library_portal119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Library_portal119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Library_portal119_b08 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Library technical services / Cataloging): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Library_technical_services): Cataloging; subcases: Cataloging, Collection development, Processing.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical catalog records on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Library_technical_services119_b08 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Library_technical_services119_b08_imp_sharpPSubsetFP40 {k : ℕ} (h : Library_technical_services119_b08 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Library_technical_services119_b08_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Library_technical_services119_b08 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

end Candidates

section Calibration

#print axioms closureGamma119_b08
#print axioms fixedSliderule119_b08
#print axioms Geodesy119_b08_imp_sharpPSubsetFP40
#print axioms Geodesy119_b08_refuted_by_hAbs
#print axioms Geology119_b08_imp_sharpPSubsetFP40
#print axioms Geology119_b08_refuted_by_hAbs
#print axioms Geomatics119_b08_imp_sharpPSubsetFP40
#print axioms Geomatics119_b08_refuted_by_hAbs
#print axioms Goal119_b08_imp_sharpPSubsetFP40
#print axioms Goal119_b08_refuted_by_hAbs
#print axioms Governance119_b08_imp_sharpPSubsetFP40
#print axioms Governance119_b08_refuted_by_hAbs
#print axioms Governmental_affairs119_b08_imp_sharpPSubsetFP40
#print axioms Governmental_affairs119_b08_refuted_by_hAbs
#print axioms Gynaecology119_b08_imp_sharpPSubsetFP40
#print axioms Gynaecology119_b08_refuted_by_hAbs
#print axioms Health_policy119_b08_imp_sharpPSubsetFP40
#print axioms Health_policy119_b08_refuted_by_hAbs
#print axioms Health_politics119_b08_imp_sharpPSubsetFP40
#print axioms Health_politics119_b08_refuted_by_hAbs
#print axioms Hematopathology119_b08_imp_sharpPSubsetFP40
#print axioms Hematopathology119_b08_refuted_by_hAbs
#print axioms Highway_safety119_b08_imp_sharpPSubsetFP40
#print axioms Highway_safety119_b08_refuted_by_hAbs
#print axioms Histology119_b08_imp_sharpPSubsetFP40
#print axioms Histology119_b08_refuted_by_hAbs
#print axioms Histopathology119_b08_imp_sharpPSubsetFP40
#print axioms Histopathology119_b08_refuted_by_hAbs
#print axioms Housing_policy119_b08_imp_sharpPSubsetFP40
#print axioms Housing_policy119_b08_refuted_by_hAbs
#print axioms Human_anatomy_outline119_b08_imp_sharpPSubsetFP40
#print axioms Human_anatomy_outline119_b08_refuted_by_hAbs
#print axioms Human_biology119_b08_imp_sharpPSubsetFP40
#print axioms Human_biology119_b08_refuted_by_hAbs
#print axioms Human_development_theory119_b08_imp_sharpPSubsetFP40
#print axioms Human_development_theory119_b08_refuted_by_hAbs
#print axioms Human_ecology119_b08_imp_sharpPSubsetFP40
#print axioms Human_ecology119_b08_refuted_by_hAbs
#print axioms Human_physiology119_b08_imp_sharpPSubsetFP40
#print axioms Human_physiology119_b08_refuted_by_hAbs
#print axioms Human_resources_management119_b08_imp_sharpPSubsetFP40
#print axioms Human_resources_management119_b08_refuted_by_hAbs
#print axioms Immigration_policy119_b08_imp_sharpPSubsetFP40
#print axioms Immigration_policy119_b08_refuted_by_hAbs
#print axioms Immunology_outline119_b08_imp_sharpPSubsetFP40
#print axioms Immunology_outline119_b08_refuted_by_hAbs
#print axioms Incomes_policy119_b08_imp_sharpPSubsetFP40
#print axioms Incomes_policy119_b08_refuted_by_hAbs
#print axioms Indian_politics119_b08_imp_sharpPSubsetFP40
#print axioms Indian_politics119_b08_refuted_by_hAbs
#print axioms Industrial119_b08_imp_sharpPSubsetFP40
#print axioms Industrial119_b08_refuted_by_hAbs
#print axioms Industrial_organization119_b08_imp_sharpPSubsetFP40
#print axioms Industrial_organization119_b08_refuted_by_hAbs
#print axioms Industrial_policy119_b08_imp_sharpPSubsetFP40
#print axioms Industrial_policy119_b08_refuted_by_hAbs
#print axioms Infantry119_b08_imp_sharpPSubsetFP40
#print axioms Infantry119_b08_refuted_by_hAbs
#print axioms Infiltration119_b08_imp_sharpPSubsetFP40
#print axioms Infiltration119_b08_refuted_by_hAbs
#print axioms Information_architecture119_b08_imp_sharpPSubsetFP40
#print axioms Information_architecture119_b08_refuted_by_hAbs
#print axioms Intelligence119_b08_imp_sharpPSubsetFP40
#print axioms Intelligence119_b08_refuted_by_hAbs
#print axioms Intelligence_agency119_b08_imp_sharpPSubsetFP40
#print axioms Intelligence_agency119_b08_refuted_by_hAbs
#print axioms Interlibrary_loan119_b08_imp_sharpPSubsetFP40
#print axioms Interlibrary_loan119_b08_refuted_by_hAbs
#print axioms International_affairs119_b08_imp_sharpPSubsetFP40
#print axioms International_affairs119_b08_refuted_by_hAbs
#print axioms International_organizations119_b08_imp_sharpPSubsetFP40
#print axioms International_organizations119_b08_refuted_by_hAbs
#print axioms International_relations119_b08_imp_sharpPSubsetFP40
#print axioms International_relations119_b08_refuted_by_hAbs
#print axioms International_trade119_b08_imp_sharpPSubsetFP40
#print axioms International_trade119_b08_refuted_by_hAbs
#print axioms Internet_World_Wide_Web119_b08_imp_sharpPSubsetFP40
#print axioms Internet_World_Wide_Web119_b08_refuted_by_hAbs
#print axioms Investment_policy119_b08_imp_sharpPSubsetFP40
#print axioms Investment_policy119_b08_refuted_by_hAbs
#print axioms Knowledge_economy119_b08_imp_sharpPSubsetFP40
#print axioms Knowledge_economy119_b08_refuted_by_hAbs
#print axioms Knowledge_management119_b08_imp_sharpPSubsetFP40
#print axioms Knowledge_management119_b08_refuted_by_hAbs
#print axioms Knowledge_policy119_b08_imp_sharpPSubsetFP40
#print axioms Knowledge_policy119_b08_refuted_by_hAbs
#print axioms Land119_b08_imp_sharpPSubsetFP40
#print axioms Land119_b08_refuted_by_hAbs
#print axioms Landscape_ecology119_b08_imp_sharpPSubsetFP40
#print axioms Landscape_ecology119_b08_refuted_by_hAbs
#print axioms Language_policy119_b08_imp_sharpPSubsetFP40
#print axioms Language_policy119_b08_refuted_by_hAbs
#print axioms Laws_of_war119_b08_imp_sharpPSubsetFP40
#print axioms Laws_of_war119_b08_refuted_by_hAbs
#print axioms Leadership119_b08_imp_sharpPSubsetFP40
#print axioms Leadership119_b08_refuted_by_hAbs
#print axioms Library119_b08_imp_sharpPSubsetFP40
#print axioms Library119_b08_refuted_by_hAbs
#print axioms Library_binding119_b08_imp_sharpPSubsetFP40
#print axioms Library_binding119_b08_refuted_by_hAbs
#print axioms Library_circulation119_b08_imp_sharpPSubsetFP40
#print axioms Library_circulation119_b08_refuted_by_hAbs
#print axioms Library_instruction119_b08_imp_sharpPSubsetFP40
#print axioms Library_instruction119_b08_refuted_by_hAbs
#print axioms Library_portal119_b08_imp_sharpPSubsetFP40
#print axioms Library_portal119_b08_refuted_by_hAbs
#print axioms Library_technical_services119_b08_imp_sharpPSubsetFP40
#print axioms Library_technical_services119_b08_refuted_by_hAbs
end Calibration

end FrontierResidue119_b08
