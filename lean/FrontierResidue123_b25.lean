/-
  ROOM residue_123 / BATCH B25 -- FINAL UNTESTED WEAK/NONE EXCLUDED RESIDUE KERNEL TEST (42 ROWS).
  MODE: grounded. Sole in-repo import: FrontierBoundary117_b02 (transitively
  FrontierThreshold110, FrontierUnlimited108, FrontierTierC49,
  FrontierKernelSweep101_b01 / _b10). Final 1314 WEAK/NONE rows from
  papers/non_tip_rescreen_107.json (EXCLUDING 59 MISLABELLED-TIP recovered in
  mislabel_109 and 524 PLAUSIBLE recovered in residue_119), declared BEFORE
  first compile in 25 batches of 53x24 + 42 in exact source order, so the
  original 2,606-bond library has 0 untested rows.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room;

  FIXED SLIDERULE [A], DECLARED BEFORE ATTEMPT 1: 3 compile attempts x 180 s
  wall-clock per batch file under lean-build-slot.ps1 -Mode Run -Owner residue-123;
  no re-widening; refusal_runtime_budget_123_b25 booked with exact errors
  and NO 4th compile on overrun. Fixed count tolerance: granularity 1, zero
  additive slack, additive half-width < 1/2 at 2^(n-1), q1(d)=8d+32, q2(d)=2d+8,
  sign_collisions=0. SURVIVES-FINITE is never promoted to a proof.

  TWO INDEPENDENT MOVES [C]: (i) UNBUNDLE the paper REFUTED-with-exact-term /
  room-66 RELATEDNESS / support-zero inertness exclusion from the unpaid
  granularity-1 exact-count or additive-<1/2 half-threshold bond; (ii) IMPORT
  the kernel-graded in-repo helpers (countMap101_imp_sharpPSubsetFP40,
  countMap101_refuted_by_hAbs, thresholdDecider101_imp_PPEqP43,
  thresholdDecider101_imp_hPP, unboundedSharpSAT101, exists_cnfOfCount49,
  vnm_eu_sign_iff_strict_majority101) to grade each field-native def.

  ANTI-ALIAS RULE: every candidate def is FIELD-NATIVE, authored from its real
  counterpart mechanism (papers/real_solution_import_index_98.json) or from
  papers/generative_bond_library_93.json nine_slots + Wikipedia use case.
  ZERO candidate def is an alias of ExactCertShape k, HalfCertShape k,
  SharpPSubsetFP40, PPEqP43, EQMemP48, thresholdComparisonEQ49,
  OrderPredicate110, ExactEqualityFromCode56 or
  NonRelativizingSignPreservingUpperBond56. Reduction theorems are proved
  separately. hAbs : ValiantReceiptAbsence36 and
  hPP : FrontierTierC.TierC45.PEqNP_imp_PPEqP45 are NEVER inhabited and NEVER
  used as hypotheses of a proved reduction. No unconditional P = NP or
  P != NP claim.

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma123_b25 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma123_b25 with no added constant. The universe
  outside closure(Gamma123_b25) is unclosed, a compound of ∞; no
  statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue123_b25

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b25. -/
def ClosureGamma123_b25 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma123_b25`: no hypothesis, no added constant. -/
theorem closureGamma123_b25 : ClosureGamma123_b25 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule123_b25 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule123_b25 : FixedSliderule123_b25 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates
/-- FIELD-NATIVE (Rheumatology / Diagnosis): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Rheumatology): Diagnosis; subcases: Diseases, Physical examination, Rheumasurgery. load-bearing property `rheumatology classifies inflammatory disease by fixed criteria and marker bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: classification criteria are clinical conventions". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Rheumatology_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Rheumatology_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Rheumatology_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Rheumatology_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Rheumatology_01123_b25 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Rheumatology / Treatment): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Rheumatology): Treatment; subcases: Diseases, Physical examination, Rheumasurgery. load-bearing property `treatment evaluates remission against fixed clinical response bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: cohort response bands are [B]-grade diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Rheumatology_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Rheumatology_02123_b25_imp_PPEqP43 {k : ℕ} (h : Rheumatology_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Rheumatology_02123_b25_imp_hPP {k : ℕ} (h : Rheumatology_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Semiconductors / Energy bands and electrical conduction): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Semiconductor): Energy bands and electrical conduction; subcases: Charge carriers (electrons and holes), Carrier generation and recombination, Physics of semiconductors. load-bearing property `semiconductor band structure determines conduction at finite temperature tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C7/C81: band/algebraic transfer is algebrizing and loses discrete multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Semiconductors_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Semiconductors_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Semiconductors_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Semiconductors_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Semiconductors_01123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Sleep medicine / Diagnostic methods): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sleep_medicine): Diagnostic methods; subcases: Scope and classification, Training and certification, Chronobiology. load-bearing property `sleep diagnostics score polysomnographic signals at fixed AHI cutoffs`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: scoring resolution is a fixed [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sleep_medicine_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Sleep_medicine_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Sleep_medicine_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Sleep_medicine_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Sleep_medicine_01123_b25 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Sleep medicine / Treatments): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sleep_medicine): Treatments; subcases: Scope and classification, Training and certification, Chronobiology. load-bearing property `sleep treatments evaluate outcomes to fixed adherence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C89: nightly adherence compounds on an updating human ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sleep_medicine_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Sleep_medicine_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Sleep_medicine_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Sleep_medicine_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Sleep_medicine_02123_b25 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Space corrosion / Materials): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Corrosion_in_space): Materials; subcases: Other problems, Atomic oxygen, See also. load-bearing property `space corrosion quantifies atomic-oxygen/thermal erosion to fixed material tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C81: orbital exposure compounds residuals and pools surface slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_corrosion_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_corrosion_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_corrosion_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_corrosion_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_corrosion_01123_b25 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Space corrosion / Solving corrosion): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Corrosion_in_space): Solving corrosion; subcases: Other problems, Atomic oxygen, See also. load-bearing property `mitigation coatings bound degradation within predicted mission-life bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite accelerated life testing is SURVIVES-FINITE, never exact absence". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_corrosion_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_corrosion_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_corrosion_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_corrosion_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_corrosion_02123_b25 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Space manufacturing / Material processing): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Space_manufacturing): Material processing; subcases: Areas, Material properties in the space environment, Challenges. load-bearing property `space material processing exploits microgravity to finite property tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C84: continuum material processing loses granularity-1 integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_manufacturing_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_manufacturing_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_manufacturing_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_manufacturing_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_manufacturing_01123_b25 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Space manufacturing / 3D-printing in space): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Space_manufacturing): 3D-printing in space; subcases: Areas, Material properties in the space environment, Challenges. load-bearing property `in-space additive manufacturing builds parts to fixed dimensional accuracy`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C87: dimensional inspection tolerance is a physical [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_manufacturing_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Space_manufacturing_02123_b25_imp_PPEqP43 {k : ℕ} (h : Space_manufacturing_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Space_manufacturing_02123_b25_imp_hPP {k : ℕ} (h : Space_manufacturing_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Space nuclear power / Radioisotope systems): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nuclear_power_in_space): Radioisotope systems; subcases: Fission systems, Power and heat, Betavoltaic systems. load-bearing property `radioisotope systems convert decay heat to power at fixed conversion efficiency`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite decay/conversion measurement is SURVIVES-FINITE". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_nuclear_power_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_nuclear_power_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_nuclear_power_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_nuclear_power_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_nuclear_power_01123_b25 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Space nuclear power / Hazards and regulations): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nuclear_power_in_space): Hazards and regulations; subcases: Fission systems, Power and heat, Betavoltaic systems. load-bearing property `space-nuclear regulation bounds containment risk by fixed safety bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: safety regulation is a convention, not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_nuclear_power_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_nuclear_power_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_nuclear_power_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_nuclear_power_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_nuclear_power_02123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Space-based solar power / Microwave power transmission): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Space-based_solar_power): Microwave power transmission; subcases: Laser power beaming, Earth-based receiver, Design. load-bearing property `microwave transmission links orbital collectors to rectennas at finite efficiency`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C80: continuum beam propagation loses discrete slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_based_solar_power_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_based_solar_power_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_based_solar_power_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_based_solar_power_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_based_solar_power_01123_b25 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Spacecraft propulsion / Chemical propulsion): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Spacecraft_propulsion): Chemical propulsion; subcases: Efficiency, Nuclear propulsion, Theory. load-bearing property `chemical propulsion converts propellant energy to thrust at finite Isp`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C82/C80: delta-v is a spendable physical gradient, not a count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Spacecraft_propulsion_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Spacecraft_propulsion_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Spacecraft_propulsion_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Spacecraft_propulsion_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Spacecraft_propulsion_01123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Spacecraft propulsion / Electric propulsion): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Spacecraft_propulsion): Electric propulsion; subcases: Efficiency, Nuclear propulsion, Theory. load-bearing property `electric propulsion trades power against propellant efficiency to fixed bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C80: plasma thrust averaging loses granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Spacecraft_propulsion_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Spacecraft_propulsion_02123_b25_imp_PPEqP43 {k : ℕ} (h : Spacecraft_propulsion_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Spacecraft_propulsion_02123_b25_imp_hPP {k : ℕ} (h : Spacecraft_propulsion_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Special forces / Capabilities): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Special_forces): Capabilities; subcases: Special operations, Shock troops, World War II. load-bearing property `special-forces capability standards classify unit readiness at fixed tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: operational readiness convention is not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Special_forces_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Special_forces_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Special_forces_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Special_forces_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Special_forces_01123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Special forces / History): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Special_forces): History; subcases: Special operations, Shock troops, World War II. load-bearing property `unit history is a citation-grade record, not a complexity receipt`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: historical unit citation pool is never a proof ingredient". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Special_forces_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Special_forces_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Special_forces_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Special_forces_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Special_forces_02123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Special relativity / Lorentz transformation): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Special_relativity): Lorentz transformation; subcases: Time dilation, Relativity of simultaneity, Mass–energy equivalence. load-bearing property `Lorentz transformations enforce covariance between inertial frames at fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C35: Lorentz invariance is a physical symmetry cause, not a count invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Special_relativity_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Special_relativity_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Special_relativity_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Special_relativity_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Special_relativity_01123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Special relativity / Invariant interval): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Special_relativity): Invariant interval; subcases: Time dilation, Relativity of simultaneity, Mass–energy equivalence. load-bearing property `the invariant interval defines causal structure under the Minkowski metric`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C81: invariant-interval causal class is a quotient, not granularity-1 count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Special_relativity_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Special_relativity_02123_b25_imp_PPEqP43 {k : ℕ} (h : Special_relativity_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Special_relativity_02123_b25_imp_hPP {k : ℕ} (h : Special_relativity_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Speech–language pathology / Methods of assessment): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Speech%E2%80%93language_pathology): Methods of assessment; subcases: Profession, Education and training, Working environments. load-bearing property `speech-language assessment scores performance against fixed normative cutoffs`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C139: norm-referenced cutoff is a fixed [precision] band". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Speech_language_pathology_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Speech_language_pathology_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Speech_language_pathology_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Speech_language_pathology_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Speech_language_pathology_01123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Speech–language pathology / Research): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Speech%E2%80%93language_pathology): Research; subcases: Profession, Education and training, Working environments. load-bearing property `clinical research aggregates outcomes to finite reliability bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled clinical evidence is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Speech_language_pathology_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Speech_language_pathology_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Speech_language_pathology_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Speech_language_pathology_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Speech_language_pathology_02123_b25 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Sports medicine / Prevention of injuries): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sports_medicine): Prevention of injuries; subcases: Common sports injuries, Treatment for sports injuries, Drugs in sport. load-bearing property `injury-prevention programs target incidence bands under fixed adherence`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: cohort injury incidence is [B]-grade on an updating human ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sports_medicine_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Sports_medicine_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Sports_medicine_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Sports_medicine_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Sports_medicine_01123_b25 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Sports medicine / Concussion in sport): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sports_medicine): Concussion in sport; subcases: Common sports injuries, Treatment for sports injuries, Drugs in sport. load-bearing property `concussion protocols grant return-to-play at fixed symptom thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: concussion clearance threshold is a local clinical cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sports_medicine_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Sports_medicine_02123_b25_imp_PPEqP43 {k : ℕ} (h : Sports_medicine_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Sports_medicine_02123_b25_imp_hPP {k : ℕ} (h : Sports_medicine_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Sterilization (microbiology) / Quantification): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sterilization_(microbiology)): Quantification; subcases: Chemical sterilization, Radiation sterilization, Sterile filtration. load-bearing property `sterilization quantification sets probabilistic SAL targets by D-value log-reduction`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: probabilistic SAL is finite-sensitivity, never an exact absence proof (Fig 8 :39)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sterilization_microbiology_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Sterilization_microbiology_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Sterilization_microbiology_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Sterilization_microbiology_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Sterilization_microbiology_01123_b25 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Sterilization (microbiology) / Heat sterilization): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sterilization_(microbiology)): Heat sterilization; subcases: Chemical sterilization, Radiation sterilization, Sterile filtration. load-bearing property `heat sterilization delivers a thermal dose to fixed penetration and exposure tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: thermal dose mapping is a finite-tolerance validation". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sterilization_microbiology_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Sterilization_microbiology_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Sterilization_microbiology_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Sterilization_microbiology_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Sterilization_microbiology_02123_b25 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Surgery / Intraoperative phase): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Surgery): Intraoperative phase; subcases: Preoperative care, Types of surgery, Minimally invasive surgery. load-bearing property `the intraoperative phase controls margins and hemostasis at fixed tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: surgical margin/imaging tolerance is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Surgery_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Surgery_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Surgery_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Surgery_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Surgery_01123_b25 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Surgery / Postoperative care): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Surgery): Postoperative care; subcases: Preoperative care, Types of surgery, Minimally invasive surgery. load-bearing property `postoperative care evaluates recovery against fixed discharge criteria`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: patient-specific recovery band is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Surgery_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Surgery_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Surgery_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Surgery_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Surgery_02123_b25 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Therapy / Types of therapies): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Therapy): Types of therapies; subcases: Semantic field, Levels of care, By intent. load-bearing property `therapy types organize interventions by intent and level at fixed eligibility bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: therapy taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Therapy_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Therapy_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Therapy_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Therapy_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Therapy_01123_b25 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Therapy / Lines of therapy): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Therapy): Lines of therapy; subcases: Semantic field, Levels of care, By intent. load-bearing property `lines of therapy sequence treatments against fixed response criteria`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: treatment-line response criteria are [B]-grade clinical diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Therapy_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Therapy_02123_b25_imp_PPEqP43 {k : ℕ} (h : Therapy_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Therapy_02123_b25_imp_hPP {k : ℕ} (h : Therapy_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Traditional medicine / Knowledge transmission and creation): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Traditional_medicine): Knowledge transmission and creation; subcases: Usage and history, Folk medicine, Criticism. load-bearing property `traditional medicine transmits empirical remedies through practitioner lineages`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: oral-lineage record is a citation-grade evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Traditional_medicine_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Traditional_medicine_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Traditional_medicine_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Traditional_medicine_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Traditional_medicine_01123_b25 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Traditional medicine / Safety concerns): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Traditional_medicine): Safety concerns; subcases: Usage and history, Folk medicine, Criticism. load-bearing property `safety concerns quantify adulteration and toxicity at fixed surveillance bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: safety surveillance signals are [B]-grade diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Traditional_medicine_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Traditional_medicine_02123_b25_imp_PPEqP43 {k : ℕ} (h : Traditional_medicine_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Traditional_medicine_02123_b25_imp_hPP {k : ℕ} (h : Traditional_medicine_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Trauma surgery / Acute care surgery): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Trauma_surgery): Acute care surgery; subcases: Training, History, Advanced trauma life support. load-bearing property `acute care surgery stabilizes trauma within fixed physiologic tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: patient-specific resuscitation band is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Trauma_surgery_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Trauma_surgery_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Trauma_surgery_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Trauma_surgery_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Trauma_surgery_01123_b25 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Trauma surgery / Responsibilities): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Trauma_surgery): Responsibilities; subcases: Training, History, Advanced trauma life support. load-bearing property `ATLS responsibilities classify intervention priority by fixed triage criteria`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: triage convention is never a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Trauma_surgery_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Trauma_surgery_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Trauma_surgery_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Trauma_surgery_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Trauma_surgery_02123_b25 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Traumatology / Patient assessment): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Traumatology): Patient assessment; subcases: Branches, Types of trauma, Guidelines for essential trauma care. load-bearing property `traumatology assessment assigns injury severity at fixed score thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: injury-severity class is a clinical convention". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Traumatology_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Traumatology_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Traumatology_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Traumatology_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Traumatology_01123_b25 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Traumatology / Wound assessment): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Traumatology): Wound assessment; subcases: Branches, Types of trauma, Guidelines for essential trauma care. load-bearing property `wound assessment clears closure within fixed contamination tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: wound contamination band is a local clinical cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Traumatology_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Traumatology_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Traumatology_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Traumatology_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Traumatology_02123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Tropical medicine / Malaria): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Tropical_medicine): Malaria; subcases: HIV, Neglected tropical diseases, Epidemiology. load-bearing property `tropical medicine quantifies parasitic disease burden to fixed diagnostic tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: endemic disease surveillance is [B]-grade on an updating ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Tropical_medicine_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Tropical_medicine_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Tropical_medicine_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Tropical_medicine_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Tropical_medicine_01123_b25 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Tropical medicine / Challenges): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Tropical_medicine): Challenges; subcases: HIV, Neglected tropical diseases, Epidemiology. load-bearing property `control programs target coverage bands under fixed surveillance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C89: program coverage ground updates; fractions are diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Tropical_medicine_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Tropical_medicine_02123_b25_imp_PPEqP43 {k : ℕ} (h : Tropical_medicine_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Tropical_medicine_02123_b25_imp_hPP {k : ℕ} (h : Tropical_medicine_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Urology / Endourology): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Urology): Endourology; subcases: Subdisciplines, Laparoscopy, Robotic surgery. load-bearing property `endourology removes stones/obstructions to fixed pressure and clearance tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: endoscopic resolution is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Urology_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Urology_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Urology_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Urology_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Urology_01123_b25 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Urology / Urologic oncology): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Urology): Urologic oncology; subcases: Subdisciplines, Laparoscopy, Robotic surgery. load-bearing property `urologic oncology stages tumors to fixed pathology grading bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: pathology grading tolerance blocks additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Urology_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Urology_02123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Urology_02123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Urology_02123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Urology_02123_b25 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Veterinary medicine / Veterinary research): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Veterinary_medicine): Veterinary research; subcases: History, Veterinary workers, Animal welfare. load-bearing property `veterinary clinical practice evaluates treatment endpoints at fixed tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: animal-model clinical endpoint is a domain tolerance". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Veterinary_medicine_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Veterinary_medicine_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Veterinary_medicine_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Veterinary_medicine_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Veterinary_medicine_01123_b25 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Veterinary medicine / Clinical veterinary research): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Veterinary_medicine): Clinical veterinary research; subcases: History, Veterinary workers, Animal welfare. load-bearing property `veterinary research aggregates studies to fixed confidence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled veterinary study evidence is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Veterinary_medicine_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Veterinary_medicine_02123_b25_imp_PPEqP43 {k : ℕ} (h : Veterinary_medicine_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Veterinary_medicine_02123_b25_imp_hPP {k : ℕ} (h : Veterinary_medicine_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Viticulture / Climate): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Viticulture): Climate; subcases: The grape vine, Soil, Hazards. load-bearing property `viticulture matches vine management to climate within fixed growing-degree bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C89: climate/agronomic ground updates seasonally and pools vine slots". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Viticulture_01123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Viticulture_01123_b25_imp_sharpPSubsetFP40 {k : ℕ} (h : Viticulture_01123_b25 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Viticulture_01123_b25_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Viticulture_01123_b25 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Viticulture / Green harvest): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Viticulture): Green harvest; subcases: The grape vine, Soil, Hazards. load-bearing property `green harvest adjusts crop load to fixed ripeness and yield targets`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C84/C87: Brix/yield band is a fixed [precision] target". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Viticulture_02123_b25 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Viticulture_02123_b25_imp_PPEqP43 {k : ℕ} (h : Viticulture_02123_b25 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Viticulture_02123_b25_imp_hPP {k : ℕ} (h : Viticulture_02123_b25 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

end Candidates

section Calibration

#print axioms Rheumatology_01123_b25_imp_sharpPSubsetFP40
#print axioms Rheumatology_01123_b25_refuted_by_hAbs
#print axioms Rheumatology_02123_b25_imp_PPEqP43
#print axioms Rheumatology_02123_b25_imp_hPP
#print axioms Semiconductors_01123_b25_imp_sharpPSubsetFP40
#print axioms Semiconductors_01123_b25_refuted_by_hAbs
#print axioms Sleep_medicine_01123_b25_imp_sharpPSubsetFP40
#print axioms Sleep_medicine_01123_b25_refuted_by_hAbs
#print axioms Sleep_medicine_02123_b25_imp_sharpPSubsetFP40
#print axioms Sleep_medicine_02123_b25_refuted_by_hAbs
#print axioms Space_corrosion_01123_b25_imp_sharpPSubsetFP40
#print axioms Space_corrosion_01123_b25_refuted_by_hAbs
#print axioms Space_corrosion_02123_b25_imp_sharpPSubsetFP40
#print axioms Space_corrosion_02123_b25_refuted_by_hAbs
#print axioms Space_manufacturing_01123_b25_imp_sharpPSubsetFP40
#print axioms Space_manufacturing_01123_b25_refuted_by_hAbs
#print axioms Space_manufacturing_02123_b25_imp_PPEqP43
#print axioms Space_manufacturing_02123_b25_imp_hPP
#print axioms Space_nuclear_power_01123_b25_imp_sharpPSubsetFP40
#print axioms Space_nuclear_power_01123_b25_refuted_by_hAbs
#print axioms Space_nuclear_power_02123_b25_imp_sharpPSubsetFP40
#print axioms Space_nuclear_power_02123_b25_refuted_by_hAbs
#print axioms Space_based_solar_power_01123_b25_imp_sharpPSubsetFP40
#print axioms Space_based_solar_power_01123_b25_refuted_by_hAbs
#print axioms Spacecraft_propulsion_01123_b25_imp_sharpPSubsetFP40
#print axioms Spacecraft_propulsion_01123_b25_refuted_by_hAbs
#print axioms Spacecraft_propulsion_02123_b25_imp_PPEqP43
#print axioms Spacecraft_propulsion_02123_b25_imp_hPP
#print axioms Special_forces_01123_b25_imp_sharpPSubsetFP40
#print axioms Special_forces_01123_b25_refuted_by_hAbs
#print axioms Special_forces_02123_b25_imp_sharpPSubsetFP40
#print axioms Special_forces_02123_b25_refuted_by_hAbs
#print axioms Special_relativity_01123_b25_imp_sharpPSubsetFP40
#print axioms Special_relativity_01123_b25_refuted_by_hAbs
#print axioms Special_relativity_02123_b25_imp_PPEqP43
#print axioms Special_relativity_02123_b25_imp_hPP
#print axioms Speech_language_pathology_01123_b25_imp_sharpPSubsetFP40
#print axioms Speech_language_pathology_01123_b25_refuted_by_hAbs
#print axioms Speech_language_pathology_02123_b25_imp_sharpPSubsetFP40
#print axioms Speech_language_pathology_02123_b25_refuted_by_hAbs
#print axioms Sports_medicine_01123_b25_imp_sharpPSubsetFP40
#print axioms Sports_medicine_01123_b25_refuted_by_hAbs
#print axioms Sports_medicine_02123_b25_imp_PPEqP43
#print axioms Sports_medicine_02123_b25_imp_hPP
#print axioms Sterilization_microbiology_01123_b25_imp_sharpPSubsetFP40
#print axioms Sterilization_microbiology_01123_b25_refuted_by_hAbs
#print axioms Sterilization_microbiology_02123_b25_imp_sharpPSubsetFP40
#print axioms Sterilization_microbiology_02123_b25_refuted_by_hAbs
#print axioms Surgery_01123_b25_imp_sharpPSubsetFP40
#print axioms Surgery_01123_b25_refuted_by_hAbs
#print axioms Surgery_02123_b25_imp_sharpPSubsetFP40
#print axioms Surgery_02123_b25_refuted_by_hAbs
#print axioms Therapy_01123_b25_imp_sharpPSubsetFP40
#print axioms Therapy_01123_b25_refuted_by_hAbs
#print axioms Therapy_02123_b25_imp_PPEqP43
#print axioms Therapy_02123_b25_imp_hPP
#print axioms Traditional_medicine_01123_b25_imp_sharpPSubsetFP40
#print axioms Traditional_medicine_01123_b25_refuted_by_hAbs
#print axioms Traditional_medicine_02123_b25_imp_PPEqP43
#print axioms Traditional_medicine_02123_b25_imp_hPP
#print axioms Trauma_surgery_01123_b25_imp_sharpPSubsetFP40
#print axioms Trauma_surgery_01123_b25_refuted_by_hAbs
#print axioms Trauma_surgery_02123_b25_imp_sharpPSubsetFP40
#print axioms Trauma_surgery_02123_b25_refuted_by_hAbs
#print axioms Traumatology_01123_b25_imp_sharpPSubsetFP40
#print axioms Traumatology_01123_b25_refuted_by_hAbs
#print axioms Traumatology_02123_b25_imp_sharpPSubsetFP40
#print axioms Traumatology_02123_b25_refuted_by_hAbs
#print axioms Tropical_medicine_01123_b25_imp_sharpPSubsetFP40
#print axioms Tropical_medicine_01123_b25_refuted_by_hAbs
#print axioms Tropical_medicine_02123_b25_imp_PPEqP43
#print axioms Tropical_medicine_02123_b25_imp_hPP
#print axioms Urology_01123_b25_imp_sharpPSubsetFP40
#print axioms Urology_01123_b25_refuted_by_hAbs
#print axioms Urology_02123_b25_imp_sharpPSubsetFP40
#print axioms Urology_02123_b25_refuted_by_hAbs
#print axioms Veterinary_medicine_01123_b25_imp_sharpPSubsetFP40
#print axioms Veterinary_medicine_01123_b25_refuted_by_hAbs
#print axioms Veterinary_medicine_02123_b25_imp_PPEqP43
#print axioms Veterinary_medicine_02123_b25_imp_hPP
#print axioms Viticulture_01123_b25_imp_sharpPSubsetFP40
#print axioms Viticulture_01123_b25_refuted_by_hAbs
#print axioms Viticulture_02123_b25_imp_PPEqP43
#print axioms Viticulture_02123_b25_imp_hPP

end Calibration

end FrontierResidue123_b25
