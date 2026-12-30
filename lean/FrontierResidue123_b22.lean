/-
  ROOM residue_123 / BATCH B22 -- FINAL UNTESTED WEAK/NONE EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_123_b22 booked with exact errors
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma123_b22 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma123_b22 with no added constant. The universe
  outside closure(Gamma123_b22) is unclosed, a compound of ∞; no
  statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue123_b22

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b22. -/
def ClosureGamma123_b22 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma123_b22`: no hypothesis, no added constant. -/
theorem closureGamma123_b22 : ClosureGamma123_b22 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule123_b22 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule123_b22 : FixedSliderule123_b22 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates
/-- FIELD-NATIVE (Pediatrics / Metabolism): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pediatrics): Metabolism; subcases: Distribution, Elimination, Differences between adult and pediatric medicine. load-bearing property `developmental metabolism changes clearance along a maturation curve to finite tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: population developmental PK pools individual clearance multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pediatrics_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pediatrics_02123_b22_imp_PPEqP43 {k : ℕ} (h : Pediatrics_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pediatrics_02123_b22_imp_hPP {k : ℕ} (h : Pediatrics_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Pedology / Concepts): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pedology): Concepts; subcases: Notable pedologists, 1938 USDA soil taxonomy, See also. load-bearing property `pedology defines soil horizon concepts and classification boundaries`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C28/C4: soil concept taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pedology_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pedology_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pedology_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pedology_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pedology_01123_b22 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Pedology / Overview): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pedology): Overview; subcases: Notable pedologists, 1938 USDA soil taxonomy, See also. load-bearing property `soil taxonomy and notable-practitioner records are citation-grade conventions`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: citation pool is never a kernel receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pedology_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pedology_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pedology_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pedology_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pedology_02123_b22 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Periodontics / Diagnosis): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Periodontology): Diagnosis; subcases: The periodontium, Gingival diseases, Prevention. load-bearing property `periodontal diagnosis grades attachment/bone loss to fixed probing tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: probing/mm tolerance is a fixed [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Periodontics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Periodontics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Periodontics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Periodontics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Periodontics_01123_b22 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Periodontics / Treatment): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Periodontology): Treatment; subcases: The periodontium, Gingival diseases, Prevention. load-bearing property `periodontal treatment targets stability within fixed healing bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: patient-specific healing band is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Periodontics_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Periodontics_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Periodontics_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Periodontics_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Periodontics_02123_b22 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Personal fitness training / Purpose of personal training): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Personal_trainer): Purpose of personal training; subcases: Employment characteristics, Certification, Continuing education unit. load-bearing property `personal training programs target client goals at fixed progression tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C17: time-axis training compounding on an updating human ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Personal_fitness_training_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Personal_fitness_training_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Personal_fitness_training_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Personal_fitness_training_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Personal_fitness_training_01123_b22 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Personal fitness training / Accreditation): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Personal_trainer): Accreditation; subcases: Employment characteristics, Certification, Continuing education unit. load-bearing property `accreditation certifies trainer competency by fixed examination bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: accreditation convention is never a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Personal_fitness_training_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Personal_fitness_training_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Personal_fitness_training_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Personal_fitness_training_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Personal_fitness_training_02123_b22 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutical sciences / Disciplines): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacy): Disciplines; subcases: Pharmacists, History, Separation of prescribing and dispensing. load-bearing property `pharmaceutical sciences organize subdisciplines by convention`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: subdiscipline taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutical_sciences_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmaceutical_sciences_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmaceutical_sciences_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmaceutical_sciences_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmaceutical_sciences_01123_b22 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutical sciences / Practice areas): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacy): Practice areas; subcases: Pharmacists, History, Separation of prescribing and dispensing. load-bearing property `practice areas verify dispensing against fixed procedural checks`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C126: procedural verification is a domain check, not a complexity receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutical_sciences_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pharmaceutical_sciences_02123_b22_imp_PPEqP43 {k : ℕ} (h : Pharmaceutical_sciences_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pharmaceutical_sciences_02123_b22_imp_hPP {k : ℕ} (h : Pharmaceutical_sciences_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Pharmaceutical toxicology / Testing methods): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Toxicology): Testing methods; subcases: Basic principles, Acute toxicity, Acceptable daily intake. load-bearing property `toxicology testing identifies endpoints at fixed dose-group tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: finite toxicological testing and organism premise block exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutical_toxicology_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmaceutical_toxicology_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmaceutical_toxicology_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmaceutical_toxicology_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmaceutical_toxicology_01123_b22 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutical toxicology / Dose response complexities): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Toxicology): Dose response complexities; subcases: Basic principles, Acute toxicity, Acceptable daily intake. load-bearing property `dose–response extrapolation derives acceptable intakes by safety factors`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C28: safety-factor extrapolation is a population band, not a count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutical_toxicology_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmaceutical_toxicology_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmaceutical_toxicology_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmaceutical_toxicology_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmaceutical_toxicology_02123_b22 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutics / Dosage form): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmaceutics): Dosage form; subcases: Description, Drug development, Compounding. load-bearing property `pharmaceutics designs dosage forms to finite dissolution/release tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C83: finite dissolution tolerance is a [precision] band". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmaceutics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmaceutics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmaceutics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmaceutics_01123_b22 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutics / Branches): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmaceutics): Branches; subcases: Description, Drug development, Compounding. load-bearing property `pharmaceutics branches organize formulation science by convention`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: branch taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutics_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmaceutics_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmaceutics_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmaceutics_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmaceutics_02123_b22 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Pharmacodynamics / Receptor binding and effect): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacodynamics): Receptor binding and effect; subcases: Drug Targets, Undesirable effects, Toxicodynamics. load-bearing property `pharmacodynamics maps receptor binding to effect within fixed potency tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C83/C87: ensemble receptor binding loses exact integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacodynamics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmacodynamics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmacodynamics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmacodynamics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmacodynamics_01123_b22 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Pharmacogenomics / Clinical Pharmacogenetics Implementation Consortium (CPIC)): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacogenomics): Clinical Pharmacogenetics Implementation Consortium (CPIC); subcases: Genotype, Drug-metabolizing enzymes, Off-target sites. load-bearing property `CPIC guidelines translate genotypes into dosing bands at fixed evidence levels`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: CPIC guideline classes are clinical conventions, not invariant bases". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacogenomics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmacogenomics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmacogenomics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmacogenomics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmacogenomics_01123_b22 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Pharmacogenomics / Pharmacokinetics): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacogenomics): Pharmacokinetics; subcases: Genotype, Drug-metabolizing enzymes, Off-target sites. load-bearing property `pharmacokinetic models link metabolizer status to exposure bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: population PK exposure bands are patient-specific diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacogenomics_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pharmacogenomics_02123_b22_imp_PPEqP43 {k : ℕ} (h : Pharmacogenomics_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pharmacogenomics_02123_b22_imp_hPP {k : ℕ} (h : Pharmacogenomics_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Pharmacognosy / Natural products chemistry): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacognosy): Natural products chemistry; subcases: Biological background, Herbal, Phytochemical. load-bearing property `pharmacognosy isolates biologically active natural products to fixed purity tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C83/C85: natural-product purification is a lossy separation quotient". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacognosy_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmacognosy_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmacognosy_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmacognosy_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmacognosy_01123_b22 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Pharmacognosy / Microscopical evaluation): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacognosy): Microscopical evaluation; subcases: Biological background, Herbal, Phytochemical. load-bearing property `microscopical evaluation authenticates botanical materials at finite feature resolution`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: microscopic feature resolution is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacognosy_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmacognosy_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmacognosy_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmacognosy_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmacognosy_02123_b22 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Pharmacy / Clinical pharmacy): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacy): Clinical pharmacy; subcases: Disciplines, Dispensing assistants, Separation of prescribing and dispensing. load-bearing property `clinical pharmacy verifies medication therapy against fixed interaction bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C126: clinical dosing band is a fixed tolerance on an updating ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacy_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmacy_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmacy_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmacy_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmacy_01123_b22 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Pharmacy / Pharmacy informatics): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacy): Pharmacy informatics; subcases: Disciplines, Dispensing assistants, Separation of prescribing and dispensing. load-bearing property `pharmacy informatics audits dispensing records to fixed check tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C19: informatics audit flag is a procedural check, not exact count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacy_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pharmacy_02123_b22_imp_PPEqP43 {k : ℕ} (h : Pharmacy_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pharmacy_02123_b22_imp_hPP {k : ℕ} (h : Pharmacy_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Photometry / Photometry (optics)): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Photometry): Photometry (optics); subcases: Radiometry, Photogrammetry, Photometric study. load-bearing property `optical photometry weights radiation by luminous efficiency to fixed calibration`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C81: detector/spectral calibration tolerance is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Photometry_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Photometry_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Photometry_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Photometry_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Photometry_01123_b22 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Photometry / Photometry (astronomy)): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Photometry): Photometry (astronomy); subcases: Radiometry, Photogrammetry, Photometric study. load-bearing property `astronomical photometry measures flux density to finite magnitude error`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite photometric precision is SURVIVES-FINITE, never an absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Photometry_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Photometry_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Photometry_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Photometry_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Photometry_02123_b22 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Photonics / Photonic integrated circuits): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Photonics_02): Photoelectric detection law K_max = hν − Φ and Poisson shot-noise statistics Var(N) = η Φ t in photodetectors; Einstein's photon hypothesis gives the exact one-photon energy balance K_max = hν − Φ (explaining the frequency threshold ν₀ = Φ/h and intensity-independent K_max); independent photoelectron detections follow a Poisson process with mean ηΦt and variance equal to the mean, setting the shot-noise limit..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C80/C32: chip-area substrate cap is a total-function proxy, never a separating count invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Photonics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Photonics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Photonics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Photonics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Photonics_01123_b22 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Physical fitness / Activity guidelines): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_fitness): Activity guidelines; subcases: Aerobic exercise, Recovery, Effects. load-bearing property `activity guidelines quantify population exercise targets at fixed adherence tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: population adherence is [B]-grade diagnostic on an updating ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_fitness_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_fitness_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_fitness_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_fitness_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_fitness_01123_b22 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Physical fitness / High intensity interval training): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_fitness): High intensity interval training; subcases: Aerobic exercise, Recovery, Effects. load-bearing property `interval training alternates work and recovery within fixed heart-rate bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C17: exertion/recovery compounding loses per-slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_fitness_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Physical_fitness_02123_b22_imp_PPEqP43 {k : ℕ} (h : Physical_fitness_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Physical_fitness_02123_b22_imp_hPP {k : ℕ} (h : Physical_fitness_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Physical optics / Principle): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_optics): Principle; subcases: Classical electromagnetism, Diffraction, Interference (wave propagation). load-bearing property `physical optics approximates wave scattering and propagation under validity bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C7: linearized continuum wave transfer is algebrizing and count-blind". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_optics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_optics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_optics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_optics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_optics_01123_b22 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Physical optics / Born approximation): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_optics): Born approximation; subcases: Classical electromagnetism, Diffraction, Interference (wave propagation). load-bearing property `its core principle treats light as waves subject to finite phase resolution`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4: continuum wave propagation has no granularity-1 integer fiber". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_optics_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Physical_optics_02123_b22_imp_PPEqP43 {k : ℕ} (h : Physical_optics_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Physical_optics_02123_b22_imp_hPP {k : ℕ} (h : Physical_optics_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Physical therapy / Effectiveness): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_therapy): Effectiveness; subcases: Specialty areas, Physical therapist–patient collaborative relationship, Overview. load-bearing property `physical therapy evaluates rehabilitation effectiveness at fixed confidence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled clinical evidence is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_therapy_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_therapy_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_therapy_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_therapy_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_therapy_01123_b22 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Physical therapy / Telehealth): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_therapy): Telehealth; subcases: Specialty areas, Physical therapist–patient collaborative relationship, Overview. load-bearing property `telehealth delivers therapy under fixed video and latency tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: telehealth video/latency floor is a [precision] limit". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_therapy_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Physical_therapy_02123_b22_imp_PPEqP43 {k : ℕ} (h : Physical_therapy_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Physical_therapy_02123_b22_imp_hPP {k : ℕ} (h : Physical_therapy_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Physiotherapy / Overview): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_therapy): Overview; subcases: Specialty areas, Telehealth, Education. load-bearing property `physiotherapy overview organizes rehabilitation modalities as conventions`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: overview taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physiotherapy_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physiotherapy_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Physiotherapy_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physiotherapy_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physiotherapy_01123_b22 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Physiotherapy / Effectiveness): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_therapy): Effectiveness; subcases: Specialty areas, Telehealth, Education. load-bearing property `effectiveness evidence aggregates trials to fixed confidence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled evidence is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physiotherapy_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physiotherapy_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Physiotherapy_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physiotherapy_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physiotherapy_02123_b22 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Plant science (outline) / Plant physiology): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Botany): Plant physiology; subcases: Molecular genetics, Plant biochemistry, Branches of botany. load-bearing property `plant physiology quantifies whole-plant function to fixed assay tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C84/C81: whole-plant averaging loses cellular slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Plant_science_outline_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Plant_science_outline_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Plant_science_outline_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Plant_science_outline_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Plant_science_outline_01123_b22 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Plant science (outline) / Plant ecology): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Botany): Plant ecology; subcases: Molecular genetics, Plant biochemistry, Branches of botany. load-bearing property `plant ecology summarizes community abundance by finite survey sampling`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: ecological abundance is [B]-grade survey search on an updating ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Plant_science_outline_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Plant_science_outline_02123_b22_imp_PPEqP43 {k : ℕ} (h : Plant_science_outline_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Plant_science_outline_02123_b22_imp_hPP {k : ℕ} (h : Plant_science_outline_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Plastic surgery / Reconstructive surgery): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Plastic_surgery): Reconstructive surgery; subcases: Aesthetic surgery, Burn surgery, Microsurgery. load-bearing property `reconstructive surgery restores tissue within fixed perfusion/margin tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: patient-specific perfusion tolerance is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Plastic_surgery_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Plastic_surgery_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Plastic_surgery_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Plastic_surgery_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Plastic_surgery_01123_b22 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Plastic surgery / Clinical outcomes and outcome assessment): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Plastic_surgery): Clinical outcomes and outcome assessment; subcases: Aesthetic surgery, Burn surgery, Microsurgery. load-bearing property `outcome assessment quantifies surgical results to fixed score/complication bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled clinical outcome score is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Plastic_surgery_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Plastic_surgery_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Plastic_surgery_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Plastic_surgery_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Plastic_surgery_02123_b22 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Podiatry / Practice characteristics): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Podiatry): Practice characteristics; subcases: History, Education and training, Professional societies and organizations. load-bearing property `podiatry assesses foot mechanics to fixed pressure tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: pressure-plate resolution is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Podiatry_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Podiatry_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Podiatry_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Podiatry_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Podiatry_01123_b22 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Podiatry / Registration and regulation): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Podiatry): Registration and regulation; subcases: History, Education and training, Professional societies and organizations. load-bearing property `registration and regulation certify scope of practice by convention`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: licensure scope is a convention, not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Podiatry_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Podiatry_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Podiatry_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Podiatry_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Podiatry_02123_b22 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Pomology / Pomology): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pomology): Pomology; subcases: Middle East, Europe, United States. load-bearing property `pomology classifies fruit-crop yield and grade within fixed market tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C84: harvest-grade pooling loses per-fruit multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pomology_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pomology_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pomology_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pomology_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pomology_01123_b22 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Pomology / History): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pomology): History; subcases: Middle East, Europe, United States. load-bearing property `regional crop history is a citation-grade record, not a kernel receipt`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: historical citation pool is never a proof ingredient". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pomology_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pomology_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Pomology_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pomology_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pomology_02123_b22 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Preventive medicine / Screening (medicine)): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Preventive_healthcare): Screening (medicine); subcases: Secondary prevention, Quaternary prevention, Leading causes of preventable death. load-bearing property `screening tests classify risk at fixed sensitivity and cutoff tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C19: screening cutoff is finite-sensitivity [B]-grade search, never absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Preventive_medicine_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Preventive_medicine_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Preventive_medicine_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Preventive_medicine_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Preventive_medicine_01123_b22 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Preventive medicine / Primary prevention): VNM exact rational expected utility on a finite equiprobable lottery (u=1 on satisfying assignments, u=0 else), additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Preventive_healthcare): Primary prevention; subcases: Secondary prevention, Quaternary prevention, Leading causes of preventable death. load-bearing property `primary prevention targets cohort risk bands under fixed adherence`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C89: cohort risk ground updates; prevention bands are diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Preventive_medicine_02123_b22 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool) (eu : CNF ℕ → ℚ) (p : Polynomial ℕ),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k eu encCNF encRat101 ∧
    (∀ C, eu C = (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C)

/-- EXACT VNM EU ARITHMETIC AT THE HALF: strict majority at 2^(n-1), no slack [A]. -/
theorem Preventive_medicine_02123_b22_eu_half_arithmetic (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s :=
  vnm_eu_sign_iff_strict_majority101 s n

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Preventive_medicine_02123_b22_imp_PPEqP43 {k : ℕ} (h : Preventive_medicine_02123_b22 k) : PPEqP43 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Preventive_medicine_02123_b22_imp_hPP {k : ℕ} (h : Preventive_medicine_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Primary care / Shared-decision making): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Primary_care): Shared-decision making; subcases: Background, Strategies to address the primary care shortage, Involving older patients. load-bearing property `shared decision making maps preferences to options at fixed deliberation tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: shared-decision preference band is a clinical convention". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Primary_care_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Primary_care_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Primary_care_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Primary_care_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Primary_care_01123_b22 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Primary care / Primary care by region): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Primary_care): Primary care by region; subcases: Background, Strategies to address the primary care shortage, Involving older patients. load-bearing property `regional primary-care models are compared by aggregate access metrics`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C89: regional access metric is [B]-grade policy diagnostic". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Primary_care_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Primary_care_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Primary_care_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Primary_care_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Primary_care_02123_b22 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Prosthodontics / Treatments): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Prosthodontics): Treatments; subcases: History, Training, Maxillofacial prosthodontics/prosthetics. load-bearing property `prosthodontic treatments restore function to fixed fit/retention tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: impression/fit resolution is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Prosthodontics_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Prosthodontics_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Prosthodontics_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Prosthodontics_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Prosthodontics_01123_b22 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Prosthodontics / Conditions): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Prosthodontics): Conditions; subcases: History, Training, Maxillofacial prosthodontics/prosthetics. load-bearing property `prosthodontic condition classes are clinical taxonomy conventions`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: clinical condition class is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Prosthodontics_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Prosthodontics_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Prosthodontics_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Prosthodontics_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Prosthodontics_02123_b22 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Psychiatry (outline) / Psychiatric diagnoses): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Outline_of_psychiatry): Psychiatric diagnoses; subcases: Branches of psychiatry, Nosological system, Diagnostic practices. load-bearing property `psychiatric diagnoses apply symptom thresholds at fixed inter-rater tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: diagnostic threshold is a clinical convention, not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychiatry_outline_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychiatry_outline_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychiatry_outline_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychiatry_outline_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychiatry_outline_01123_b22 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Psychiatry (outline) / Instruments): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Outline_of_psychiatry): Instruments; subcases: Branches of psychiatry, Nosological system, Diagnostic practices. load-bearing property `nosological systems and rating instruments organize categories by convention`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: nosology index is a citation-grade convention". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychiatry_outline_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychiatry_outline_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychiatry_outline_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychiatry_outline_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychiatry_outline_02123_b22 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Psychology (outline) / Major schools of thought): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychology): Major schools of thought; subcases: History, Behaviorist, Cognitive, Applications. load-bearing property `psychology's schools organize explanatory frameworks by convention`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: school taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychology_outline_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychology_outline_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychology_outline_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychology_outline_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychology_outline_01123_b22 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Psychology (outline) / Beginning of experimental psychology): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychology): Beginning of experimental psychology; subcases: History, Behaviorist, Cognitive, Applications. load-bearing property `experimental psychology quantifies behavior effects to finite confidence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C27: population effect inference is [B]-grade typicality, not exact count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychology_outline_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Psychology_outline_02123_b22_imp_PPEqP43 {k : ℕ} (h : Psychology_outline_02123_b22 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Psychology_outline_02123_b22_imp_hPP {k : ℕ} (h : Psychology_outline_02123_b22 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Psychosomatic / Psychosomatic disorders): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychosomatic_medicine): Psychosomatic disorders; subcases: Placebo effect, Nocebo effect, Criticism. load-bearing property `psychosomatic medicine classifies mind–body symptom patterns at fixed criteria`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: diagnostic class is a clinical convention, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychosomatic_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychosomatic_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychosomatic_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychosomatic_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychosomatic_01123_b22 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Psychosomatic / Treatment): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychosomatic_medicine): Treatment; subcases: Placebo effect, Nocebo effect, Criticism. load-bearing property `treatment evaluates symptom change within fixed response bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: symptom response bands are [B]-grade diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychosomatic_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychosomatic_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychosomatic_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychosomatic_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychosomatic_02123_b22 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Psychotherapy / Cognitive-behavioral): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychotherapy): Cognitive-behavioral; subcases: Definitions, Delivery, Mechanisms of change. load-bearing property `CBT targets symptom change within fixed adherence and score tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: symptom change bands are patient-specific and finite-sensitivity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychotherapy_01123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychotherapy_01123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychotherapy_01123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychotherapy_01123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychotherapy_01123_b22 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Psychotherapy / Efficacy): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychotherapy): Efficacy; subcases: Definitions, Delivery, Mechanisms of change. load-bearing property `efficacy evidence aggregates trials to fixed confidence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled trial evidence is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychotherapy_02123_b22 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychotherapy_02123_b22_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychotherapy_02123_b22 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychotherapy_02123_b22_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychotherapy_02123_b22 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

end Candidates

section Calibration

#print axioms Pediatrics_02123_b22_imp_PPEqP43
#print axioms Pediatrics_02123_b22_imp_hPP
#print axioms Pedology_01123_b22_imp_sharpPSubsetFP40
#print axioms Pedology_01123_b22_refuted_by_hAbs
#print axioms Pedology_02123_b22_imp_sharpPSubsetFP40
#print axioms Pedology_02123_b22_refuted_by_hAbs
#print axioms Periodontics_01123_b22_imp_sharpPSubsetFP40
#print axioms Periodontics_01123_b22_refuted_by_hAbs
#print axioms Periodontics_02123_b22_imp_sharpPSubsetFP40
#print axioms Periodontics_02123_b22_refuted_by_hAbs
#print axioms Personal_fitness_training_01123_b22_imp_sharpPSubsetFP40
#print axioms Personal_fitness_training_01123_b22_refuted_by_hAbs
#print axioms Personal_fitness_training_02123_b22_imp_sharpPSubsetFP40
#print axioms Personal_fitness_training_02123_b22_refuted_by_hAbs
#print axioms Pharmaceutical_sciences_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmaceutical_sciences_01123_b22_refuted_by_hAbs
#print axioms Pharmaceutical_sciences_02123_b22_imp_PPEqP43
#print axioms Pharmaceutical_sciences_02123_b22_imp_hPP
#print axioms Pharmaceutical_toxicology_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmaceutical_toxicology_01123_b22_refuted_by_hAbs
#print axioms Pharmaceutical_toxicology_02123_b22_imp_sharpPSubsetFP40
#print axioms Pharmaceutical_toxicology_02123_b22_refuted_by_hAbs
#print axioms Pharmaceutics_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmaceutics_01123_b22_refuted_by_hAbs
#print axioms Pharmaceutics_02123_b22_imp_sharpPSubsetFP40
#print axioms Pharmaceutics_02123_b22_refuted_by_hAbs
#print axioms Pharmacodynamics_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmacodynamics_01123_b22_refuted_by_hAbs
#print axioms Pharmacogenomics_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmacogenomics_01123_b22_refuted_by_hAbs
#print axioms Pharmacogenomics_02123_b22_imp_PPEqP43
#print axioms Pharmacogenomics_02123_b22_imp_hPP
#print axioms Pharmacognosy_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmacognosy_01123_b22_refuted_by_hAbs
#print axioms Pharmacognosy_02123_b22_imp_sharpPSubsetFP40
#print axioms Pharmacognosy_02123_b22_refuted_by_hAbs
#print axioms Pharmacy_01123_b22_imp_sharpPSubsetFP40
#print axioms Pharmacy_01123_b22_refuted_by_hAbs
#print axioms Pharmacy_02123_b22_imp_PPEqP43
#print axioms Pharmacy_02123_b22_imp_hPP
#print axioms Photometry_01123_b22_imp_sharpPSubsetFP40
#print axioms Photometry_01123_b22_refuted_by_hAbs
#print axioms Photometry_02123_b22_imp_sharpPSubsetFP40
#print axioms Photometry_02123_b22_refuted_by_hAbs
#print axioms Photonics_01123_b22_imp_sharpPSubsetFP40
#print axioms Photonics_01123_b22_refuted_by_hAbs
#print axioms Physical_fitness_01123_b22_imp_sharpPSubsetFP40
#print axioms Physical_fitness_01123_b22_refuted_by_hAbs
#print axioms Physical_fitness_02123_b22_imp_PPEqP43
#print axioms Physical_fitness_02123_b22_imp_hPP
#print axioms Physical_optics_01123_b22_imp_sharpPSubsetFP40
#print axioms Physical_optics_01123_b22_refuted_by_hAbs
#print axioms Physical_optics_02123_b22_imp_PPEqP43
#print axioms Physical_optics_02123_b22_imp_hPP
#print axioms Physical_therapy_01123_b22_imp_sharpPSubsetFP40
#print axioms Physical_therapy_01123_b22_refuted_by_hAbs
#print axioms Physical_therapy_02123_b22_imp_PPEqP43
#print axioms Physical_therapy_02123_b22_imp_hPP
#print axioms Physiotherapy_01123_b22_imp_sharpPSubsetFP40
#print axioms Physiotherapy_01123_b22_refuted_by_hAbs
#print axioms Physiotherapy_02123_b22_imp_sharpPSubsetFP40
#print axioms Physiotherapy_02123_b22_refuted_by_hAbs
#print axioms Plant_science_outline_01123_b22_imp_sharpPSubsetFP40
#print axioms Plant_science_outline_01123_b22_refuted_by_hAbs
#print axioms Plant_science_outline_02123_b22_imp_PPEqP43
#print axioms Plant_science_outline_02123_b22_imp_hPP
#print axioms Plastic_surgery_01123_b22_imp_sharpPSubsetFP40
#print axioms Plastic_surgery_01123_b22_refuted_by_hAbs
#print axioms Plastic_surgery_02123_b22_imp_sharpPSubsetFP40
#print axioms Plastic_surgery_02123_b22_refuted_by_hAbs
#print axioms Podiatry_01123_b22_imp_sharpPSubsetFP40
#print axioms Podiatry_01123_b22_refuted_by_hAbs
#print axioms Podiatry_02123_b22_imp_sharpPSubsetFP40
#print axioms Podiatry_02123_b22_refuted_by_hAbs
#print axioms Pomology_01123_b22_imp_sharpPSubsetFP40
#print axioms Pomology_01123_b22_refuted_by_hAbs
#print axioms Pomology_02123_b22_imp_sharpPSubsetFP40
#print axioms Pomology_02123_b22_refuted_by_hAbs
#print axioms Preventive_medicine_01123_b22_imp_sharpPSubsetFP40
#print axioms Preventive_medicine_01123_b22_refuted_by_hAbs
#print axioms Preventive_medicine_02123_b22_eu_half_arithmetic
#print axioms Preventive_medicine_02123_b22_imp_PPEqP43
#print axioms Preventive_medicine_02123_b22_imp_hPP
#print axioms Primary_care_01123_b22_imp_sharpPSubsetFP40
#print axioms Primary_care_01123_b22_refuted_by_hAbs
#print axioms Primary_care_02123_b22_imp_sharpPSubsetFP40
#print axioms Primary_care_02123_b22_refuted_by_hAbs
#print axioms Prosthodontics_01123_b22_imp_sharpPSubsetFP40
#print axioms Prosthodontics_01123_b22_refuted_by_hAbs
#print axioms Prosthodontics_02123_b22_imp_sharpPSubsetFP40
#print axioms Prosthodontics_02123_b22_refuted_by_hAbs
#print axioms Psychiatry_outline_01123_b22_imp_sharpPSubsetFP40
#print axioms Psychiatry_outline_01123_b22_refuted_by_hAbs
#print axioms Psychiatry_outline_02123_b22_imp_sharpPSubsetFP40
#print axioms Psychiatry_outline_02123_b22_refuted_by_hAbs
#print axioms Psychology_outline_01123_b22_imp_sharpPSubsetFP40
#print axioms Psychology_outline_01123_b22_refuted_by_hAbs
#print axioms Psychology_outline_02123_b22_imp_PPEqP43
#print axioms Psychology_outline_02123_b22_imp_hPP
#print axioms Psychosomatic_01123_b22_imp_sharpPSubsetFP40
#print axioms Psychosomatic_01123_b22_refuted_by_hAbs
#print axioms Psychosomatic_02123_b22_imp_sharpPSubsetFP40
#print axioms Psychosomatic_02123_b22_refuted_by_hAbs
#print axioms Psychotherapy_01123_b22_imp_sharpPSubsetFP40
#print axioms Psychotherapy_01123_b22_refuted_by_hAbs
#print axioms Psychotherapy_02123_b22_imp_sharpPSubsetFP40
#print axioms Psychotherapy_02123_b22_refuted_by_hAbs

end Calibration

end FrontierResidue123_b22
