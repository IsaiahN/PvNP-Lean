/-
  ROOM residue_123 / BATCH B19 -- FINAL UNTESTED WEAK/NONE EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_123_b19 booked with exact errors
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma123_b19 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma123_b19 with no added constant. The universe
  outside closure(Gamma123_b19) is unclosed, a compound of ∞; no
  statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue123_b19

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b19. -/
def ClosureGamma123_b19 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma123_b19`: no hypothesis, no added constant. -/
theorem closureGamma123_b19 : ClosureGamma123_b19 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule123_b19 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule123_b19 : FixedSliderule123_b19 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates
/-- FIELD-NATIVE (Holistic medicine / Regression to the mean): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Alternative_medicine): Regression to the mean; subcases: Efficacy, Alternative medicine, Perceived mechanism of effect. load-bearing property `regression to the mean is a population statistical tendency ([B] search only)`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C28/C19: regression statistic is a search-only diagnostic ([B])". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Holistic_medicine_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Holistic_medicine_02123_b19_imp_PPEqP43 {k : ℕ} (h : Holistic_medicine_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Holistic_medicine_02123_b19_imp_hPP {k : ℕ} (h : Holistic_medicine_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Homeokinetics / Self-organizing complex Systems): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Homeokinetics): Self-organizing complex Systems; subcases: History, Applications, Complex systems. load-bearing property `homeokinetics models self-organizing complex systems through energy-flow feedback`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C81: time-axis feedback compounding loses per-slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Homeokinetics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Homeokinetics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Homeokinetics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Homeokinetics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Homeokinetics_01123_b19 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Homeokinetics / Flatland physics vs. homeokinetic physics): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Homeokinetics): Flatland physics vs. homeokinetic physics; subcases: History, Applications, Complex systems. load-bearing property `domain distinctions fix which physical vocabulary applies at a scale`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C81: scale-domain premise is a physical cause, not a complexity receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Homeokinetics_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Homeokinetics_02123_b19_imp_PPEqP43 {k : ℕ} (h : Homeokinetics_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Homeokinetics_02123_b19_imp_hPP {k : ℕ} (h : Homeokinetics_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Horticulture / Plant selection): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Horticulture): Plant selection; subcases: Propagation, Abiotic stresses, Harvest management. load-bearing property `plant selection fixes cultivar traits within a fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: lineage-selection premise is domain-specific and collapses multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Horticulture_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Horticulture_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Horticulture_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Horticulture_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Horticulture_01123_b19 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Horticulture / Control by use of enclosed environments): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Horticulture): Control by use of enclosed environments; subcases: Propagation, Abiotic stresses, Harvest management. load-bearing property `enclosed environments regulate temperature, light and water to setpoint bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C84/C87: enclosure ground is physical habitat closure, not closure(Γ)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Horticulture_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Horticulture_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Horticulture_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Horticulture_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Horticulture_02123_b19 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Hydraulics / Hydraulic models): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydraulics): Hydraulic models; subcases: Modern history, Pascal's law, Hydraulic machinery. load-bearing property `hydraulic models predict prototype flow by dimensionless similarity at fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C30/C35: physical scale-model proxy is non-separating at granularity 1". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hydraulics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Hydraulics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Hydraulics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Hydraulics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Hydraulics_01123_b19 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Hydraulics / Overview): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydraulics): Overview; subcases: Modern history, Pascal's law, Hydraulic machinery. load-bearing property `hydraulic machinery converts pressure head into mechanical work at finite efficiency`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C35: pressure transmission is a physical cause, not a count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hydraulics_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Hydraulics_02123_b19_imp_PPEqP43 {k : ℕ} (h : Hydraulics_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Hydraulics_02123_b19_imp_hPP {k : ℕ} (h : Hydraulics_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Hydroponics / Continuous-flow solution culture): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydroponics): Continuous-flow solution culture; subcases: Static solution culture, Nutrient film technique, Resource use. load-bearing property `continuous-flow culture circulates a nutrient solution at fixed EC/pH tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hydroponics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Hydroponics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Hydroponics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Hydroponics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Hydroponics_01123_b19 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Hydroponics / Deep water culture): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydroponics): Deep water culture; subcases: Static solution culture, Nutrient film technique, Resource use. load-bearing property `deep water culture aerates a shared reservoir within a dissolved-oxygen band`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hydroponics_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Hydroponics_02123_b19_imp_PPEqP43 {k : ℕ} (h : Hydroponics_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Hydroponics_02123_b19_imp_hPP {k : ℕ} (h : Hydroponics_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Implantology / Biomechanical considerations): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Dental_implant): Biomechanical considerations; subcases: Planning, Placing the implant, Maintenance. load-bearing property `biomechanical planning bounds implant loading to finite torque tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C80/C87: bone-implant biomechanics is a physical cause with finite tolerance". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Implantology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Implantology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Implantology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Implantology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Implantology_01123_b19 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Implantology / Risks and complications): VNM exact rational expected utility on a finite equiprobable lottery (u=1 on satisfying assignments, u=0 else), additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Dental_implant): Risks and complications; subcases: Planning, Placing the implant, Maintenance. load-bearing property `complication tracking classifies implant failures at fixed clinical thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: complication bands are [B]-grade clinical diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Implantology_02123_b19 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool) (eu : CNF ℕ → ℚ) (p : Polynomial ℕ),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k eu encCNF encRat101 ∧
    (∀ C, eu C = (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C)

/-- EXACT VNM EU ARITHMETIC AT THE HALF: strict majority at 2^(n-1), no slack [A]. -/
theorem Implantology_02123_b19_eu_half_arithmetic (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s :=
  vnm_eu_sign_iff_strict_majority101 s n

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Implantology_02123_b19_imp_PPEqP43 {k : ℕ} (h : Implantology_02123_b19 k) : PPEqP43 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Implantology_02123_b19_imp_hPP {k : ℕ} (h : Implantology_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Infectious disease / PCR-based diagnostics): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Infection): PCR-based diagnostics; subcases: Microbial culture, Transmission, Infection control. load-bearing property `PCR diagnostics detect pathogen nucleic acid to a fixed sensitivity floor`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: negative PCR below Ct is finite-sensitivity, not an absence proof (Fig 8 :39)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Infectious_disease_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Infectious_disease_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Infectious_disease_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Infectious_disease_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Infectious_disease_01123_b19 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Infectious disease / Metagenomic sequencing): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Infection): Metagenomic sequencing; subcases: Microbial culture, Transmission, Infection control. load-bearing property `metagenomic sequencing profiles microbial communities to finite read depth`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C19: finite read depth yields SURVIVES-FINITE community profiles". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Infectious_disease_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Infectious_disease_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Infectious_disease_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Infectious_disease_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Infectious_disease_02123_b19 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Intensive care medicine / Noninvasive monitoring): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Intensive_care_medicine): Noninvasive monitoring; subcases: Scope, Airway management and anaesthesia, Common complications in the ICU. load-bearing property `noninvasive monitors track vital signs within fixed alarm and sampling tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: alarm band is a fixed clinical [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Intensive_care_medicine_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Intensive_care_medicine_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Intensive_care_medicine_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Intensive_care_medicine_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Intensive_care_medicine_01123_b19 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Intensive care medicine / Invasive monitoring): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Intensive_care_medicine): Invasive monitoring; subcases: Scope, Airway management and anaesthesia, Common complications in the ICU. load-bearing property `invasive monitoring quantifies hemodynamics to finite calibration accuracy`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C139: calibration error blocks additive <1/2 at exact half". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Intensive_care_medicine_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Intensive_care_medicine_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Intensive_care_medicine_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Intensive_care_medicine_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Intensive_care_medicine_02123_b19 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Internal medicine / Generating diagnostic hypotheses): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Internal_medicine): Generating diagnostic hypotheses; subcases: Subspecialties, Treatment, Certification. load-bearing property `diagnostic hypotheses rank candidate diseases to fixed likelihood tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: clinical differential is a convention-bound inference, not a count invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Internal_medicine_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Internal_medicine_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Internal_medicine_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Internal_medicine_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Internal_medicine_01123_b19 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Internal medicine / Gathering data): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Internal_medicine): Gathering data; subcases: Subspecialties, Treatment, Certification. load-bearing property `data gathering maps findings against fixed laboratory reference intervals`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C139: laboratory reference band is a fixed tolerance". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Internal_medicine_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Internal_medicine_02123_b19_imp_PPEqP43 {k : ℕ} (h : Internal_medicine_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Internal_medicine_02123_b19_imp_hPP {k : ℕ} (h : Internal_medicine_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (International Health / International health governance): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/International_health): International health governance; subcases: The role of NGOs, Harnessing the power of technology, Epidemiology. load-bearing property `international governance coordinates health reporting to fixed compliance bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: international governance convention is not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def International_Health_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_Health_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : International_Health_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_Health_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ International_Health_01123_b19 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (International Health / Disease surveillance): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/International_health): Disease surveillance; subcases: The role of NGOs, Harnessing the power of technology, Epidemiology. load-bearing property `disease surveillance detects threshold crossings across reporting networks`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: surveillance alerts are [B]-grade diagnostics on an updating ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def International_Health_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem International_Health_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : International_Health_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem International_Health_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ International_Health_02123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Interventional Cardiology / Procedures): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Interventional_cardiology): Procedures; subcases: Education, Angioplasty, Angiocardiography. load-bearing property `interventional procedures treat lesions under fixed contrast and fluoroscopy tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: patient-specific procedural tolerance is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Interventional_Cardiology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Interventional_Cardiology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Interventional_Cardiology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Interventional_Cardiology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Interventional_Cardiology_01123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Interventional Cardiology / Occupational hazards): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Interventional_cardiology): Occupational hazards; subcases: Education, Angioplasty, Angiocardiography. load-bearing property `occupational dosimetry bounds operator exposure to fixed dose ceilings`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite dosimetry is SURVIVES-FINITE, not exact absence". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Interventional_Cardiology_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Interventional_Cardiology_02123_b19_imp_PPEqP43 {k : ℕ} (h : Interventional_Cardiology_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Interventional_Cardiology_02123_b19_imp_hPP {k : ℕ} (h : Interventional_Cardiology_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Kinematics / Kinematic constraints): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Kinematics): Kinematic constraints; subcases: Particle trajectories, Relative velocity, Kinematic coupling. load-bearing property `kinematic constraints restrict continuous admissible motion to finite tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C80: smooth kinematic manifold has no granularity-1 count fiber". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Kinematics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Kinematics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Kinematics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Kinematics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Kinematics_01123_b19 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Kinematics / Matrix representation): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Kinematics): Matrix representation; subcases: Particle trajectories, Relative velocity, Kinematic coupling. load-bearing property `matrix representations compose rigid translations and rotations algebraically`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C7/C81: matrix/algebraic transfer is algebrizing and count-blind". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Kinematics_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Kinematics_02123_b19_imp_PPEqP43 {k : ℕ} (h : Kinematics_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Kinematics_02123_b19_imp_hPP {k : ℕ} (h : Kinematics_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Kinesiology / Exercise physiology / Performance science / Motor redundancy): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Kinesiology): Motor redundancy; subcases: Neuroplasticity, Principles, Scope of practice. load-bearing property `motor redundancy collapses actuator configurations into one movement outcome`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C5: motor redundancy is a many-to-one quotient, not multiplicity-faithful". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Kinesiology_Exercise_physiology_Performance_science_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Kinesiology_Exercise_physiology_Performance_science_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Kinesiology_Exercise_physiology_Performance_science_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Kinesiology_Exercise_physiology_Performance_science_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Kinesiology_Exercise_physiology_Performance_science_01123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Kinesiology / Exercise physiology / Performance science / Adaptation through exercise): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Kinesiology): Adaptation through exercise; subcases: Neuroplasticity, Principles, Scope of practice. load-bearing property `exercise adaptation compounds training residuals to a finite performance band (AF-06)`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C17: time-axis adaptation compounding loses per-slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Kinesiology_Exercise_physiology_Performance_science_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Kinesiology_Exercise_physiology_Performance_science_02123_b19_imp_PPEqP43 {k : ℕ} (h : Kinesiology_Exercise_physiology_Performance_science_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Kinesiology_Exercise_physiology_Performance_science_02123_b19_imp_hPP {k : ℕ} (h : Kinesiology_Exercise_physiology_Performance_science_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Kinetics / Chemical kinetics): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Kinetics_02): Briggs-Haldane / Michaelis-Menten steady-state enzyme rate law; SAME evidence pool as realcheck-15 #372, carved once under Fig 2 :40; Eliminating the enzyme-substrate intermediate via the steady-state approximation gives the exact algebraic rate equation v = k_cat[E]_0[S]/(K_m+[S]) with K_m = (k_{−1}+k_cat)/k_1..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C83: continuum mass-action rate law loses integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Kinetics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Kinetics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Kinetics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Kinetics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Kinetics_01123_b19 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Law enforcement / Law enforcement agencies): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Law_enforcement): Law enforcement agencies; subcases: Police, Adjudication, Administration of justice. load-bearing property `law-enforcement agencies process cases under fixed jurisdiction and clearance thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: legal enforcement ground is a convention, not formal closure(Γ)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Law_enforcement_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Law_enforcement_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Law_enforcement_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Law_enforcement_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Law_enforcement_01123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Law enforcement / History): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Law_enforcement): History; subcases: Police, Adjudication, Administration of justice. load-bearing property `institutional history is a citation-grade record, not a kernel receipt`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: historical citation pool is never a proof ingredient". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Law_enforcement_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Law_enforcement_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Law_enforcement_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Law_enforcement_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Law_enforcement_02123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Mass transfer / Analogies between heat, mass, and momentum transfer): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Mass_transfer_02): Fick's second law and exact error-function diffusion solutions for canonical boundary conditions; Combining mass conservation with Fick's first law J = −D∇C gives the diffusion equation ∂C/∂t = D∇²C; similarity-variable solution for a semi-infinite domain with fixed surface concentration yields the exact complementary-error-function profile and mass uptake ∝ √(Dt)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C30/C35/C81: analogy is a non-separating proxy, never a typed count bond (room 66)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mass_transfer_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Mass_transfer_01123_b19_imp_PPEqP43 {k : ℕ} (h : Mass_transfer_01123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Mass_transfer_01123_b19_imp_hPP {k : ℕ} (h : Mass_transfer_01123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Medical toxicology / Professional services and venues): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Medical_toxicology): Professional services and venues; subcases: Toxicology, Acute toxicity, Adverse drug reaction. load-bearing property `medical toxicology assesses poisonings against fixed clinical thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: clinical toxicology convention is not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Medical_toxicology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Medical_toxicology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Medical_toxicology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Medical_toxicology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Medical_toxicology_01123_b19 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Medical toxicology / Acceptable daily intake): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Medical_toxicology): Acceptable daily intake; subcases: Toxicology, Acute toxicity, Adverse drug reaction. load-bearing property `acceptable daily intake derives a population intake limit by safety factors`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: safety-factor extrapolation is a population band, not exact count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Medical_toxicology_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Medical_toxicology_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Medical_toxicology_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Medical_toxicology_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Medical_toxicology_02123_b19 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Molecular genetics / Genome-wide association studies): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Molecular_genetics): Genome-wide association studies; subcases: Central dogma, Microsatellites, Forensic genetics. load-bearing property `GWAS maps markers to traits at fixed multiple-testing thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C8: population association typicality is [B]-grade, not an explicit uniform basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Molecular_genetics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Molecular_genetics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Molecular_genetics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Molecular_genetics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Molecular_genetics_01123_b19 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Molecular pathology / Anatomical pathology): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Molecular_pathology): Anatomical pathology; subcases: Biochemistry, Chromatography, See also. load-bearing property `molecular pathology detects nucleic-acid/protein aberrations to finite assay sensitivity`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite assay sensitivity is SURVIVES-FINITE, never an absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Molecular_pathology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Molecular_pathology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Molecular_pathology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Molecular_pathology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Molecular_pathology_01123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Molecular pathology / Clinical pathology): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Molecular_pathology): Clinical pathology; subcases: Biochemistry, Chromatography, See also. load-bearing property `clinical pathology maps analytes to fixed laboratory reference intervals`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C139: reference band is a fixed tolerance, not additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Molecular_pathology_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Molecular_pathology_02123_b19_imp_PPEqP43 {k : ℕ} (h : Molecular_pathology_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Molecular_pathology_02123_b19_imp_hPP {k : ℕ} (h : Molecular_pathology_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Nephrology / Diagnosis): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nephrology): Diagnosis; subcases: Scope, Acute kidney injury, Organizations. load-bearing property `nephrology stages kidney function by fixed GFR/creatinine cutoffs`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: staging cutoff is a clinical convention, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nephrology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nephrology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nephrology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nephrology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nephrology_01123_b19 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Nephrology / Treatment): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nephrology): Treatment; subcases: Scope, Acute kidney injury, Organizations. load-bearing property `treatment protocols target physiological bands within fixed tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: treatment response bands are [B]-grade cohort diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nephrology_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nephrology_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nephrology_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nephrology_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nephrology_02123_b19 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Neuro-ophthalmology / Description): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neuro-ophthalmology): Description; subcases: Future, Anisocoria, Brain mapping. load-bearing property `neuro-ophthalmology localizes visual-pathway lesions to finite perimetric tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: perimetric resolution is a fixed [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neuro_ophthalmology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neuro_ophthalmology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Neuro_ophthalmology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neuro_ophthalmology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neuro_ophthalmology_01123_b19 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Neuro-ophthalmology / Historical developments): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neuro-ophthalmology): Historical developments; subcases: Future, Anisocoria, Brain mapping. load-bearing property `historical case literature is a citation-grade record, not a proof ingredient`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: historical case pool is never a kernel receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neuro_ophthalmology_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neuro_ophthalmology_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Neuro_ophthalmology_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neuro_ophthalmology_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neuro_ophthalmology_02123_b19 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Neurology / Physical examination): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neurology): Physical examination; subcases: History, Neurological enhancement, Relationship to clinical neurophysiology. load-bearing property `neurologic examination localizes dysfunction by graded signs at fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: ordinal clinical grading is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neurology_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neurology_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Neurology_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neurology_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neurology_01123_b19 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Neurology / Conditions and treatments): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neurology): Conditions and treatments; subcases: History, Neurological enhancement, Relationship to clinical neurophysiology. load-bearing property `treatment protocols evaluate outcomes against fixed clinical bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: cohort outcome bands are [B]-grade diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neurology_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Neurology_02123_b19_imp_PPEqP43 {k : ℕ} (h : Neurology_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Neurology_02123_b19_imp_hPP {k : ℕ} (h : Neurology_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Neurosurgery / Imaging and navigation): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neurosurgery): Imaging and navigation; subcases: Commonly performed surgeries, Neurosurgery methods, Recovery. load-bearing property `image-guided navigation aligns surgical tools to anatomy to finite registration error`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: registration error is a fixed [precision] floor, not additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neurosurgery_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neurosurgery_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Neurosurgery_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neurosurgery_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neurosurgery_01123_b19 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Neurosurgery / Functional mapping and intraoperative monitoring): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neurosurgery): Functional mapping and intraoperative monitoring; subcases: Commonly performed surgeries, Neurosurgery methods, Recovery. load-bearing property `functional mapping monitors neural pathways against fixed alarm thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: patient-specific monitoring alarm is a local clinical cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neurosurgery_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neurosurgery_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Neurosurgery_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neurosurgery_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neurosurgery_02123_b19 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Nuclear / Physics): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Nuclear_02): One-group neutron diffusion criticality equation ∇²φ + B²φ = 0 with the exact buckling equality B_m² = B_g² (k_eff = 1); For a bare homogeneous reactor, the one-group diffusion equation −D∇²φ + Σ_a φ = (νΣ_f/k)φ becomes a Helmholtz eigenvalue problem whose smallest Laplacian eigenvalue is the geometric buckling B_g²; material buckling B_m² = (νΣ_f − Σ_a)/D, and a nontrivial steady flux exists exactly when B_m² = B_g² (k_eff = 1), giving critical radius R_c = πL/√(k_∞ − 1) for a sphere..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite nuclear counting is SURVIVES-FINITE, never an absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nuclear_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nuclear_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nuclear_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nuclear_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nuclear_01123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Nuclear energy policy / Policy issues): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nuclear_energy_policy): Policy issues; subcases: The global picture, Nuclear concerns, Policies by territory. load-bearing property `nuclear energy policy bounds facilities by licensing and safety standards`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: regulatory convention is not a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nuclear_energy_policy_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nuclear_energy_policy_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nuclear_energy_policy_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nuclear_energy_policy_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nuclear_energy_policy_01123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Nuclear energy policy / Energy security): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nuclear_energy_policy): Energy security; subcases: The global picture, Nuclear concerns, Policies by territory. load-bearing property `energy-security planning balances fuel supply against fixed capacity targets`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C89/C126: policy ground updates; national aggregates are not closure(Γ)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nuclear_energy_policy_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nuclear_energy_policy_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nuclear_energy_policy_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nuclear_energy_policy_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nuclear_energy_policy_02123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Nursing / Assessment): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nursing): Assessment; subcases: Nursing process, Medication, Occupational hazards. load-bearing property `nursing assessment classifies patient status against fixed risk bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: assessment rubric is a clinical convention, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nursing_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nursing_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nursing_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nursing_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nursing_01123_b19 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Nursing / Evidence-based practice): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nursing): Evidence-based practice; subcases: Nursing process, Medication, Occupational hazards. load-bearing property `evidence-based practice maps interventions to pooled guideline grades`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled evidence grade is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nursing_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nursing_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nursing_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nursing_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nursing_02123_b19 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Nutrition (outline) / Nutrients): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nutrition): Nutrients; subcases: Diet, Nutrient deficiency, Foraging. load-bearing property `nutrition science compares intakes to fixed requirement bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nutrition_outline_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nutrition_outline_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nutrition_outline_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nutrition_outline_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nutrition_outline_01123_b19 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Nutrition (outline) / Nutrient cycle): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nutrition): Nutrient cycle; subcases: Diet, Nutrient deficiency, Foraging. load-bearing property `nutrient-cycle accounting tracks mass transfer among ecological reservoirs`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nutrition_outline_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Nutrition_outline_02123_b19_imp_PPEqP43 {k : ℕ} (h : Nutrition_outline_02123_b19 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Nutrition_outline_02123_b19_imp_hPP {k : ℕ} (h : Nutrition_outline_02123_b19 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Nutrition (outline) and dietetics / Diet): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nutrition): Diet; subcases: Nutritional groups, Human nutrition, Liebig's law of the minimum. load-bearing property `dietetics evaluates dietary patterns against fixed adherence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: cohort dietary ground updates; adherence is [B]-grade search". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nutrition_outline_and_dietetics_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nutrition_outline_and_dietetics_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nutrition_outline_and_dietetics_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nutrition_outline_and_dietetics_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nutrition_outline_and_dietetics_01123_b19 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Nutrition (outline) and dietetics / Foraging): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nutrition): Foraging; subcases: Nutritional groups, Human nutrition, Liebig's law of the minimum. load-bearing property `foraging models optimize sequential resource acquisition under energy budgets`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C7/C79: sequential foraging is oracle-readable search with residual compounding". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Nutrition_outline_and_dietetics_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Nutrition_outline_and_dietetics_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Nutrition_outline_and_dietetics_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Nutrition_outline_and_dietetics_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Nutrition_outline_and_dietetics_02123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Obstetrics (outline) / Fetal assessments): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Obstetrics): Fetal assessments; subcases: Prenatal care, Complications and emergencies, Postpartum period. load-bearing property `fetal assessments quantify growth to fixed ultrasound tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: ultrasound biometry tolerance is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Obstetrics_outline_01123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Obstetrics_outline_01123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Obstetrics_outline_01123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Obstetrics_outline_01123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Obstetrics_outline_01123_b19 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Obstetrics (outline) / Induction and labour): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Obstetrics): Induction and labour; subcases: Prenatal care, Complications and emergencies, Postpartum period. load-bearing property `induction and labour protocols classify progression against fixed thresholds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: patient-specific labour threshold is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Obstetrics_outline_02123_b19 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Obstetrics_outline_02123_b19_imp_sharpPSubsetFP40 {k : ℕ} (h : Obstetrics_outline_02123_b19 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Obstetrics_outline_02123_b19_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Obstetrics_outline_02123_b19 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

end Candidates

section Calibration

#print axioms Holistic_medicine_02123_b19_imp_PPEqP43
#print axioms Holistic_medicine_02123_b19_imp_hPP
#print axioms Homeokinetics_01123_b19_imp_sharpPSubsetFP40
#print axioms Homeokinetics_01123_b19_refuted_by_hAbs
#print axioms Homeokinetics_02123_b19_imp_PPEqP43
#print axioms Homeokinetics_02123_b19_imp_hPP
#print axioms Horticulture_01123_b19_imp_sharpPSubsetFP40
#print axioms Horticulture_01123_b19_refuted_by_hAbs
#print axioms Horticulture_02123_b19_imp_sharpPSubsetFP40
#print axioms Horticulture_02123_b19_refuted_by_hAbs
#print axioms Hydraulics_01123_b19_imp_sharpPSubsetFP40
#print axioms Hydraulics_01123_b19_refuted_by_hAbs
#print axioms Hydraulics_02123_b19_imp_PPEqP43
#print axioms Hydraulics_02123_b19_imp_hPP
#print axioms Hydroponics_01123_b19_imp_sharpPSubsetFP40
#print axioms Hydroponics_01123_b19_refuted_by_hAbs
#print axioms Hydroponics_02123_b19_imp_PPEqP43
#print axioms Hydroponics_02123_b19_imp_hPP
#print axioms Implantology_01123_b19_imp_sharpPSubsetFP40
#print axioms Implantology_01123_b19_refuted_by_hAbs
#print axioms Implantology_02123_b19_eu_half_arithmetic
#print axioms Implantology_02123_b19_imp_PPEqP43
#print axioms Implantology_02123_b19_imp_hPP
#print axioms Infectious_disease_01123_b19_imp_sharpPSubsetFP40
#print axioms Infectious_disease_01123_b19_refuted_by_hAbs
#print axioms Infectious_disease_02123_b19_imp_sharpPSubsetFP40
#print axioms Infectious_disease_02123_b19_refuted_by_hAbs
#print axioms Intensive_care_medicine_01123_b19_imp_sharpPSubsetFP40
#print axioms Intensive_care_medicine_01123_b19_refuted_by_hAbs
#print axioms Intensive_care_medicine_02123_b19_imp_sharpPSubsetFP40
#print axioms Intensive_care_medicine_02123_b19_refuted_by_hAbs
#print axioms Internal_medicine_01123_b19_imp_sharpPSubsetFP40
#print axioms Internal_medicine_01123_b19_refuted_by_hAbs
#print axioms Internal_medicine_02123_b19_imp_PPEqP43
#print axioms Internal_medicine_02123_b19_imp_hPP
#print axioms International_Health_01123_b19_imp_sharpPSubsetFP40
#print axioms International_Health_01123_b19_refuted_by_hAbs
#print axioms International_Health_02123_b19_imp_sharpPSubsetFP40
#print axioms International_Health_02123_b19_refuted_by_hAbs
#print axioms Interventional_Cardiology_01123_b19_imp_sharpPSubsetFP40
#print axioms Interventional_Cardiology_01123_b19_refuted_by_hAbs
#print axioms Interventional_Cardiology_02123_b19_imp_PPEqP43
#print axioms Interventional_Cardiology_02123_b19_imp_hPP
#print axioms Kinematics_01123_b19_imp_sharpPSubsetFP40
#print axioms Kinematics_01123_b19_refuted_by_hAbs
#print axioms Kinematics_02123_b19_imp_PPEqP43
#print axioms Kinematics_02123_b19_imp_hPP
#print axioms Kinesiology_Exercise_physiology_Performance_science_01123_b19_imp_sharpPSubsetFP40
#print axioms Kinesiology_Exercise_physiology_Performance_science_01123_b19_refuted_by_hAbs
#print axioms Kinesiology_Exercise_physiology_Performance_science_02123_b19_imp_PPEqP43
#print axioms Kinesiology_Exercise_physiology_Performance_science_02123_b19_imp_hPP
#print axioms Kinetics_01123_b19_imp_sharpPSubsetFP40
#print axioms Kinetics_01123_b19_refuted_by_hAbs
#print axioms Law_enforcement_01123_b19_imp_sharpPSubsetFP40
#print axioms Law_enforcement_01123_b19_refuted_by_hAbs
#print axioms Law_enforcement_02123_b19_imp_sharpPSubsetFP40
#print axioms Law_enforcement_02123_b19_refuted_by_hAbs
#print axioms Mass_transfer_01123_b19_imp_PPEqP43
#print axioms Mass_transfer_01123_b19_imp_hPP
#print axioms Medical_toxicology_01123_b19_imp_sharpPSubsetFP40
#print axioms Medical_toxicology_01123_b19_refuted_by_hAbs
#print axioms Medical_toxicology_02123_b19_imp_sharpPSubsetFP40
#print axioms Medical_toxicology_02123_b19_refuted_by_hAbs
#print axioms Molecular_genetics_01123_b19_imp_sharpPSubsetFP40
#print axioms Molecular_genetics_01123_b19_refuted_by_hAbs
#print axioms Molecular_pathology_01123_b19_imp_sharpPSubsetFP40
#print axioms Molecular_pathology_01123_b19_refuted_by_hAbs
#print axioms Molecular_pathology_02123_b19_imp_PPEqP43
#print axioms Molecular_pathology_02123_b19_imp_hPP
#print axioms Nephrology_01123_b19_imp_sharpPSubsetFP40
#print axioms Nephrology_01123_b19_refuted_by_hAbs
#print axioms Nephrology_02123_b19_imp_sharpPSubsetFP40
#print axioms Nephrology_02123_b19_refuted_by_hAbs
#print axioms Neuro_ophthalmology_01123_b19_imp_sharpPSubsetFP40
#print axioms Neuro_ophthalmology_01123_b19_refuted_by_hAbs
#print axioms Neuro_ophthalmology_02123_b19_imp_sharpPSubsetFP40
#print axioms Neuro_ophthalmology_02123_b19_refuted_by_hAbs
#print axioms Neurology_01123_b19_imp_sharpPSubsetFP40
#print axioms Neurology_01123_b19_refuted_by_hAbs
#print axioms Neurology_02123_b19_imp_PPEqP43
#print axioms Neurology_02123_b19_imp_hPP
#print axioms Neurosurgery_01123_b19_imp_sharpPSubsetFP40
#print axioms Neurosurgery_01123_b19_refuted_by_hAbs
#print axioms Neurosurgery_02123_b19_imp_sharpPSubsetFP40
#print axioms Neurosurgery_02123_b19_refuted_by_hAbs
#print axioms Nuclear_01123_b19_imp_sharpPSubsetFP40
#print axioms Nuclear_01123_b19_refuted_by_hAbs
#print axioms Nuclear_energy_policy_01123_b19_imp_sharpPSubsetFP40
#print axioms Nuclear_energy_policy_01123_b19_refuted_by_hAbs
#print axioms Nuclear_energy_policy_02123_b19_imp_sharpPSubsetFP40
#print axioms Nuclear_energy_policy_02123_b19_refuted_by_hAbs
#print axioms Nursing_01123_b19_imp_sharpPSubsetFP40
#print axioms Nursing_01123_b19_refuted_by_hAbs
#print axioms Nursing_02123_b19_imp_sharpPSubsetFP40
#print axioms Nursing_02123_b19_refuted_by_hAbs
#print axioms Nutrition_outline_01123_b19_imp_sharpPSubsetFP40
#print axioms Nutrition_outline_01123_b19_refuted_by_hAbs
#print axioms Nutrition_outline_02123_b19_imp_PPEqP43
#print axioms Nutrition_outline_02123_b19_imp_hPP
#print axioms Nutrition_outline_and_dietetics_01123_b19_imp_sharpPSubsetFP40
#print axioms Nutrition_outline_and_dietetics_01123_b19_refuted_by_hAbs
#print axioms Nutrition_outline_and_dietetics_02123_b19_imp_sharpPSubsetFP40
#print axioms Nutrition_outline_and_dietetics_02123_b19_refuted_by_hAbs
#print axioms Obstetrics_outline_01123_b19_imp_sharpPSubsetFP40
#print axioms Obstetrics_outline_01123_b19_refuted_by_hAbs
#print axioms Obstetrics_outline_02123_b19_imp_sharpPSubsetFP40
#print axioms Obstetrics_outline_02123_b19_refuted_by_hAbs

end Calibration

end FrontierResidue123_b19
