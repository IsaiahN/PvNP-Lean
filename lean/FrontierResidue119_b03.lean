/-
  ROOM residue_119 / BATCH B03 -- UNTESTED EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_119_b03 booked with exact errors on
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma119_b03 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma119_b03 with no added constant. The universe outside
  closure(Gamma119_b03) is unclosed, a compound of ∞; no statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue119_b03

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b03. -/
def ClosureGamma119_b03 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma119_b03`: no hypothesis, no added constant. -/
theorem closureGamma119_b03 : ClosureGamma119_b03 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule119_b03 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule119_b03 : FixedSliderule119_b03 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates

/-- FIELD-NATIVE (Military geography / Types of terrain): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Military_geography): Types of terrain; subcases: Types of terrain, Urbanistics, Resources; future flashpoints.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical terrain-passability classes on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Military_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Military_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Military_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Military_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Military_geography119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Navigation / Passage planning): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Navigation): Passage planning; subcases: Passage planning, Inertial navigation, Integrated bridge systems.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical waypoint routes on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Navigation119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Navigation119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Navigation119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Navigation119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Navigation119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Palaeogeography / Paleomap): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Palaeogeography): Paleomap; subcases: Paleomap, Appalachian Basin, Palaeography.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "distinct count fibers project to the same paleomap on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Palaeogeography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Palaeogeography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Palaeogeography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Palaeogeography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Palaeogeography119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Physical geography (outline) / Sub-branches): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_geography): Sub-branches; subcases: Sub-branches, Historical evolution of the discipline.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical sub-branch profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_geography_outline119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_geography_outline119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_geography_outline119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_geography_outline119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_geography_outline119_b03 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Planetary cartography / Cartographic products): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Planetary_cartography): Cartographic products; subcases: Cartographic products, Products.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "distinct count fibers project to identical planetary maps on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_cartography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Planetary_cartography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Planetary_cartography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Planetary_cartography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Planetary_cartography119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Political geography and Geopolitics / Areas of study): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Political_geography): Areas of study; subcases: Areas of study, Critical political geography, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical territorial partitions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Political_geography_and_Geopolitics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Political_geography_and_Geopolitics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Political_geography_and_Geopolitics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Political_geography_and_Geopolitics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Political_geography_and_Geopolitics119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Regional geography / Basics): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Regional_geography): Basics; subcases: Basics, Approach, Notable figures.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical regional partitions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Regional_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Regional_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Regional_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Regional_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Regional_geography119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Religion geography / Sacred places): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Religion_and_geography): Sacred places; subcases: Sacred places, Geopolitics, Research traditions.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical sacred-site sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Religion_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Religion_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Religion_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Religion_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Religion_geography119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Social geography / Post-war period): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Social_geography): Post-war period; subcases: Post-war period, History, Textbooks.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical group statistics on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Social_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Social_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Social_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Social_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Social_geography119_b03 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Soil geography / Soil classification): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): USDA Soil Taxonomy hierarchical diagnostic-horizon classification keys (Soil Survey Staff, Agriculture Handbook No. 436, 1975); mechanism: Deterministic hierarchical binary/multiway key over objective measurable diagnostic horizons and moisture/temperature regimes; assigns each soil pedon to exactly one taxonomic class, decidable by finite threshold comparisons..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical soil classes on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Soil_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Soil_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Soil_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Soil_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Soil_geography119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Strategic geography / Central place theory): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Strategic_geography): Central place theory; subcases: Central place theory, Tobler's first law of geography, Distance decay.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical central-place hierarchies on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Strategic_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Strategic_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Strategic_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Strategic_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Strategic_geography119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Time geography / Time-use research): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Kelley-Walker Critical Path Method (CPM): exact longest-path scheduling and time-cost tradeoff on activity networks (same primary source as Construction; duplicate evidence pool, Fig 2 :40); mechanism: Forward/backward pass computes earliest/latest start times and critical activities in a finite DAG (polynomial DP); LP solves time-cost crashing; exact in its deterministic finite model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical time-use distributions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Time_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Time_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Time_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Time_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Time_geography119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Topography / Digital elevation modeling): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Peucker-Chrisman-Fowler-Mark Triangulated Irregular Network (TIN): Delaunay triangulation with explicit clockwise neighbor-list topology and fixed error tolerance; mechanism: Deterministic Delaunay triangulation of terrain sample points plus refinement adding support points at worst-fit locations until max discrepancy is within a pre-specified tolerance; exact finite planar subdivision with Euler relation 2N-B-2 triangular facets..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "distinct count fibers project to the same DEM on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Topography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Topography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Topography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Topography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Topography119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Tourism geography / Central place theory): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Tourism_geography): Central place theory; subcases: Central place theory, Distance decay, Niagara Falls.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical destination hierarchies on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Tourism_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Tourism_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Tourism_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Tourism_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Tourism_geography119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Urban geography / Urbanization): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Urban_geography): Urbanization; subcases: Urbanization, Flow of Economic and Natural Resources Within Urban Environments, Research topics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical urbanization rates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Urban_geography119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Urban_geography119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Urban_geography119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Urban_geography119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Urban_geography119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Anarchist economics / Mutualism (economic theory)): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Anarchism): Mutualism (economic theory); subcases: Mutualism (economic theory), Anarcho-syndicalism, Schools of thought.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical mutual-credit equilibria on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Anarchist_economics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Anarchist_economics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Anarchist_economics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Anarchist_economics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Anarchist_economics119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Animal communications / Modes): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Spence's job-market signaling model (separating vs pooling equilibria under asymmetric information); extended in animal communication by Zahavi's handicap principle and Maynard Smith-Harper; mechanism: Explicit finite signaling game solved for separating and pooling Bayesian equilibria; the single-crossing/differential-cost condition gives an exact inequality characterizing when costly signals separate types..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same modality/support set on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Animal_communications119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Animal_communications119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Animal_communications119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Animal_communications119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Animal_communications119_b03 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Apiology / Subdivisions): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Melittology): Subdivisions; subcases: Subdivisions, Honey bee, Beekeeping.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical subfamily assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Apiology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Apiology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Apiology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Apiology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Apiology119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Applied economics / More modern views): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Applied_economics): More modern views; subcases: More modern views, Critique, Origins of the term.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical policy recommendations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Applied_economics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Applied_economics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Applied_economics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Applied_economics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Applied_economics119_b03 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Arachnology / Acarology): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Fitch maximum parsimony algorithm for ancestral character reconstruction on a fixed phylogenetic tree; mechanism: Bottom-up Fitch algorithm computes the ancestral character-state set at each node by intersection (cost 0) or union (cost +1), giving the exact minimum number of state changes on a given tree; finding the globally most-parsimonious tree remains brute-force/NP-hard..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical mite/tick taxon sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Arachnology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Arachnology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Arachnology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Arachnology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Arachnology119_b03 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Archival science / The principle of provenance): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): OAIS Reference Model (ISO 14721:2003 / CCSDS 650.0-B-1): SIP/AIP/DIP information packages and six functional entities; mechanism: Defines six functional entities (Ingest, Archival Storage, Data Management, Access, Administration, Preservation Planning) and three exact package types (SIP, AIP, DIP) with provenance, context, reference and fixity information enabling deterministic bit-level integrity verification and migration..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical provenance chains on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Archival_science119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Archival_science119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Archival_science119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Archival_science119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Archival_science119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Archivist / Archival appraisal): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): ISAD(G): General International Standard Archival Description (26 elements, 6 essential, multilevel description); mechanism: Defines 26 descriptive elements in 7 areas with 6 essential elements (reference code, title, name of creator, dates, extent, level of description) and four multilevel description principles linking each unit to its parent level; deterministic conformance checking is possible..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical retention selections on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Archivist119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Archivist119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Archivist119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Archivist119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Archivist119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Arms control / Enforcement): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Arms_control): Enforcement; subcases: Enforcement, Theory of arms control, Enactment.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical compliance scores on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Arms_control119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Arms_control119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Arms_control119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Arms_control119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Arms_control119_b03 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Arthropodology / Subfields): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Arthropodology): Subfields; subcases: Subfields, Entomology, Journals.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical subfield assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Arthropodology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Arthropodology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Arthropodology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Arthropodology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Arthropodology119_b03 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Automotive engineering / The V-approach): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Automotive_engineering): The V-approach; subcases: The V-approach, The modern automotive product engineering process, Job functions.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical V-model sign-offs on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Automotive_engineering119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Automotive_engineering119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Automotive_engineering119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Automotive_engineering119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Automotive_engineering119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Batrachology / Amphibian): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Batrachology): Amphibian; subcases: Amphibian, Herpetology, Notable batrachologists.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical amphibian taxon sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Batrachology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Batrachology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Batrachology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Batrachology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Batrachology119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Behavioural economics / Prospect theory): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): McKelvey-Palfrey Quantal Response Equilibrium (QRE) for normal-form games (logit statistical best responses); mechanism: Replaces exact best-response correspondence with smooth, strictly increasing logit quantal response functions sigma_ij(lambda*u_i); Brouwer's fixed-point theorem gives existence, and the fixed-point equations are numerically solvable for finite games, fitting experimental deviations from Nash..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical prospect values on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Behavioural_economics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Behavioural_economics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Behavioural_economics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Behavioural_economics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Behavioural_economics119_b03 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Bibliometrics / Bibliometric reductionism, metrics, and structuration of a research field (1960–1990)): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Hirsch's h-index and the subsequent altmetrics/open-metrics family of citation and attention indicators; mechanism: Sort the Np paper citation counts descending and take the largest h with count[h] >= h; the definition is an exact finite fixed point of a monotone rank condition, computable in O(Np log Np) (or linear time with bucketed counts)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical h-index/citation ranks on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bibliometrics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bibliometrics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Bibliometrics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bibliometrics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bibliometrics119_b03 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Biochemical engineering / Applications): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biochemical_engineering): Applications; subcases: Applications, Biotechnology, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bioprocess yields on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biochemical_engineering119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biochemical_engineering119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Biochemical_engineering119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biochemical_engineering119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biochemical_engineering119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Biochemical systems theory / Representation): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biochemical_systems_theory): Representation; subcases: Representation, Power-law, Dynamical systems.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window representation fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biochemical_systems_theory119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biochemical_systems_theory119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Biochemical_systems_theory119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biochemical_systems_theory119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biochemical_systems_theory119_b03 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Bioeconomics / Bioeconomics (fisheries)): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Gordon-Schaefer static fishery equilibrium and Clark's dynamic optimal-harvesting rule via Pontryagin's maximum principle; mechanism: Maximizes present value of harvest under logistic stock growth F(S) = rS(1-S/K); the Pontryagin maximum principle yields a most-rapid-approach singular path to the optimal escapement S* solving F'(S*) = delta + c'(S*)/p, with open-access equilibrium total revenue = total cost (f_BE = 2 f_MEY in the linear Schaefer case)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical harvest equilibria on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bioeconomics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bioeconomics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Bioeconomics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bioeconomics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bioeconomics119_b03 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Bioengineering / Sub-disciplines): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biological_engineering): Sub-disciplines; subcases: Sub-disciplines, History, Education.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical sub-discipline assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bioengineering119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bioengineering119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Bioengineering119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bioengineering119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bioengineering119_b03 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Biomechanical engineering / Application domains and related areas): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biomechanical_engineering): Application domains and related areas; subcases: Application domains and related areas, Biomechanics, Research Groups.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical load/stress margins on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biomechanical_engineering119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biomechanical_engineering119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Biomechanical_engineering119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biomechanical_engineering119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biomechanical_engineering119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Biomedical engineering / Biomedical sensors): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biomedical_engineering): Biomedical sensors; subcases: Biomedical sensors, Clinical engineering, Regulatory issues.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical clinical sensor readings on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biomedical_engineering119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biomedical_engineering119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Biomedical_engineering119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biomedical_engineering119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biomedical_engineering119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Bookmobile / History): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Bookmobile): History; subcases: History, Mobile Public Library, National Bookmobile Day.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bookmobile route coverage on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bookmobile119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bookmobile119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Bookmobile119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bookmobile119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bookmobile119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Bryozoology / Bryozoa): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Bryozoology): Bryozoa; subcases: Bryozoa, Organizations, Journals.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bryozoan taxon sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bryozoology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bryozoology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Bryozoology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bryozoology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bryozoology119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Business economics / Interpretations from various universities): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Business_economics): Interpretations from various universities; subcases: Interpretations from various universities, Ambiguity in the use of the term, Note.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical curricular interpretations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Business_economics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Business_economics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Business_economics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Business_economics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Business_economics119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Carcinology / Subfields): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Carcinology): Subfields; subcases: Subfields, Astacology, Journals.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical subfield assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Carcinology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Carcinology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Carcinology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Carcinology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Carcinology119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Cataloging / Six functions of bibliographic control): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): IFLA FRBR / IFLA LRM entity-relationship cataloging model with MARC 21 encoding and RDA content standard; mechanism: Defines Group 1 entities (work realized through expression, embodied in manifestation, exemplified by item) plus Group 2/3 agents and subjects, with typed attributes and relationships; MARC 21 supplies a fixed field/subfield encoding and RDA supplies deterministic descriptive rules..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical catalog records on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cataloging119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cataloging119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Cataloging119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cataloging119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cataloging119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Categorization / Binary vs multi-class classification): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Classification): Binary vs multi-class classification; subcases: Binary vs multi-class classification, No free lunch in search and optimization, Precision and recall.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "positive label identical on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Categorization119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Categorization119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Categorization119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Categorization119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Categorization119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Cetology / Identifying individuals): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cetology): Identifying individuals; subcases: Identifying individuals, Studying cetaceans, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical individual-ID sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cetology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cetology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Cetology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cetology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cetology119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Classification / Binary vs multi-class classification): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Confusion-matrix accuracy/precision/recall and ROC/AUC evaluation (Hanley-McNeil equivalence of AUC to the Mann-Whitney U statistic); mechanism: Tabulates the 2x2 confusion matrix from labeled outcomes at each threshold; plots TPR against FPR to form the ROC curve and computes AUC by the trapezoidal rule, provably equal to the Mann-Whitney rank statistic with standard error estimable from the finite sample..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same binary label on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Classification119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Classification119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Classification119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Classification119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Classification119_b03 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Cnidariology / Classification): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cnidaria): Classification; subcases: Classification, Cnidocytes, Evolutionary history.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical cnidarian taxon sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cnidariology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cnidariology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Cnidariology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cnidariology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cnidariology119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Collection management / Confirming reports): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Intelligence_collection_management): Confirming reports; subcases: Confirming reports, Collection guidance, Source sensitivity.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical corroboration confidences on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Collection_management119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Collection_management119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Collection_management119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Collection_management119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Collection_management119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Collection Management Policy / Inventories): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Collections_management): Inventories; subcases: Inventories, Collections management policy, Legal and ethical considerations.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical inventory lists on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Collection_Management_Policy119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Collection_Management_Policy119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Collection_Management_Policy119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Collection_Management_Policy119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Collection_Management_Policy119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Collections care / Risk assessment): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Disaster_preparedness_(cultural_property)): Risk assessment; subcases: Risk assessment, Disaster preparedness plan, Prevention.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical risk assessments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Collections_care119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Collections_care119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Collections_care119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Collections_care119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Collections_care119_b03 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Collective bargaining / Empirical findings): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Collective_bargaining): Empirical findings; subcases: Empirical findings, Sectoral collective bargaining, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical wage-premium estimates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Collective_bargaining119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Collective_bargaining119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Collective_bargaining119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Collective_bargaining119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Collective_bargaining119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Command and control / Command and control centers): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Command_and_control): Command and control centers; subcases: Command and control centers, Command and control warfare, Combat information center.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical command-center telemetry on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Command_and_control119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Command_and_control119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Command_and_control119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Command_and_control119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Command_and_control119_b03 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Communication physics / Applications): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Huffman's optimum minimum-redundancy (optimal prefix-free) coding algorithm; mechanism: Greedy bottom-up merging of the two least-probable symbols yields a full binary code tree minimizing expected code length over a finite known distribution; optimality proved by exchange argument/induction..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical Shannon capacity bounds on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Communication_physics119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Communication_physics119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Communication_physics119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Communication_physics119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Communication_physics119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Computer architecture / Instruction set architecture): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): CDC 6600 scoreboard dependency-tracking hardware (Thornton 1964) / Tomasulo reservation-station microarchitecture (1967); mechanism: Deterministic scoreboard issues each instruction as early as dependency constraints permit, resolving WAR/WAW/RAW conflicts via control signals and buffered register/unit state; exact finite-state hardware algorithm..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical ISA profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Computer_architecture119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Computer_architecture119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Computer_architecture119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Computer_architecture119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Computer_architecture119_b03 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Computer science / Theoretical computer science): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Computer_science): Theoretical computer science; subcases: Theoretical computer science, Discoveries, Applied computer science.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "YatesANF46 nnz = 2^(n−1)−1 (4095 > 1208, 65535 > 1632); room 53 165/220 counting mismatches". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Computer_science119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Computer_science119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Computer_science119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Computer_science119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Computer_science119_b03 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Conchology / Mollusc shell): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Conchology): Mollusc shell; subcases: Mollusc shell, Museums, Versus shell collecting.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical shell-morphology classes on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Conchology119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Conchology119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Conchology119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Conchology119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Conchology119_b03 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Conservation and restoration of cultural heritage / Preventive conservation): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): CIDOC Conceptual Reference Model (ISO 21127:2023) and the Object ID documentation checklist for cultural-heritage property; mechanism: Defines CRMbase classes (E5 Event, E7 Activity, E22 Man-Made Object, etc.), domain properties with domain/range constraints, and modular extensions (CRMdig, FRBRoo/LRMoo); RDF/OWL serializations permit deterministic schema-conformance checks and conflict-free merging..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical preventive-conservation coverages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Conservation_and_restoration_of_cultural119_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Conservation_and_restoration_of_cultural119_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Conservation_and_restoration_of_cultural119_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Conservation_and_restoration_of_cultural119_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Conservation_and_restoration_of_cultural119_b03 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

end Candidates

section Calibration

#print axioms closureGamma119_b03
#print axioms fixedSliderule119_b03
#print axioms Military_geography119_b03_imp_sharpPSubsetFP40
#print axioms Military_geography119_b03_refuted_by_hAbs
#print axioms Navigation119_b03_imp_sharpPSubsetFP40
#print axioms Navigation119_b03_refuted_by_hAbs
#print axioms Palaeogeography119_b03_imp_sharpPSubsetFP40
#print axioms Palaeogeography119_b03_refuted_by_hAbs
#print axioms Physical_geography_outline119_b03_imp_sharpPSubsetFP40
#print axioms Physical_geography_outline119_b03_refuted_by_hAbs
#print axioms Planetary_cartography119_b03_imp_sharpPSubsetFP40
#print axioms Planetary_cartography119_b03_refuted_by_hAbs
#print axioms Political_geography_and_Geopolitics119_b03_imp_sharpPSubsetFP40
#print axioms Political_geography_and_Geopolitics119_b03_refuted_by_hAbs
#print axioms Regional_geography119_b03_imp_sharpPSubsetFP40
#print axioms Regional_geography119_b03_refuted_by_hAbs
#print axioms Religion_geography119_b03_imp_sharpPSubsetFP40
#print axioms Religion_geography119_b03_refuted_by_hAbs
#print axioms Social_geography119_b03_imp_sharpPSubsetFP40
#print axioms Social_geography119_b03_refuted_by_hAbs
#print axioms Soil_geography119_b03_imp_sharpPSubsetFP40
#print axioms Soil_geography119_b03_refuted_by_hAbs
#print axioms Strategic_geography119_b03_imp_sharpPSubsetFP40
#print axioms Strategic_geography119_b03_refuted_by_hAbs
#print axioms Time_geography119_b03_imp_sharpPSubsetFP40
#print axioms Time_geography119_b03_refuted_by_hAbs
#print axioms Topography119_b03_imp_sharpPSubsetFP40
#print axioms Topography119_b03_refuted_by_hAbs
#print axioms Tourism_geography119_b03_imp_sharpPSubsetFP40
#print axioms Tourism_geography119_b03_refuted_by_hAbs
#print axioms Urban_geography119_b03_imp_sharpPSubsetFP40
#print axioms Urban_geography119_b03_refuted_by_hAbs
#print axioms Anarchist_economics119_b03_imp_sharpPSubsetFP40
#print axioms Anarchist_economics119_b03_refuted_by_hAbs
#print axioms Animal_communications119_b03_imp_sharpPSubsetFP40
#print axioms Animal_communications119_b03_refuted_by_hAbs
#print axioms Apiology119_b03_imp_sharpPSubsetFP40
#print axioms Apiology119_b03_refuted_by_hAbs
#print axioms Applied_economics119_b03_imp_sharpPSubsetFP40
#print axioms Applied_economics119_b03_refuted_by_hAbs
#print axioms Arachnology119_b03_imp_sharpPSubsetFP40
#print axioms Arachnology119_b03_refuted_by_hAbs
#print axioms Archival_science119_b03_imp_sharpPSubsetFP40
#print axioms Archival_science119_b03_refuted_by_hAbs
#print axioms Archivist119_b03_imp_sharpPSubsetFP40
#print axioms Archivist119_b03_refuted_by_hAbs
#print axioms Arms_control119_b03_imp_sharpPSubsetFP40
#print axioms Arms_control119_b03_refuted_by_hAbs
#print axioms Arthropodology119_b03_imp_sharpPSubsetFP40
#print axioms Arthropodology119_b03_refuted_by_hAbs
#print axioms Automotive_engineering119_b03_imp_sharpPSubsetFP40
#print axioms Automotive_engineering119_b03_refuted_by_hAbs
#print axioms Batrachology119_b03_imp_sharpPSubsetFP40
#print axioms Batrachology119_b03_refuted_by_hAbs
#print axioms Behavioural_economics119_b03_imp_sharpPSubsetFP40
#print axioms Behavioural_economics119_b03_refuted_by_hAbs
#print axioms Bibliometrics119_b03_imp_sharpPSubsetFP40
#print axioms Bibliometrics119_b03_refuted_by_hAbs
#print axioms Biochemical_engineering119_b03_imp_sharpPSubsetFP40
#print axioms Biochemical_engineering119_b03_refuted_by_hAbs
#print axioms Biochemical_systems_theory119_b03_imp_sharpPSubsetFP40
#print axioms Biochemical_systems_theory119_b03_refuted_by_hAbs
#print axioms Bioeconomics119_b03_imp_sharpPSubsetFP40
#print axioms Bioeconomics119_b03_refuted_by_hAbs
#print axioms Bioengineering119_b03_imp_sharpPSubsetFP40
#print axioms Bioengineering119_b03_refuted_by_hAbs
#print axioms Biomechanical_engineering119_b03_imp_sharpPSubsetFP40
#print axioms Biomechanical_engineering119_b03_refuted_by_hAbs
#print axioms Biomedical_engineering119_b03_imp_sharpPSubsetFP40
#print axioms Biomedical_engineering119_b03_refuted_by_hAbs
#print axioms Bookmobile119_b03_imp_sharpPSubsetFP40
#print axioms Bookmobile119_b03_refuted_by_hAbs
#print axioms Bryozoology119_b03_imp_sharpPSubsetFP40
#print axioms Bryozoology119_b03_refuted_by_hAbs
#print axioms Business_economics119_b03_imp_sharpPSubsetFP40
#print axioms Business_economics119_b03_refuted_by_hAbs
#print axioms Carcinology119_b03_imp_sharpPSubsetFP40
#print axioms Carcinology119_b03_refuted_by_hAbs
#print axioms Cataloging119_b03_imp_sharpPSubsetFP40
#print axioms Cataloging119_b03_refuted_by_hAbs
#print axioms Categorization119_b03_imp_sharpPSubsetFP40
#print axioms Categorization119_b03_refuted_by_hAbs
#print axioms Cetology119_b03_imp_sharpPSubsetFP40
#print axioms Cetology119_b03_refuted_by_hAbs
#print axioms Classification119_b03_imp_sharpPSubsetFP40
#print axioms Classification119_b03_refuted_by_hAbs
#print axioms Cnidariology119_b03_imp_sharpPSubsetFP40
#print axioms Cnidariology119_b03_refuted_by_hAbs
#print axioms Collection_management119_b03_imp_sharpPSubsetFP40
#print axioms Collection_management119_b03_refuted_by_hAbs
#print axioms Collection_Management_Policy119_b03_imp_sharpPSubsetFP40
#print axioms Collection_Management_Policy119_b03_refuted_by_hAbs
#print axioms Collections_care119_b03_imp_sharpPSubsetFP40
#print axioms Collections_care119_b03_refuted_by_hAbs
#print axioms Collective_bargaining119_b03_imp_sharpPSubsetFP40
#print axioms Collective_bargaining119_b03_refuted_by_hAbs
#print axioms Command_and_control119_b03_imp_sharpPSubsetFP40
#print axioms Command_and_control119_b03_refuted_by_hAbs
#print axioms Communication_physics119_b03_imp_sharpPSubsetFP40
#print axioms Communication_physics119_b03_refuted_by_hAbs
#print axioms Computer_architecture119_b03_imp_sharpPSubsetFP40
#print axioms Computer_architecture119_b03_refuted_by_hAbs
#print axioms Computer_science119_b03_imp_sharpPSubsetFP40
#print axioms Computer_science119_b03_refuted_by_hAbs
#print axioms Conchology119_b03_imp_sharpPSubsetFP40
#print axioms Conchology119_b03_refuted_by_hAbs
#print axioms Conservation_and_restoration_of_cultural119_b03_imp_sharpPSubsetFP40
#print axioms Conservation_and_restoration_of_cultural119_b03_refuted_by_hAbs
end Calibration

end FrontierResidue119_b03
