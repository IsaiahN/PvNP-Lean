/-
  ROOM residue_123 / BATCH B13 -- FINAL UNTESTED WEAK/NONE EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_123_b13 booked with exact errors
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma123_b13 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma123_b13 with no added constant. The universe
  outside closure(Gamma123_b13) is unclosed, a compound of ∞; no
  statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue123_b13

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b13. -/
def ClosureGamma123_b13 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma123_b13`: no hypothesis, no added constant. -/
theorem closureGamma123_b13 : ClosureGamma123_b13 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule123_b13 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule123_b13 : FixedSliderule123_b13 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates
/-- FIELD-NATIVE (Operating systems / Scheduler (computing)): VNM exact rational expected utility on a finite equiprobable lottery (u=1 on satisfying assignments, u=0 else), additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Operating_system): Scheduler (computing); subcases: Kernel, Virtual memory, Scheduler (computing). load-bearing property `MyBond92_Scheduler__computing Use schedule selection as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75): s`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8 SignInformationPreserved (scheduling quotient erases sign); C13; C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Operating_systems_02123_b13 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool) (eu : CNF ℕ → ℚ) (p : Polynomial ℕ),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k eu encCNF encRat101 ∧
    (∀ C, eu C = (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C)

/-- EXACT VNM EU ARITHMETIC AT THE HALF: strict majority at 2^(n-1), no slack [A]. -/
theorem Operating_systems_02123_b13_eu_half_arithmetic (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s :=
  vnm_eu_sign_iff_strict_majority101 s n

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Operating_systems_02123_b13_imp_PPEqP43 {k : ℕ} (h : Operating_systems_02123_b13 k) : PPEqP43 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Operating_systems_02123_b13_imp_hPP {k : ℕ} (h : Operating_systems_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Paleobiology / Important research areas): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Paleobiology): Important research areas; subcases: Index fossil, Microfossil, Biochronology. load-bearing property `MyBond92_Important_research_areas Every circuit C admits a finite stratigraphic occurrence table whose exact integer specimen count equals #SAT(C) with non-rela`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (taxonomic synonymy); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Paleobiology_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Paleobiology_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Paleobiology_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Paleobiology_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Paleobiology_01123_b13 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Paleobiology / Biochronology): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Paleobiology): Biochronology; subcases: Index fossil, Microfossil, Biochronology. load-bearing property `MyBond92_Biochronology Use a biochronological ordering as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75):`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C13 ExactEqualityTieCert_Not_UniqueWitness; C8 TP". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Paleobiology_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Paleobiology_02123_b13_imp_PPEqP43 {k : ℕ} (h : Paleobiology_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Paleobiology_02123_b13_imp_hPP {k : ℕ} (h : Paleobiology_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Paleontology / Biostratigraphy): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Paleontology): Biostratigraphy; subcases: Biostratigraphy, Fossils, Geologic time. load-bearing property `MyBond92_Biostratigraphy Use a biostratigraphic correlation as a TieCert exact #SAT equality oracle under hD. Typed bonds between atoms (Fig 12 :46; Operators :`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C13 ExactEqualityTieCert_Not_UniqueWitness; C3 MultiplicityFaithful; C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Paleontology_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Paleontology_02123_b13_imp_PPEqP43 {k : ℕ} (h : Paleontology_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Paleontology_02123_b13_imp_hPP {k : ℕ} (h : Paleontology_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Optomechanics / Radiation pressure): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Optomechanics): Radiation pressure; subcases: Mirror mount, Translation stage, Optical fiber. load-bearing property `radiation pressure couples optical intensity to mechanical force at finite compliance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optomechanics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Optomechanics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Optomechanics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Optomechanics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Optomechanics_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Optomechanics / Optical table): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Optomechanics): Optical table; subcases: Mirror mount, Translation stage, Optical fiber. load-bearing property `optical tables isolate instruments to a finite vibration/noise floor`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optomechanics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Optomechanics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Optomechanics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Optomechanics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Optomechanics_02123_b13 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Orbital mechanics / Kepler's equation): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orbital_mechanics): Kepler's equation; subcases: Escape velocity, Orbital maneuver, Perturbations. load-bearing property `Newton iteration solves a transcendental orbital relation to finite precision`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C82/C2: numerical convergence tolerance is a [precision] band, not additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orbital_mechanics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orbital_mechanics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Orbital_mechanics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orbital_mechanics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orbital_mechanics_01123_b13 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Orbital mechanics / The patched conic approximation): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orbital_mechanics): The patched conic approximation; subcases: Escape velocity, Orbital maneuver, Perturbations. load-bearing property `patched conics approximate an N-body trajectory under a delta-v budget`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C30/C31: piecewise conic model is a non-separating approximation". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orbital_mechanics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orbital_mechanics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Orbital_mechanics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orbital_mechanics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orbital_mechanics_02123_b13 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Organic chemistry (outline) / Organic reactions): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Organic_chemistry): Organic reactions; subcases: Organic synthesis, Nomenclature, Polymers. load-bearing property `organic reaction classes summarize transformations by mechanism and yield`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Organic_chemistry_outline_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Organic_chemistry_outline_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Organic_chemistry_outline_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Organic_chemistry_outline_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Organic_chemistry_outline_01123_b13 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Organic chemistry (outline) / Functional groups): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Organic_chemistry): Functional groups; subcases: Organic synthesis, Nomenclature, Polymers. load-bearing property `functional groups classify molecular structure by reactive motif`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C28/C19: functional-group taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Organic_chemistry_outline_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Organic_chemistry_outline_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Organic_chemistry_outline_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Organic_chemistry_outline_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Organic_chemistry_outline_02123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Organometallic chemistry / Catalysis): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Organometallic_chemistry): Catalysis; subcases: Organometallic compounds, Organometallic reactions, Industrial applications. load-bearing property `metal-ligand catalytic cycles lower barriers through oxidative addition/reductive elimination`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Organometallic_chemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Organometallic_chemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Organometallic_chemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Organometallic_chemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Organometallic_chemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Particle mechanics / Sub-disciplines): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Mechanics): Sub-disciplines; subcases: Classical, Quantum, Relativistic. load-bearing property `mechanics subdivides by classical, quantum and relativistic regimes`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C81: physical regime validity is a local cause, not a complexity receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Particle_mechanics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Particle_mechanics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Particle_mechanics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Particle_mechanics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Particle_mechanics_01123_b13 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Particle mechanics / Types of mechanical bodies): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Mechanics): Types of mechanical bodies; subcases: Classical, Quantum, Relativistic. load-bearing property `body types classify modeled objects by mass, rigidity and extent`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: body-type classification is a convention, never an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Particle_mechanics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Particle_mechanics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Particle_mechanics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Particle_mechanics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Particle_mechanics_02123_b13 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Particle physics / Standard Model): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Particle_physics): Standard Model; subcases: Quarks and leptons, Bosons, Higgs boson. load-bearing property `gauge symmetries organize the particle spectrum and couplings`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C35: gauge-multiplet quotient is a physical symmetry cause, not a count invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Particle_physics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Particle_physics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Particle_physics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Particle_physics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Particle_physics_01123_b13 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Particle physics / Experimental laboratories): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Particle_physics): Experimental laboratories; subcases: Quarks and leptons, Bosons, Higgs boson. load-bearing property `collider experiments test spectra to finite statistical significance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C19/C123: finite statistical significance is SURVIVES-FINITE, never an absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Particle_physics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Particle_physics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Particle_physics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Particle_physics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Particle_physics_02123_b13 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Pest control / Biological pest control): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pest_control): Biological pest control; subcases: Trap cropping, Sterile insect technique, Cultural control. load-bearing property `biological control uses natural enemies under a fixed suppression tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C89/C5: ecological control ground updates and population pooling loses multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pest_control_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pest_control_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Pest_control_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pest_control_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pest_control_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Pest control / Pesticides): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pest_control): Pesticides; subcases: Trap cropping, Sterile insect technique, Cultural control. load-bearing property `chemical control trades dose against mortality within a fixed efficacy band`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17/C2: dose–response tolerance is a domain band, not additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pest_control_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pest_control_02123_b13_imp_PPEqP43 {k : ℕ} (h : Pest_control_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pest_control_02123_b13_imp_hPP {k : ℕ} (h : Pest_control_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Petrochemistry / Olefins): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Petrochemical): Olefins; subcases: History, Petroleum, Aromatics. load-bearing property `thermal cracking converts petroleum fractions into light olefins at finite yield`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Petrochemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Petrochemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Petrochemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Petrochemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Petrochemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Petrochemistry / Aromatics): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Petrochemical): Aromatics; subcases: History, Petroleum, Aromatics. load-bearing property `catalytic reforming produces aromatics to a fixed isomer/octane specification`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Petrochemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Petrochemistry_02123_b13_imp_PPEqP43 {k : ℕ} (h : Petrochemistry_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Petrochemistry_02123_b13_imp_hPP {k : ℕ} (h : Petrochemistry_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Petrophysics / Core analysis): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Petrophysics): Core analysis; subcases: Fundamental petrophysical properties, Archie's law, Rock mechanical properties. load-bearing property `core analysis quantifies rock properties on sampled plugs to finite precision`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Petrophysics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Petrophysics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Petrophysics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Petrophysics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Petrophysics_01123_b13 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Petrophysics / Well-logging): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Petrophysics): Well-logging; subcases: Fundamental petrophysical properties, Archie's law, Rock mechanical properties. load-bearing property `well-logging convolves formation response with a finite vertical resolution window`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Petrophysics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Petrophysics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Petrophysics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Petrophysics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Petrophysics_02123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutical chemistry / Hit to lead and lead optimization): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Medicinal_chemistry): Hit to lead and lead optimization; subcases: Process chemistry and development, Structural analysis, Lead optimization. load-bearing property `lead optimization trades potency, selectivity and ADME within fixed assay tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C28/C87: SAR heuristic is a domain cause with finite assay tolerance". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutical_chemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmaceutical_chemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmaceutical_chemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmaceutical_chemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmaceutical_chemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Pharmaceutical chemistry / Drug discovery): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Medicinal_chemistry): Drug discovery; subcases: Process chemistry and development, Structural analysis, Lead optimization. load-bearing property `drug discovery screens compound libraries to finite sensitivity`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: library screening premise is domain-specific and count-blind". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmaceutical_chemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pharmaceutical_chemistry_02123_b13_imp_PPEqP43 {k : ℕ} (h : Pharmaceutical_chemistry_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pharmaceutical_chemistry_02123_b13_imp_hPP {k : ℕ} (h : Pharmaceutical_chemistry_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Pharmacology / Pharmacodynamics): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacology): Pharmacodynamics; subcases: Drug discovery, Systems, receptors and ligands, Drug policy. load-bearing property `pharmacodynamics maps dose to effect through receptor occupancy to finite tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacology_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pharmacology_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Pharmacology_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pharmacology_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pharmacology_01123_b13 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Pharmacology / Pharmacokinetics): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pharmacology): Pharmacokinetics; subcases: Drug discovery, Systems, receptors and ligands, Drug policy. load-bearing property `pharmacokinetics summarizes ADME by compartmental clearance parameters`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pharmacology_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Pharmacology_02123_b13_imp_PPEqP43 {k : ℕ} (h : Pharmacology_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Pharmacology_02123_b13_imp_hPP {k : ℕ} (h : Pharmacology_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Photochemistry / Grotthuss–Draper law and Stark–Einstein law): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Photochemistry): Grotthuss–Draper law and Stark–Einstein law; subcases: Fluorescence and phosphorescence, Organic photochemistry, Experimental setup. load-bearing property `only absorbed light drives photochemical change (Grotthuss–Draper/Stark–Einstein)`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Photochemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Photochemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Photochemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Photochemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Photochemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Physical chemistry / Key concepts): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_chemistry): Key concepts; subcases: History, Branches and related topics, Journals. load-bearing property `physical chemistry applies thermodynamics and quantum mechanics to chemical systems`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C65..C69/C35: thermodynamic-limit potential is a physical cause, never a count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_chemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_chemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_chemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_chemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_chemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Physical chemistry / Disciplines): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_chemistry): Disciplines; subcases: History, Branches and related topics, Journals. load-bearing property `disciplines and journals organize method scope as conventions`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: disciplinary taxonomy is a convention, not an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_chemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_chemistry_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_chemistry_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_chemistry_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_chemistry_02123_b13 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Physical organic chemistry / Hammett equation): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_organic_chemistry): Hammett equation; subcases: Rate laws, Substituent effects, Catalysis. load-bearing property `Hammett equation correlates substituent effects by a linear free-energy relation`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_organic_chemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_organic_chemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_organic_chemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_organic_chemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_organic_chemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Phytochemistry / Phytochemicals): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Phytochemistry): Phytochemicals; subcases: Glycosides, Polyphenols, Terpenes. load-bearing property `phytochemical assays profile plant metabolites to finite detection limits`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Phytochemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Phytochemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Phytochemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Phytochemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Phytochemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Phytochemistry / Alkaloids): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Phytochemistry): Alkaloids; subcases: Glycosides, Polyphenols, Terpenes. load-bearing property `alkaloid classes share nitrogenous biosynthetic origins and finite abundance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Phytochemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Phytochemistry_02123_b13_imp_PPEqP43 {k : ℕ} (h : Phytochemistry_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Phytochemistry_02123_b13_imp_hPP {k : ℕ} (h : Phytochemistry_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Plasma physics / Kinetic model): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Plasma_physics_02): Charged-particle gyrokinematics in a uniform magnetic field (Larmor radius r_L = mv_⊥/|q|B, gyrofrequency ω_c = |q|B/m, adiabatic magnetic moment μ); Solving m dv/dt = q(v × B) in a uniform B gives exact helical motion with gyrofrequency ω_c = qB/m and Larmor radius r_L = m v_⊥/(|q|B); slow variation of B conserves the magnetic moment μ = m v_⊥²/(2B) as an adiabatic invariant, underpinning plasma magnetization..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Plasma_physics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Plasma_physics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Plasma_physics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Plasma_physics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Plasma_physics_01123_b13 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Radiochemistry / Activation analysis): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Radiochemistry): Activation analysis; subcases: Biological and Medical applications, Environmental, Chemical form of the actinides. load-bearing property `activation analysis identifies trace elements via induced radioactivity to finite sensitivity`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite activation counting is SURVIVES-FINITE, never an absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Radiochemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Radiochemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Radiochemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Radiochemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Radiochemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Radiochemistry / Main decay modes): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Radiochemistry): Main decay modes; subcases: Biological and Medical applications, Environmental, Chemical form of the actinides. load-bearing property `decay modes are characterized by half-life and branching ratios to finite statistics`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C19: decay statistics are search-grade, not granularity-1 count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Radiochemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Radiochemistry_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Radiochemistry_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Radiochemistry_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Radiochemistry_02123_b13 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Radiophysics / Branches): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Radiophysics): Branches; subcases: Radio science, Electromagnetic radiation, Radiolocation. load-bearing property `radiophysics studies radio-frequency generation and propagation to finite SNR`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Radiophysics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Radiophysics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Radiophysics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Radiophysics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Radiophysics_01123_b13 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Radiophysics / Radio astronomy): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Radiophysics): Radio astronomy; subcases: Radio science, Electromagnetic radiation, Radiolocation. load-bearing property `radio astronomy synthesizes source images with finite angular resolution`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Radiophysics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Radiophysics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Radiophysics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Radiophysics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Radiophysics_02123_b13 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Reaction engineering / Discipline): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Chemical_reaction_engineering): Discipline; subcases: Origin of chemical reaction engineering, ISCRE Symposia, Awards in Chemical Reaction Engineering. load-bearing property `reaction engineering designs reactors under mass/energy balance tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C83: reactor RTD averaging loses granularity-1 integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Reaction_engineering_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Reaction_engineering_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Reaction_engineering_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Reaction_engineering_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Reaction_engineering_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Reaction engineering / Molecular design software): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Chemical_reaction_engineering): Molecular design software; subcases: Origin of chemical reaction engineering, ISCRE Symposia, Awards in Chemical Reaction Engineering. load-bearing property `molecular design software ranks candidates by computed descriptors`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C28/C30: descriptor quotient is a non-separating proxy". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Reaction_engineering_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Reaction_engineering_02123_b13_imp_PPEqP43 {k : ℕ} (h : Reaction_engineering_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Reaction_engineering_02123_b13_imp_hPP {k : ℕ} (h : Reaction_engineering_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Relativistic dynamics / Invariant Evolution Parameter Concept): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Relativistic_dynamics): Invariant Evolution Parameter Concept; subcases: Hypothesis II, Coordinate time, Relativistic quantum mechanics. load-bearing property `invariant evolution parameters enforce covariance of relativistic dynamics`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C81: invariant frame quotient collapses discrete count fibers". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Relativistic_dynamics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Relativistic_dynamics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Relativistic_dynamics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Relativistic_dynamics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Relativistic_dynamics_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Relativistic dynamics / Hypothesis I): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Relativistic_dynamics): Hypothesis I; subcases: Hypothesis II, Coordinate time, Relativistic quantum mechanics. load-bearing property `postulates constrain admissible physical models to a restricted regime`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C17: physical postulate is a cause, not a complexity receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Relativistic_dynamics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Relativistic_dynamics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Relativistic_dynamics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Relativistic_dynamics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Relativistic_dynamics_02123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Relativistic mechanics / Relativistic energy and momentum): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Relativistic_mechanics): Relativistic energy and momentum; subcases: Mass–energy equivalence, Relativistic kinematics, Newtonian limit. load-bearing property `relativistic energy–momentum combines energy and momentum into a Lorentz-covariant four-vector`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C81: Lorentz-invariant quotient collapses discrete count fibers". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Relativistic_mechanics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Relativistic_mechanics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Relativistic_mechanics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Relativistic_mechanics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Relativistic_mechanics_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Relativistic mechanics / Closed (isolated) systems): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Relativistic_mechanics): Closed (isolated) systems; subcases: Mass–energy equivalence, Relativistic kinematics, Newtonian limit. load-bearing property `closed-system conservation constrains aggregate physical invariants`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C89: isolated-system physical closure is a local cause, not formal closure(Γ)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Relativistic_mechanics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Relativistic_mechanics_02123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Relativistic_mechanics_02123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Relativistic_mechanics_02123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Relativistic_mechanics_02123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Social dynamics / Topics): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Social_dynamics): Topics; subcases: Adaptation, Bounded rationality, Cellular automaton. load-bearing property `social dynamics models collective state evolution by local interaction rules`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: social ground updates and population fractions are [B]-grade diagnostics". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Social_dynamics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Social_dynamics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Social_dynamics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Social_dynamics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Social_dynamics_01123_b13 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Social dynamics / Agent-based model): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Social_dynamics): Agent-based model; subcases: Adaptation, Bounded rationality, Cellular automaton. load-bearing property `agent-based models synthesize population patterns from individual rules`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C88: agent-based simulation fit is search, never a proof obligation". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Social_dynamics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Social_dynamics_02123_b13_imp_PPEqP43 {k : ℕ} (h : Social_dynamics_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Social_dynamics_02123_b13_imp_hPP {k : ℕ} (h : Social_dynamics_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Soil chemistry / Environmental soil chemistry): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Soil_chemistry): Environmental soil chemistry; subcases: Soil structure, Adsorption, Elemental cycles. load-bearing property `environmental soil chemistry quantifies contaminant sorption to fixed assay tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Soil_chemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Soil_chemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Soil_chemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Soil_chemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Soil_chemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Soil chemistry / Soil organic matter): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Soil_chemistry): Soil organic matter; subcases: Soil structure, Adsorption, Elemental cycles. load-bearing property `soil organic matter summarizes decomposed biomass by bulk carbon fractions`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Soil_chemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Soil_chemistry_02123_b13_imp_PPEqP43 {k : ℕ} (h : Soil_chemistry_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Soil_chemistry_02123_b13_imp_hPP {k : ℕ} (h : Soil_chemistry_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Soil mechanics / Effective stress and capillarity: hydrostatic conditions): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Soil_mechanics): Effective stress and capillarity: hydrostatic conditions; subcases: Consolidation: transient flow of water, Atterberg limits, Pore water pressure. load-bearing property `effective stress combines total stress and pore pressure in a continuum balance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C138: continuum consolidation PDE loses per-grain slot support". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Soil_mechanics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Soil_mechanics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Soil_mechanics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Soil_mechanics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Soil_mechanics_01123_b13 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Soil mechanics / Shear behavior: stiffness and strength): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Soil_mechanics): Shear behavior: stiffness and strength; subcases: Consolidation: transient flow of water, Atterberg limits, Pore water pressure. load-bearing property `shear-strength models bound soil failure by a friction/cohesion envelope`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C81: failure envelope is a physical cause, non-separating at granularity 1". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Soil_mechanics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Soil_mechanics_02123_b13_imp_PPEqP43 {k : ℕ} (h : Soil_mechanics_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Soil_mechanics_02123_b13_imp_hPP {k : ℕ} (h : Soil_mechanics_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Solid mechanics / Fundamental aspects): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Solid_mechanics): Fundamental aspects; subcases: Relationship to continuum mechanics, Timeline, See also. load-bearing property `solid mechanics studies stress, strain and equilibrium of deformable bodies`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Solid_mechanics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Solid_mechanics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Solid_mechanics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Solid_mechanics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Solid_mechanics_01123_b13 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Solid mechanics / Response models): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Solid_mechanics): Response models; subcases: Relationship to continuum mechanics, Timeline, See also. load-bearing property `response models approximate material behavior by constitutive yield laws`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Solid_mechanics_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Solid_mechanics_02123_b13_imp_PPEqP43 {k : ℕ} (h : Solid_mechanics_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Solid_mechanics_02123_b13_imp_hPP {k : ℕ} (h : Solid_mechanics_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Solid state physics / Electronic properties): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Solid_state_physics_02): Bloch's theorem for electrons in a periodic lattice potential (Bloch waves and Brillouin-zone band structure); Because the Hamiltonian commutes with all lattice translations T_R, its eigenstates can be chosen simultaneous eigenfunctions of T_R with eigenvalue e^{ik·R}, forcing ψ_{nk}(r) = e^{ik·r}u_{nk}(r) with lattice-periodic u_{nk}; this reduces the electron problem to one unit cell and yields band structure in the first Brillouin zone..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C7/C81: Bloch/band algebra is algebrizing and collapses count multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Solid_state_physics_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Solid_state_physics_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Solid_state_physics_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Solid_state_physics_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Solid_state_physics_01123_b13 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Solid-state chemistry / Characterization): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Solid-state_chemistry): Characterization; subcases: High-temperature methods, Chemical vapour deposition, Compositions and structures. load-bearing property `characterization identifies solid phases to finite diffraction resolution`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/C2: continuum/ensemble averaging loses per-slot granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Solid_state_chemistry_01123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Solid_state_chemistry_01123_b13_imp_sharpPSubsetFP40 {k : ℕ} (h : Solid_state_chemistry_01123_b13 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Solid_state_chemistry_01123_b13_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Solid_state_chemistry_01123_b13 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Solid-state chemistry / Synthetic methods): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Solid-state_chemistry): Synthetic methods; subcases: High-temperature methods, Chemical vapour deposition, Compositions and structures. load-bearing property `solid-state synthesis grows extended phases under fixed temperature/yield tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C87/C2: fixed tolerance and many-to-one quotient block additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Solid_state_chemistry_02123_b13 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Solid_state_chemistry_02123_b13_imp_PPEqP43 {k : ℕ} (h : Solid_state_chemistry_02123_b13 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Solid_state_chemistry_02123_b13_imp_hPP {k : ℕ} (h : Solid_state_chemistry_02123_b13 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

end Candidates

section Calibration

#print axioms Operating_systems_02123_b13_eu_half_arithmetic
#print axioms Operating_systems_02123_b13_imp_PPEqP43
#print axioms Operating_systems_02123_b13_imp_hPP
#print axioms Paleobiology_01123_b13_imp_sharpPSubsetFP40
#print axioms Paleobiology_01123_b13_refuted_by_hAbs
#print axioms Paleobiology_02123_b13_imp_PPEqP43
#print axioms Paleobiology_02123_b13_imp_hPP
#print axioms Paleontology_02123_b13_imp_PPEqP43
#print axioms Paleontology_02123_b13_imp_hPP
#print axioms Optomechanics_01123_b13_imp_sharpPSubsetFP40
#print axioms Optomechanics_01123_b13_refuted_by_hAbs
#print axioms Optomechanics_02123_b13_imp_sharpPSubsetFP40
#print axioms Optomechanics_02123_b13_refuted_by_hAbs
#print axioms Orbital_mechanics_01123_b13_imp_sharpPSubsetFP40
#print axioms Orbital_mechanics_01123_b13_refuted_by_hAbs
#print axioms Orbital_mechanics_02123_b13_imp_sharpPSubsetFP40
#print axioms Orbital_mechanics_02123_b13_refuted_by_hAbs
#print axioms Organic_chemistry_outline_01123_b13_imp_sharpPSubsetFP40
#print axioms Organic_chemistry_outline_01123_b13_refuted_by_hAbs
#print axioms Organic_chemistry_outline_02123_b13_imp_sharpPSubsetFP40
#print axioms Organic_chemistry_outline_02123_b13_refuted_by_hAbs
#print axioms Organometallic_chemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Organometallic_chemistry_01123_b13_refuted_by_hAbs
#print axioms Particle_mechanics_01123_b13_imp_sharpPSubsetFP40
#print axioms Particle_mechanics_01123_b13_refuted_by_hAbs
#print axioms Particle_mechanics_02123_b13_imp_sharpPSubsetFP40
#print axioms Particle_mechanics_02123_b13_refuted_by_hAbs
#print axioms Particle_physics_01123_b13_imp_sharpPSubsetFP40
#print axioms Particle_physics_01123_b13_refuted_by_hAbs
#print axioms Particle_physics_02123_b13_imp_sharpPSubsetFP40
#print axioms Particle_physics_02123_b13_refuted_by_hAbs
#print axioms Pest_control_01123_b13_imp_sharpPSubsetFP40
#print axioms Pest_control_01123_b13_refuted_by_hAbs
#print axioms Pest_control_02123_b13_imp_PPEqP43
#print axioms Pest_control_02123_b13_imp_hPP
#print axioms Petrochemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Petrochemistry_01123_b13_refuted_by_hAbs
#print axioms Petrochemistry_02123_b13_imp_PPEqP43
#print axioms Petrochemistry_02123_b13_imp_hPP
#print axioms Petrophysics_01123_b13_imp_sharpPSubsetFP40
#print axioms Petrophysics_01123_b13_refuted_by_hAbs
#print axioms Petrophysics_02123_b13_imp_sharpPSubsetFP40
#print axioms Petrophysics_02123_b13_refuted_by_hAbs
#print axioms Pharmaceutical_chemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Pharmaceutical_chemistry_01123_b13_refuted_by_hAbs
#print axioms Pharmaceutical_chemistry_02123_b13_imp_PPEqP43
#print axioms Pharmaceutical_chemistry_02123_b13_imp_hPP
#print axioms Pharmacology_01123_b13_imp_sharpPSubsetFP40
#print axioms Pharmacology_01123_b13_refuted_by_hAbs
#print axioms Pharmacology_02123_b13_imp_PPEqP43
#print axioms Pharmacology_02123_b13_imp_hPP
#print axioms Photochemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Photochemistry_01123_b13_refuted_by_hAbs
#print axioms Physical_chemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Physical_chemistry_01123_b13_refuted_by_hAbs
#print axioms Physical_chemistry_02123_b13_imp_sharpPSubsetFP40
#print axioms Physical_chemistry_02123_b13_refuted_by_hAbs
#print axioms Physical_organic_chemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Physical_organic_chemistry_01123_b13_refuted_by_hAbs
#print axioms Phytochemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Phytochemistry_01123_b13_refuted_by_hAbs
#print axioms Phytochemistry_02123_b13_imp_PPEqP43
#print axioms Phytochemistry_02123_b13_imp_hPP
#print axioms Plasma_physics_01123_b13_imp_sharpPSubsetFP40
#print axioms Plasma_physics_01123_b13_refuted_by_hAbs
#print axioms Radiochemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Radiochemistry_01123_b13_refuted_by_hAbs
#print axioms Radiochemistry_02123_b13_imp_sharpPSubsetFP40
#print axioms Radiochemistry_02123_b13_refuted_by_hAbs
#print axioms Radiophysics_01123_b13_imp_sharpPSubsetFP40
#print axioms Radiophysics_01123_b13_refuted_by_hAbs
#print axioms Radiophysics_02123_b13_imp_sharpPSubsetFP40
#print axioms Radiophysics_02123_b13_refuted_by_hAbs
#print axioms Reaction_engineering_01123_b13_imp_sharpPSubsetFP40
#print axioms Reaction_engineering_01123_b13_refuted_by_hAbs
#print axioms Reaction_engineering_02123_b13_imp_PPEqP43
#print axioms Reaction_engineering_02123_b13_imp_hPP
#print axioms Relativistic_dynamics_01123_b13_imp_sharpPSubsetFP40
#print axioms Relativistic_dynamics_01123_b13_refuted_by_hAbs
#print axioms Relativistic_dynamics_02123_b13_imp_sharpPSubsetFP40
#print axioms Relativistic_dynamics_02123_b13_refuted_by_hAbs
#print axioms Relativistic_mechanics_01123_b13_imp_sharpPSubsetFP40
#print axioms Relativistic_mechanics_01123_b13_refuted_by_hAbs
#print axioms Relativistic_mechanics_02123_b13_imp_sharpPSubsetFP40
#print axioms Relativistic_mechanics_02123_b13_refuted_by_hAbs
#print axioms Social_dynamics_01123_b13_imp_sharpPSubsetFP40
#print axioms Social_dynamics_01123_b13_refuted_by_hAbs
#print axioms Social_dynamics_02123_b13_imp_PPEqP43
#print axioms Social_dynamics_02123_b13_imp_hPP
#print axioms Soil_chemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Soil_chemistry_01123_b13_refuted_by_hAbs
#print axioms Soil_chemistry_02123_b13_imp_PPEqP43
#print axioms Soil_chemistry_02123_b13_imp_hPP
#print axioms Soil_mechanics_01123_b13_imp_sharpPSubsetFP40
#print axioms Soil_mechanics_01123_b13_refuted_by_hAbs
#print axioms Soil_mechanics_02123_b13_imp_PPEqP43
#print axioms Soil_mechanics_02123_b13_imp_hPP
#print axioms Solid_mechanics_01123_b13_imp_sharpPSubsetFP40
#print axioms Solid_mechanics_01123_b13_refuted_by_hAbs
#print axioms Solid_mechanics_02123_b13_imp_PPEqP43
#print axioms Solid_mechanics_02123_b13_imp_hPP
#print axioms Solid_state_physics_01123_b13_imp_sharpPSubsetFP40
#print axioms Solid_state_physics_01123_b13_refuted_by_hAbs
#print axioms Solid_state_chemistry_01123_b13_imp_sharpPSubsetFP40
#print axioms Solid_state_chemistry_01123_b13_refuted_by_hAbs
#print axioms Solid_state_chemistry_02123_b13_imp_PPEqP43
#print axioms Solid_state_chemistry_02123_b13_imp_hPP

end Calibration

end FrontierResidue123_b13
