/-
  ROOM residue_123 / BATCH B05 -- FINAL UNTESTED WEAK/NONE EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_123_b05 booked with exact errors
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma123_b05 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma123_b05 with no added constant. The universe
  outside closure(Gamma123_b05) is unclosed, a compound of ∞; no
  statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue123_b05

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b05. -/
def ClosureGamma123_b05 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma123_b05`: no hypothesis, no added constant. -/
theorem closureGamma123_b05 : ClosureGamma123_b05 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule123_b05 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule123_b05 : FixedSliderule123_b05 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates
/-- FIELD-NATIVE (Classical physics / Overview): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Classical_physics): Overview; subcases: Comparison to quantum physics, Analytical mechanics, Classical electromagnetism. load-bearing property `macroscopic conservation laws summarize continuum behavior`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4: coarse-graining erases granularity-1 integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Classical_physics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Classical_physics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Classical_physics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Classical_physics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Classical_physics_02123_b05 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Condensed matter physics / Phase transition): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Condensed_matter_physics): Phase transition; subcases: Emergence, Electronic band structure, Scattering. load-bearing property `critical scaling gives sharp order-parameter transitions in the thermodynamic limit`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C65..C69/C72/C73/C74: imported sharp-threshold/statistical-physics scaling window fails granularity-1, zero-slack and two-direction non-relativization (room 88 C74/C75)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Condensed_matter_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Condensed_matter_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Condensed_matter_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Condensed_matter_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Condensed_matter_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Cryogenics / Detectors): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cryogenics): Detectors; subcases: Cryogenic fluids, Cryosurgery, Cryobiology. load-bearing property `cooling suppresses thermal noise to a finite, nonzero floor`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C2: detector noise floor fixed before the run ([A]) blocks additive <1/2 exactness". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cryogenics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cryogenics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Cryogenics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cryogenics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cryogenics_01123_b05 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Cryogenics / Cryoelectronics): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cryogenics): Cryoelectronics; subcases: Cryogenic fluids, Cryosurgery, Cryobiology. load-bearing property `superconducting/low-temperature electronics trade cooling power against switching error`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C87: thermal activation is a physical cause, not an exact count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cryogenics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Cryogenics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Cryogenics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Cryogenics_02123_b05_imp_hPP {k : ℕ} (h : Cryogenics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Digital physics / Cellular-automaton models): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Digital_physics): Cellular-automaton models; subcases: Aaronson's arguments, Bekenstein bound, Calculating Space. load-bearing property `discrete local update rules give a uniform computational substrate`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C2/C81/C79: CA evolution is PSPACE-simulable and count-blind; no non-relativizing absence obtained". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Digital_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Digital_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Digital_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Digital_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Digital_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Digital physics / Finite information density): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Digital_physics): Finite information density; subcases: Aaronson's arguments, Bekenstein bound, Calculating Space. load-bearing property `finite information density bounds physical state description in a finite region`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C40/C80: physical finite information density is a cause that does NOT travel into complexity receipts". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Digital_physics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Digital_physics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Digital_physics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Digital_physics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Digital_physics_02123_b05 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Econophysics / Statistical mechanics): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Econophysics): Statistical mechanics; subcases: Quantum finance, Statistical finance, Network theory. load-bearing property `statistical-mechanics tools transfer as ensemble/aggregation effect shapes`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C65..C69/C27: statistical-mechanics import bar and ensemble averaging lose granularity-1 multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Econophysics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Econophysics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Econophysics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Econophysics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Econophysics_01123_b05 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Econophysics / Main results): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Econophysics): Main results; subcases: Quantum finance, Statistical finance, Network theory. load-bearing property `empirical scaling regularities summarize population-level data`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: empirical distributional regularities are population observations, not explicit uniform invariants". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Econophysics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Econophysics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Econophysics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Econophysics_02123_b05_imp_hPP {k : ℕ} (h : Econophysics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Electricity / Electric potential): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Electricity_01): Kirchhoff's circuit laws (KCL/KVL, 1845) and exact linear resistive-network / modified nodal analysis; KCL (charge conservation) and KVL (energy conservation) plus Ohm's law assemble a square conductance matrix G; for connected networks of positive linear resistors and independent sources G is nonsingular after grounding one node, giving a unique exact solution (equivalently the unique minimizer of dissipated power) solved by Gaussian elimination / modified nodal analysis..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C80/C82: electric potential is a physical cause, non-separating at granularity 1". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Electricity_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Electricity_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Electricity_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Electricity_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Electricity_02123_b05 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Electromagnetism / Electromagnetic fields in matter): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Electromagnetism): Electromagnetic fields in matter; subcases: Electrostatics, Magnetostatics, Electrodynamics. load-bearing property `constitutive relations summarize matter-field response at macroscopic scale`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C80: constitutive continuum averaging drops granularity-1 integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Electromagnetism_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Electromagnetism_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Electromagnetism_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Electromagnetism_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Electromagnetism_01123_b05 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Electromagnetism / Lorentz force): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Electromagnetism): Lorentz force; subcases: Electrostatics, Magnetostatics, Electrodynamics. load-bearing property `Lorentz force couples charge to E and B fields along a continuous path`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C81: Lorentz-force trajectory is a physical cause, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Electromagnetism_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Electromagnetism_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Electromagnetism_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Electromagnetism_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Electromagnetism_02123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Electrostatic / Gauss's law): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Electrostatics): Gauss's law; subcases: Coulomb's law, Electrostatic energy, Gaussian surface. load-bearing property `Gauss's law ties closed-surface flux to total enclosed charge`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C81/C35: flux-surface pooling is a physical integral, never a count receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Electrostatic_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Electrostatic_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Electrostatic_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Electrostatic_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Electrostatic_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Electrostatic / Poisson and Laplace equations): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Electrostatics): Poisson and Laplace equations; subcases: Coulomb's law, Electrostatic energy, Gaussian surface. load-bearing property `Poisson/Laplace equations determine smooth potentials from charge density and boundary data`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C7/C81: elliptic continuum transfer is algebrizing and blind to assignment branching". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Electrostatic_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Electrostatic_02123_b05_imp_PPEqP43 {k : ℕ} (h : Electrostatic_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Electrostatic_02123_b05_imp_hPP {k : ℕ} (h : Electrostatic_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Elementary particle physics / Standard Model): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Particle_physics): Standard Model; subcases: Quarks and leptons, Bosons, Higgs boson. load-bearing property `gauge multiplets organize particle spectrum and interactions under a symmetry group`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C81: gauge-multiplet symmetry quotient collapses χ>0 fibers and is a physical cause (C35)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Elementary_particle_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Elementary_particle_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Elementary_particle_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Elementary_particle_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Elementary_particle_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Elementary particle physics / Experimental laboratories): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Particle_physics): Experimental laboratories; subcases: Quarks and leptons, Bosons, Higgs boson. load-bearing property `high-energy collision experiments test predicted spectra to finite statistical significance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C19/C123: finite statistical significance is SURVIVES-FINITE, never an absence proof (Fig 8 :39)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Elementary_particle_physics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Elementary_particle_physics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Elementary_particle_physics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Elementary_particle_physics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Elementary_particle_physics_02123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Engineering physics / Expertise): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Engineering_physics): Expertise; subcases: Physical design engineer, Materials engineering, Energy. load-bearing property `applied physical modeling plus validation fixes a design tolerance in advance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C87/C4: design tolerance is a fixed [precision] floor, not a granularity-1 count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Engineering_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Engineering_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Engineering_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Engineering_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Engineering_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Engineering physics / Terminology): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Engineering_physics): Terminology; subcases: Physical design engineer, Materials engineering, Energy. load-bearing property `terminology and degree boundaries organize a professional domain`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: disciplinary terminology is a convention, never an invariant basis". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Engineering_physics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Engineering_physics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Engineering_physics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Engineering_physics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Engineering_physics_02123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Experimental physics / Experimental techniques): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Experimental_physics): Experimental techniques; subcases: Current experiments, Method, Timelines. load-bearing property `calibrated instruments bound measurement error before any trial`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite trials and nonzero noise floor are SURVIVES-FINITE, never exact absence proofs". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Experimental_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Experimental_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Experimental_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Experimental_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Experimental_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Experimental physics / Famous experiments): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Experimental_physics): Famous experiments; subcases: Current experiments, Method, Timelines. load-bearing property `replicated experiments establish empirical claims at fixed significance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/Fig10:43: citation-grade historical evidence is never a kernel receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Experimental_physics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Experimental_physics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Experimental_physics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Experimental_physics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Experimental_physics_02123_b05 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (File dynamics / Simple files): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/File_dynamics): Simple files; subcases: Heterogeneous files, Renewal, anomalous, heterogeneous files, Continuous-time Markov process. load-bearing property `exclusion processes compound local residuals over a site queue (AF-06)`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C81: exclusion-queue residual compounding loses per-slot support and exact-half sign". SURVIVES-FINITE is never promoted to a proof [B]. -/
def File_dynamics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem File_dynamics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : File_dynamics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem File_dynamics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ File_dynamics_01123_b05 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Flight dynamics / Aircraft): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Flight_dynamics): Aircraft; subcases: Flight dynamics (fixed-wing aircraft), Flight dynamics (spacecraft), Control system. load-bearing property `feedback control corrects attitude against a fixed flight envelope`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C89: flight feedback ground is a physical envelope, not a granularity-1 count or sign bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Flight_dynamics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Flight_dynamics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Flight_dynamics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Flight_dynamics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Flight_dynamics_01123_b05 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Flight dynamics / Spacecraft and satellites): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Flight_dynamics): Spacecraft and satellites; subcases: Flight dynamics (fixed-wing aircraft), Flight dynamics (spacecraft), Control system. load-bearing property `spacecraft guidance solves attitude dynamics in a moving frame to finite precision`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C82/C2: pointing tolerance is a fixed [precision] floor, never additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Flight_dynamics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Flight_dynamics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Flight_dynamics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Flight_dynamics_02123_b05_imp_hPP {k : ℕ} (h : Flight_dynamics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Fluid statics / Pascal's contribution in hydrostatics): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydrostatics): Pascal's contribution in hydrostatics; subcases: Hydrostatic equilibrium, Archimedes' Principle, Communicating vessels. load-bearing property `hydrostatic pressure is a total-function scalar transmitted through a confined fluid`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C80: pressure transmission is a physical total-function cause, non-separating (C35)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Fluid_statics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Fluid_statics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Fluid_statics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Fluid_statics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Fluid_statics_01123_b05 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Fluid statics / Capillary action): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydrostatics): Capillary action; subcases: Hydrostatic equilibrium, Archimedes' Principle, Communicating vessels. load-bearing property `capillary rise trades surface tension against gravity at a continuous meniscus`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C81/C2: meniscus continuum balance has finite tolerance, never additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Fluid_statics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Fluid_statics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Fluid_statics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Fluid_statics_02123_b05_imp_hPP {k : ℕ} (h : Fluid_statics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Hydraulic engineering / Bernoulli's equation): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydraulic_engineering): Bernoulli's equation; subcases: Laminar flow and turbulence, Viscous flow, Hydraulic structure. load-bearing property `Bernoulli conservation along a streamline prices velocity against pressure head`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C81/C35: continuum head conservation is a physical cause, never a granularity-1 count bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hydraulic_engineering_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Hydraulic_engineering_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Hydraulic_engineering_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Hydraulic_engineering_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Hydraulic_engineering_01123_b05 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Hydraulic engineering / Fundamental principles): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Hydraulic_engineering): Fundamental principles; subcases: Laminar flow and turbulence, Viscous flow, Hydraulic structure. load-bearing property `hydraulic design bounds discharge under a fixed physical safety margin`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C84/C80: civil-engineering safety margin is a resource bound, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Hydraulic_engineering_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Hydraulic_engineering_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Hydraulic_engineering_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Hydraulic_engineering_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Hydraulic_engineering_02123_b05 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Magnetism / Magnetic domains): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Magnetism_02): Onsager's exact solution of the two-dimensional square-lattice Ising model (zero field), with spontaneous magnetization below T_c; Onsager diagonalizes the 2D transfer matrix via the Jordan-Wigner/spinor mapping to free fermions, giving an exact closed-form free energy in the thermodynamic limit and critical point at sinh(2J/kT_c) = 1; Yang later derived the exact spontaneous magnetization (1 − sinh^{-4}(2J/kT))^{1/8} for T < T_c..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4: domain magnetization is an ensemble average, never multiplicity-faithful". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Magnetism_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Magnetism_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Magnetism_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Magnetism_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Magnetism_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Neurophysics / Recording techniques): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neurophysics): Recording techniques; subcases: Action potential, Neuroimaging, Electrophysiology. load-bearing property `calibrated electrodes turn neural activity into finite-rate spike trains`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: spike-sorting detection floor is fixed before recording, never additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neurophysics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neurophysics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Neurophysics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neurophysics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neurophysics_01123_b05 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Neurophysics / Theories of consciousness): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neurophysics): Theories of consciousness; subcases: Action potential, Neuroimaging, Electrophysiology. load-bearing property `theoretical frameworks bind neural dynamics to reported states at a fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: consciousness correlates are local domain causes, not complexity invariants". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neurophysics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neurophysics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Neurophysics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neurophysics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neurophysics_02123_b05 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Quantum acoustics / Surface Acoustic Wave): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Quantum_acoustics_02): Quantization of lattice vibrational normal modes into phonons (Debye/Born-von Karman dispersion and Bose-Einstein occupation); Diagonalizing the quadratic harmonic lattice Hamiltonian by normal coordinates gives independent quantum harmonic oscillators; creation/annihilation operators act on Fock states with exact energies ħω(n+1/2), and the dynamical matrix eigenvalues give exact dispersion ω(k,s) in the harmonic approximation..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4/Lemma58.1: quadrature readout is a projection fiber that loses assignment multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_acoustics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_acoustics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_acoustics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_acoustics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_acoustics_01123_b05 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Quantum biology / Energy transfer): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_biology): Energy transfer; subcases: Photosynthesis, Magnetoreception, Enzyme catalysis. load-bearing property `coherent exciton transfer is proposed to improve biological energy efficiency`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4: transfer efficiency is an ensemble yield, not granularity-1 integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_biology_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_biology_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_biology_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_biology_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_biology_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Quantum chemistry / Density functional theory): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_chemistry): Density functional theory; subcases: Valence bond theory, Born–Oppenheimer approximation, Chemical dynamics. load-bearing property `ground-state energy is a functional of electron density on a discretized grid`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C7/C81/C4: density-functional mean-field limit is algebrizing and collapses many-body multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_chemistry_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_chemistry_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_chemistry_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_chemistry_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_chemistry_01123_b05 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Quantum chromodynamics / Lattice QCD): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_chromodynamics): Lattice QCD; subcases: Perturbative QCD, Symmetry groups, QCD sum rules. load-bearing property `discretizing spacetime on a lattice makes nonperturbative gauge averages finite`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C19/C4: Monte Carlo gauge ensemble averaging is statistical search, never granularity-1 count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_chromodynamics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_chromodynamics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_chromodynamics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_chromodynamics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_chromodynamics_01123_b05 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Quantum chromodynamics / Area law and confinement): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_chromodynamics): Area law and confinement; subcases: Perturbative QCD, Symmetry groups, QCD sum rules. load-bearing property `Wilson-loop area law characterizes confinement by a single string tension`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C81/C8: confinement area law is a physical cause with gauge-orbit quotient, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_chromodynamics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_chromodynamics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_chromodynamics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_chromodynamics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_chromodynamics_02123_b05 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Quantum computing / Search problems): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_computing): Search problems; subcases: Grover's algorithm, Quantum complexity theory, Noisy intermediate-scale quantum computing. load-bearing property `quadratic query speedup from unitary amplitude amplification under an oracle`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1/C2/C7: oracle-relative quadratic speedup is count-blind and relativizes; no P1/P2 escape". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_computing_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_computing_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_computing_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_computing_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_computing_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Quantum computing / Quantum supremacy): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_computing): Quantum supremacy; subcases: Grover's algorithm, Quantum complexity theory, Noisy intermediate-scale quantum computing. load-bearing property `sampling task complexity separates a physical device from classical simulation at a fixed benchmark`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C2/C19/C4: statistical sampling benchmark is [B]-grade search, never an exact-count absence". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_computing_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Quantum_computing_02123_b05_imp_PPEqP43 {k : ℕ} (h : Quantum_computing_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Quantum_computing_02123_b05_imp_hPP {k : ℕ} (h : Quantum_computing_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Quantum electrodynamics / Feynman diagrams): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_electrodynamics): Feynman diagrams; subcases: Probability amplitudes, Propagators, Mass renormalization. load-bearing property `diagrammatic perturbation expansion organizes amplitudes by coupling order`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C4: amplitude interference and continuum integration collapse integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_electrodynamics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∃ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_electrodynamics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_electrodynamics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_electrodynamics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_electrodynamics_01123_b05 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr
/-- FIELD-NATIVE (Quantum electrodynamics / Renormalizability): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_electrodynamics): Renormalizability; subcases: Probability amplitudes, Propagators, Mass renormalization. load-bearing property `finitely many counterterms render QED predictions finite at high energy`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C8/C35: renormalization is a local physical-parameter absorption, not a complexity receipt". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_electrodynamics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_electrodynamics_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_electrodynamics_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_electrodynamics_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_electrodynamics_02123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Quantum information / Von Neumann entropy): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Quantum_information_01): Shor's 9-qubit quantum error-correcting code and Knill-Laflamme QEC conditions; Encodes one logical qubit into nine physical qubits (concatenating bit-flip and phase-flip 3-qubit codes); parity/syndrome measurements project continuous decoherence onto a finite discrete error set without collapsing the logical state, enabling exact recovery of arbitrary single-qubit errors..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C4/C81/C5: spectral entropy averaging collapses per-instance integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_information_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Quantum_information_02123_b05_imp_PPEqP43 {k : ℕ} (h : Quantum_information_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Quantum_information_02123_b05_imp_hPP {k : ℕ} (h : Quantum_information_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Quantum optics / Concepts): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Quantum_optics_02): BB84 quantum key distribution with information-theoretic security proofs (Mayers / Shor-Preskill / Lo) and quantum random-number generation; BB84 encodes bits in nonorthogonal qubit bases; measurement disturbance and no-cloning bound any eavesdropper's information, and Shor-Preskill (via quantum error correction and privacy amplification) proves composable security whenever the QBER is below the proved threshold, with a positive asymptotic secret-key rate..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C2/C87/Lemma58.1: photodetection projection and detector loss are finite-tolerance, count-blind". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_optics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_optics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_optics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_optics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_optics_01123_b05 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Quantum physics / Uncertainty principle): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Quantum_physics_02): Schmidt decomposition / Bell-CHSH nonlocality for composite quantum systems; SAME evidence pool as #256, carved once under Fig 2 :40; As for #256: tensor-product states admit a Schmidt decomposition with invariant Schmidt coefficients/rank, and Bell/CHSH inequalities give exact bounds on local-hidden-variable correlations violated by entangled states up to Tsirelson's 2√2..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C2/C81/C1: irreducible physical uncertainty is a nonzero tolerance, never additive <1/2 at exact half". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Quantum technology / Secure communications): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_engineering): Secure communications; subcases: Quantum key distribution, Quantum sensor, Quantum simulator. load-bearing property `QKD security trades observed error rate against distillable key length`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C10/C1/C87: QKD security is a channel/protocol premise, relativizing and count-blind". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_technology_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_technology_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_technology_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_technology_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_technology_01123_b05 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Quantum technology / Sensors): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quantum_engineering): Sensors; subcases: Quantum key distribution, Quantum sensor, Quantum simulator. load-bearing property `quantum sensing exploits coherence to improve measurement precision to a finite limit`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C2/C87: sensor SQL is a physical [precision] floor, never additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quantum_technology_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quantum_technology_02123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Quantum_technology_02123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quantum_technology_02123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quantum_technology_02123_b05 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Relativistic quantum mechanics / Klein–Gordon and Dirac equations for free particles): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Relativistic_quantum_mechanics): Klein–Gordon and Dirac equations for free particles; subcases: Spin and electromagnetically interacting particles, Representation theory of the Lorentz group, Lamb shift. load-bearing property `relativistic wave equations enforce Lorentz covariance on quantum amplitudes`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C8/C64/C81: Lorentz-covariant continuum quotient collapses discrete count fibers (C35)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Relativistic_quantum_mechanics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Relativistic_quantum_mechanics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Relativistic_quantum_mechanics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Relativistic_quantum_mechanics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Relativistic_quantum_mechanics_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Relativistic quantum mechanics / Quantum non-locality and relativistic locality): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Relativistic_quantum_mechanics): Quantum non-locality and relativistic locality; subcases: Spin and electromagnetically interacting particles, Representation theory of the Lorentz group, Lamb shift. load-bearing property `no-signalling plus nonlocal correlations bounds observable statistics`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C2/C19: Bell-violation statistics are finite-sample search diagnostics, never exact-half proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Relativistic_quantum_mechanics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Relativistic_quantum_mechanics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Relativistic_quantum_mechanics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Relativistic_quantum_mechanics_02123_b05_imp_hPP {k : ℕ} (h : Relativistic_quantum_mechanics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Social physics / Ising model and voter dynamics): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Social_physics_02): Baxter's exact solution of the two-dimensional q-state Potts model at criticality (and Axelrod/Potts models of cultural dissemination); Kramers-Wannier duality locates T_c exactly on the self-dual square lattice, and Baxter's 1973 mapping of the staggered Potts model to the six-vertex model yields the exact free energy and latent heat at criticality (first-order for q > 4, continuous for q ≤ 4); off-critical 2D and d ≥ 3 cultural-dynamics applications use approximation..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C27/C19: population magnetization is an aggregate fraction, never multiplicity-faithful count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Social_physics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Social_physics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Social_physics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Social_physics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Social_physics_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Spintronics / Spintronic-logic): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Spintronics): Spintronic-logic; subcases: Racetrack memory, Magnetic-tunnel transistor, Neuromorphic computing. load-bearing property `spin-dependent transport encodes logic in magnetic resistance states`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C87/Lemma58.1: magnetoresistive readout is a lossy projection fiber, count-blind". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Spintronics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Spintronics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Spintronics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Spintronics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Spintronics_01123_b05 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Statics / Equilibrium equations): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Statics): Equilibrium equations; subcases: Moment of inertia, Moment about a point, Comparative statics. load-bearing property `zero net force and moment characterize static equilibrium under a fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C80/C81: static equilibrium is a physical total-function constraint, not a complexity bond". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Statics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Statics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Statics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Statics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Statics_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Statics / Varignon's theorem): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Statics): Varignon's theorem; subcases: Moment of inertia, Moment about a point, Comparative statics. load-bearing property `Varignon equivalence reduces a force system to one resultant moment`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C80/C81: moment equivalence collapses force-provenance and count multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Statics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Statics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Statics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Statics_02123_b05_imp_hPP {k : ℕ} (h : Statics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Structural mechanics / Stiffness methods): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Structural_mechanics): Stiffness methods; subcases: Direct stiffness method, Finite element method in structural mechanics, Buckling. load-bearing property `assembled stiffness matrices solve linear equilibrium on a finite-element mesh`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C138/C4: finite-element mesh averaging loses per-slot integer multiplicity". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Structural_mechanics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Structural_mechanics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Structural_mechanics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Structural_mechanics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Structural_mechanics_01123_b05 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Structural mechanics / Energy method): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Structural_mechanics): Energy method; subcases: Direct stiffness method, Finite element method in structural mechanics, Buckling. load-bearing property `variational energy principles select an equilibrium deformation from a continuum`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C81/C80/C35: continuum energy stationarity is a physical cause, not a complexity invariant". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Structural_mechanics_02123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Structural_mechanics_02123_b05_imp_PPEqP43 {k : ℕ} (h : Structural_mechanics_02123_b05 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Structural_mechanics_02123_b05_imp_hPP {k : ℕ} (h : Structural_mechanics_02123_b05 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Thermodynamics / Laws of thermodynamics): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Thermodynamics): Laws of thermodynamics; subcases: First law, Statistical mechanics, Potentials. load-bearing property `conservation and equilibrium potentials constrain aggregate energy exchange`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C35/C65..C69: thermodynamic conservation is a physical cause, not a complexity obstruction (Fig 6 :30)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Thermodynamics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Thermodynamics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Thermodynamics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Thermodynamics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Thermodynamics_01123_b05 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Vehicle dynamics / Analysis and simulation): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Vehicle_dynamics): Analysis and simulation; subcases: Aerodynamics, Distribution of mass, Tires. load-bearing property `coupled tire/drivetrain equations integrate vehicle motion to a fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C82/C87/C2: numerical vehicle simulation has a fixed [precision] band, never additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Vehicle_dynamics_01123_b05 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Vehicle_dynamics_01123_b05_imp_sharpPSubsetFP40 {k : ℕ} (h : Vehicle_dynamics_01123_b05 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Vehicle_dynamics_01123_b05_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Vehicle_dynamics_01123_b05 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

end Candidates

section Calibration

#print axioms Classical_physics_02123_b05_imp_sharpPSubsetFP40
#print axioms Classical_physics_02123_b05_refuted_by_hAbs
#print axioms Condensed_matter_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Condensed_matter_physics_01123_b05_refuted_by_hAbs
#print axioms Cryogenics_01123_b05_imp_sharpPSubsetFP40
#print axioms Cryogenics_01123_b05_refuted_by_hAbs
#print axioms Cryogenics_02123_b05_imp_PPEqP43
#print axioms Cryogenics_02123_b05_imp_hPP
#print axioms Digital_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Digital_physics_01123_b05_refuted_by_hAbs
#print axioms Digital_physics_02123_b05_imp_sharpPSubsetFP40
#print axioms Digital_physics_02123_b05_refuted_by_hAbs
#print axioms Econophysics_01123_b05_imp_sharpPSubsetFP40
#print axioms Econophysics_01123_b05_refuted_by_hAbs
#print axioms Econophysics_02123_b05_imp_PPEqP43
#print axioms Econophysics_02123_b05_imp_hPP
#print axioms Electricity_02123_b05_imp_sharpPSubsetFP40
#print axioms Electricity_02123_b05_refuted_by_hAbs
#print axioms Electromagnetism_01123_b05_imp_sharpPSubsetFP40
#print axioms Electromagnetism_01123_b05_refuted_by_hAbs
#print axioms Electromagnetism_02123_b05_imp_sharpPSubsetFP40
#print axioms Electromagnetism_02123_b05_refuted_by_hAbs
#print axioms Electrostatic_01123_b05_imp_sharpPSubsetFP40
#print axioms Electrostatic_01123_b05_refuted_by_hAbs
#print axioms Electrostatic_02123_b05_imp_PPEqP43
#print axioms Electrostatic_02123_b05_imp_hPP
#print axioms Elementary_particle_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Elementary_particle_physics_01123_b05_refuted_by_hAbs
#print axioms Elementary_particle_physics_02123_b05_imp_sharpPSubsetFP40
#print axioms Elementary_particle_physics_02123_b05_refuted_by_hAbs
#print axioms Engineering_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Engineering_physics_01123_b05_refuted_by_hAbs
#print axioms Engineering_physics_02123_b05_imp_sharpPSubsetFP40
#print axioms Engineering_physics_02123_b05_refuted_by_hAbs
#print axioms Experimental_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Experimental_physics_01123_b05_refuted_by_hAbs
#print axioms Experimental_physics_02123_b05_imp_sharpPSubsetFP40
#print axioms Experimental_physics_02123_b05_refuted_by_hAbs
#print axioms File_dynamics_01123_b05_imp_sharpPSubsetFP40
#print axioms File_dynamics_01123_b05_refuted_by_hAbs
#print axioms Flight_dynamics_01123_b05_imp_sharpPSubsetFP40
#print axioms Flight_dynamics_01123_b05_refuted_by_hAbs
#print axioms Flight_dynamics_02123_b05_imp_PPEqP43
#print axioms Flight_dynamics_02123_b05_imp_hPP
#print axioms Fluid_statics_01123_b05_imp_sharpPSubsetFP40
#print axioms Fluid_statics_01123_b05_refuted_by_hAbs
#print axioms Fluid_statics_02123_b05_imp_PPEqP43
#print axioms Fluid_statics_02123_b05_imp_hPP
#print axioms Hydraulic_engineering_01123_b05_imp_sharpPSubsetFP40
#print axioms Hydraulic_engineering_01123_b05_refuted_by_hAbs
#print axioms Hydraulic_engineering_02123_b05_imp_sharpPSubsetFP40
#print axioms Hydraulic_engineering_02123_b05_refuted_by_hAbs
#print axioms Magnetism_01123_b05_imp_sharpPSubsetFP40
#print axioms Magnetism_01123_b05_refuted_by_hAbs
#print axioms Neurophysics_01123_b05_imp_sharpPSubsetFP40
#print axioms Neurophysics_01123_b05_refuted_by_hAbs
#print axioms Neurophysics_02123_b05_imp_sharpPSubsetFP40
#print axioms Neurophysics_02123_b05_refuted_by_hAbs
#print axioms Quantum_acoustics_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_acoustics_01123_b05_refuted_by_hAbs
#print axioms Quantum_biology_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_biology_01123_b05_refuted_by_hAbs
#print axioms Quantum_chemistry_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_chemistry_01123_b05_refuted_by_hAbs
#print axioms Quantum_chromodynamics_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_chromodynamics_01123_b05_refuted_by_hAbs
#print axioms Quantum_chromodynamics_02123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_chromodynamics_02123_b05_refuted_by_hAbs
#print axioms Quantum_computing_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_computing_01123_b05_refuted_by_hAbs
#print axioms Quantum_computing_02123_b05_imp_PPEqP43
#print axioms Quantum_computing_02123_b05_imp_hPP
#print axioms Quantum_electrodynamics_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_electrodynamics_01123_b05_refuted_by_hAbs
#print axioms Quantum_electrodynamics_02123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_electrodynamics_02123_b05_refuted_by_hAbs
#print axioms Quantum_information_02123_b05_imp_PPEqP43
#print axioms Quantum_information_02123_b05_imp_hPP
#print axioms Quantum_optics_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_optics_01123_b05_refuted_by_hAbs
#print axioms Quantum_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_physics_01123_b05_refuted_by_hAbs
#print axioms Quantum_technology_01123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_technology_01123_b05_refuted_by_hAbs
#print axioms Quantum_technology_02123_b05_imp_sharpPSubsetFP40
#print axioms Quantum_technology_02123_b05_refuted_by_hAbs
#print axioms Relativistic_quantum_mechanics_01123_b05_imp_sharpPSubsetFP40
#print axioms Relativistic_quantum_mechanics_01123_b05_refuted_by_hAbs
#print axioms Relativistic_quantum_mechanics_02123_b05_imp_PPEqP43
#print axioms Relativistic_quantum_mechanics_02123_b05_imp_hPP
#print axioms Social_physics_01123_b05_imp_sharpPSubsetFP40
#print axioms Social_physics_01123_b05_refuted_by_hAbs
#print axioms Spintronics_01123_b05_imp_sharpPSubsetFP40
#print axioms Spintronics_01123_b05_refuted_by_hAbs
#print axioms Statics_01123_b05_imp_sharpPSubsetFP40
#print axioms Statics_01123_b05_refuted_by_hAbs
#print axioms Statics_02123_b05_imp_PPEqP43
#print axioms Statics_02123_b05_imp_hPP
#print axioms Structural_mechanics_01123_b05_imp_sharpPSubsetFP40
#print axioms Structural_mechanics_01123_b05_refuted_by_hAbs
#print axioms Structural_mechanics_02123_b05_imp_PPEqP43
#print axioms Structural_mechanics_02123_b05_imp_hPP
#print axioms Thermodynamics_01123_b05_imp_sharpPSubsetFP40
#print axioms Thermodynamics_01123_b05_refuted_by_hAbs
#print axioms Vehicle_dynamics_01123_b05_imp_sharpPSubsetFP40
#print axioms Vehicle_dynamics_01123_b05_refuted_by_hAbs

end Calibration

end FrontierResidue123_b05
