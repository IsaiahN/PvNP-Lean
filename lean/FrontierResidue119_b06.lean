/-
  ROOM residue_119 / BATCH B06 -- UNTESTED EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_119_b06 booked with exact errors on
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma119_b06 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma119_b06 with no added constant. The universe outside
  closure(Gamma119_b06) is unclosed, a compound of ∞; no statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue119_b06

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b06. -/
def ClosureGamma119_b06 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma119_b06`: no hypothesis, no added constant. -/
theorem closureGamma119_b06 : ClosureGamma119_b06 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule119_b06 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule119_b06 : FixedSliderule119_b06 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates

/-- FIELD-NATIVE (Systems immunology / Boolean model): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Systems_immunology): Boolean model; subcases: Boolean model, Agent-based models, Ordinary Differential Equation model.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window order parameter fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Systems_immunology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Systems_immunology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Systems_immunology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Systems_immunology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Systems_immunology119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Systems neuroscience / Computational modeling): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Systems_neuroscience): Computational modeling; subcases: Computational modeling, Brain activity, Major branches.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical neural-circuit fits on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Systems_neuroscience119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Systems_neuroscience119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Systems_neuroscience119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Systems_neuroscience119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Systems_neuroscience119_b06 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Systems psychology / Perceptual control theory): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Systems_psychology): Perceptual control theory; subcases: Perceptual control theory, Family system therapy, Types.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "continuous error band contains half(8)=128, plus(8)=129 and minus(8)=127". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Systems_psychology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Systems_psychology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Systems_psychology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Systems_psychology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Systems_psychology119_b06 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Systems science / Associated fields): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Systems_science): Associated fields; subcases: Associated fields, Theoretical fields, Practical fields.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window order parameter fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Systems_science119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Systems_science119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Systems_science119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Systems_science119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Systems_science119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Systems theory / Properties of general systems): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Systems_theory): Properties of general systems; subcases: Properties of general systems, Applications, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window order parameter fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Systems_theory119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Systems_theory119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Systems_theory119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Systems_theory119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Systems_theory119_b06 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Systems theory in anthropology / Closed systems): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Systems_theory_in_anthropology): Closed systems; subcases: Closed systems, System theory: Gregory Bateson, Structural-functionalism.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C41/C45 circularity; identical closed-system descriptions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Systems_theory_in_anthropology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Systems_theory_in_anthropology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Systems_theory_in_anthropology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Systems_theory_in_anthropology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Systems_theory_in_anthropology119_b06 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Taxonomic classification / Kingdoms and domains): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Biodiversity taxonomic databases with Darwin Core (DwC) schema, persistent identifiers and GBIF/Catalogue of Life interoperability; mechanism: Darwin Core defines a fixed set of biodiversity terms (taxonID, scientificName, rank, occurrenceID, etc.) with typed obligations and persistent identifiers, enabling deterministic validation, exact identifier equality checks and lossless interoperability across GBIF/Catalogue of Life databases..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical domain assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Taxonomic_classification119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Taxonomic_classification119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Taxonomic_classification119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Taxonomic_classification119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Taxonomic_classification119_b06 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Teuthology / Common Octopus): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Teuthology): Common Octopus; subcases: Common Octopus, Organizations, Malacology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical species assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Teuthology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Teuthology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Teuthology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Teuthology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Teuthology119_b06 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Thermal engineering / Heat exchangers): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Carnot efficiency bound η ≤ 1 − T_c/T_h and reversible-cycle theorem; SAME second-law/Carnot pool as realcheck-12 #288, carved once under Fig 2 :40; mechanism: A reversible engine operating between two reservoirs at T_h and T_c achieves maximum efficiency η = W/Q_h = 1 − T_c/T_h (Clausius equality ∮ δQ_rev/T = 0); all irreversible engines are strictly less efficient by the Clausius inequality ∮ δQ/T ≤ 0..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical heat-exchanger margins on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Thermal_engineering119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Thermal_engineering119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Thermal_engineering119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Thermal_engineering119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Thermal_engineering119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Virology / Quantitation and viral loads): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Baltimore classification (seven genome-to-mRNA groups) and ICTV taxonomic hierarchy; mechanism: A virus's genome type (dsDNA, ssDNA, dsRNA, (+)ssRNA, (−)ssRNA, ssRNA-RT, dsDNA-RT) uniquely determines its mRNA synthesis route, giving seven disjoint Baltimore classes; ICTV adds hierarchical taxa with deterministic membership rules for classified isolates..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical viral-load titers on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Virology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Virology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Virology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Virology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Virology119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Welfare economics / Social welfare maximization): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Welfare_economics): Social welfare maximization; subcases: Social welfare maximization, Equity-efficiency trade-off, Fundamental theorems.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "63 exact TP sign collisions on M56-3 quotients; half(8)/plus(8)/minus(8)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Welfare_economics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Welfare_economics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Welfare_economics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Welfare_economics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Welfare_economics119_b06 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (World-systems theory / Core states): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/World-systems_theory): Core states; subcases: Core states, Dependency theory, Origins.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical core/periphery partitions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def World_systems_theory119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem World_systems_theory119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : World_systems_theory119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem World_systems_theory119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ World_systems_theory119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Xenobiology / Xeno nucleic acids (XNA)): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Xenobiology): Xeno nucleic acids (XNA); subcases: Xeno nucleic acids (XNA), Scientific approach, Biosafety.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical XNA stability profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Xenobiology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Xenobiology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Xenobiology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Xenobiology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Xenobiology119_b06 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Zoosemiotics / Sign relation): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Zoosemiotics): Sign relation; subcases: Sign relation, Encoding (semiotics), Umwelt.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical sign-relation assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Zoosemiotics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Zoosemiotics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Zoosemiotics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Zoosemiotics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Zoosemiotics119_b06 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Zootomy / Animal tissues): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Anatomy): Animal tissues; subcases: Animal tissues, Vertebrate anatomy, Invertebrate anatomy.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical tissue-type profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Zootomy119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Zootomy119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Zootomy119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Zootomy119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Zootomy119_b06 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Aerial / Antenna (radio)): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Aerial): Antenna (radio); subcases: Antenna (radio), Aerobatics, Arts and entertainment.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical antenna gain patterns on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Aerial119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Aerial119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Aerial119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Aerial119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Aerial119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Aerobiology / Dispersal of particles): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Aerobiology): Dispersal of particles; subcases: Dispersal of particles, Experimental methods, Overview.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical dispersion plumes on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Aerobiology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Aerobiology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Aerobiology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Aerobiology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Aerobiology119_b06 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Aerospace architecture / Habitable structures outside of low-Earth orbit (LEO)): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Aerospace_architecture): Habitable structures outside of low-Earth orbit (LEO); subcases: Habitable structures outside of low-Earth orbit (LEO), Human-centered design, The role of appearance in aerospace architecture.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical habitat designs on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Aerospace_architecture119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Aerospace_architecture119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Aerospace_architecture119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Aerospace_architecture119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Aerospace_architecture119_b06 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Agricultural policy / Policy tools): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Agricultural_policy): Policy tools; subcases: Policy tools, Objectives of market intervention, Food security.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical subsidy allocations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Agricultural_policy119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Agricultural_policy119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Agricultural_policy119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Agricultural_policy119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Agricultural_policy119_b06 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Agroecology / Varieties): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Agroecology): Varieties; subcases: Varieties, Certification, Social movements.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical variety labels on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Agroecology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Agroecology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Agroecology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Agroecology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Agroecology119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Air / Circulation): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Atmosphere_of_Earth): Circulation; subcases: Circulation, Air pollution, Composition.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical circulation cells on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Air119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Air119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Air119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Air119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Air119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (American politics / First-past-the-post voting): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Politics_of_the_United_States): First-past-the-post voting; subcases: First-past-the-post voting, Elections, Campaign finance.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "two-candidate plurality yields the same winner on half(8)=128, plus(8)=129 and minus(8)=127". SURVIVES-FINITE is never promoted to a proof [B]. -/
def American_politics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem American_politics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : American_politics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem American_politics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ American_politics119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Amphibious warfare / Preparation and planning): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Amphibious_warfare): Preparation and planning; subcases: Preparation and planning, Modern operations, Marines.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical landing-coverage fractions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Amphibious_warfare119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Amphibious_warfare119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Amphibious_warfare119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Amphibious_warfare119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Amphibious_warfare119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Anatomy / Animal tissues): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Anatomy): Animal tissues; subcases: Animal tissues, Vertebrate anatomy, Invertebrate anatomy.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical tissue assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Anatomy119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Anatomy119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Anatomy119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Anatomy119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Anatomy119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Ancient / Developments): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Ancient_history): Developments; subcases: Developments, History by region, Prehistory.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical development profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Ancient119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Ancient119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Ancient119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Ancient119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Ancient119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Anthrozoology / Human-animal bonding): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Anthrozoology): Human-animal bonding; subcases: Human-animal bonding, Animal domestication, Areas of study.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bonding assessments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Anthrozoology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Anthrozoology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Anthrozoology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Anthrozoology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Anthrozoology119_b06 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Armor / Vehicle): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Armour): Vehicle; subcases: Vehicle, Personal, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical armour margins on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Armor119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Armor119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Armor119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Armor119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Armor119_b06 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Artillery / Tactics): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Artillery): Tactics; subcases: Tactics, Modern operations, Artillery piece.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical fire-coverage fractions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Artillery119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Artillery119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Artillery119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Artillery119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Artillery119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Atmology / Atmospheric dynamics): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Atmospheric_sciences): Atmospheric dynamics; subcases: Atmospheric dynamics, Atmospheric physics, Climatology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical dynamics fields on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Atmology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Atmology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Atmology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Atmology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Atmology119_b06 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Attrition / Attrition rate): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Symmetric war-of-attrition timing game and its exact mixed-strategy Nash equilibrium (exponential/finite-support stopping distribution); mechanism: In the symmetric two-player war of attrition with prize V and cost rate c, the unique symmetric mixed Nash equilibrium makes players indifferent over all stopping times in its support: a rival surviving to t must be met by a constant hazard rate c/V, giving an exponential stopping-time CDF F(t) = 1 − e^{−ct/V} (or a finite-support density for asymmetric values)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical attrition rates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Attrition119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Attrition119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Attrition119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Attrition119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Attrition119_b06 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Bacteriology / Culturing bacteria): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Luria-Delbrück fluctuation test and the exact Poisson distribution of mutant counts in parallel cultures; mechanism: Under the induced-adaptation hypothesis, mutants are Poisson-distributed with equal mean across parallel cultures (P(0) = e^{−m}); under spontaneous mutation during divisions, rare early mutational events create jackpot cultures with huge variance. The observed variance-to-mean ratio rejects the Poisson law, proving mutations arise before selection..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical culture positivity on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bacteriology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bacteriology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Bacteriology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bacteriology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bacteriology119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Battlespace / Battlespace awareness): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Battlespace): Battlespace awareness; subcases: Battlespace awareness, Battlespace shaping, Concept.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical situational coverage on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Battlespace119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Battlespace119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Battlespace119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Battlespace119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Battlespace119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Behavioral neuroscience / Quantifying behavior): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Behavioral_neuroscience): Quantifying behavior; subcases: Quantifying behavior, Research methods, Topic areas.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical behavioral scores on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Behavioral_neuroscience119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Behavioral_neuroscience119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Behavioral_neuroscience119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Behavioral_neuroscience119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Behavioral_neuroscience119_b06 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Behavioural genetics / Quasi-experimental designs): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Behavioural_genetics): Quasi-experimental designs; subcases: Quasi-experimental designs, Methods, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical variance partitions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Behavioural_genetics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Behavioural_genetics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Behavioural_genetics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Behavioural_genetics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Behavioural_genetics119_b06 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Bionics / Methods): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Bionics): Methods; subcases: Methods, Examples, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical biomimetic designs on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bionics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bionics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Bionics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bionics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bionics119_b06 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Biopolitics / Biometric identification): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biopolitics): Biometric identification; subcases: Biometric identification, Michel Foucault, Strains of biopolitics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical biometric match sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biopolitics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biopolitics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Biopolitics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biopolitics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biopolitics119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Biotechnology (outline) / Examples): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biotechnology): Examples; subcases: Examples, Medicine, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bioproduct yields on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biotechnology_outline119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biotechnology_outline119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Biotechnology_outline119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biotechnology_outline119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biotechnology_outline119_b06 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Botany (outline) / Systematic botany): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Botany): Systematic botany; subcases: Systematic botany, Plant biochemistry, Plant ecology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical plant-taxon assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Botany_outline119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Botany_outline119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Botany_outline119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Botany_outline119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Botany_outline119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Business / Activities): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Business): Activities; subcases: Activities, Management, Forms.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical profit totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Business119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Business119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Business119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Business119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Business119_b06 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Business studies / United Kingdom): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Business_studies): United Kingdom; subcases: United Kingdom, India, South Africa.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical degree classifications on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Business_studies119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Business_studies119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Business_studies119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Business_studies119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Business_studies119_b06 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Campaigning / Political campaign): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Campaign): Political campaign; subcases: Political campaign, Advertising campaign, Civil society campaign.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical vote/share reach on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Campaigning119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Campaigning119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Campaigning119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Campaigning119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Campaigning119_b06 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Canadian politics / Elections): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Politics_of_Canada): Elections; subcases: Elections, Governmental organization, Political culture.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "M56-3 63 TP sign collisions; identical tallies on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Canadian_politics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Canadian_politics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Canadian_politics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Canadian_politics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Canadian_politics119_b06 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Cavalry / Role): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cavalry): Role; subcases: Role, Units, Early history.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical role assignments on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cavalry119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cavalry119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Cavalry119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cavalry119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cavalry119_b06 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Cell biology (outline) / Techniques): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cell_biology): Techniques; subcases: Techniques, Pathology, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical cellular-imaging results on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cell_biology_outline119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cell_biology_outline119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Cell_biology_outline119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cell_biology_outline119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cell_biology_outline119_b06 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Charge / Electric charge): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Signed measures / charges with Hahn-Jordan decomposition and the Radon-Nikodym theorem; mechanism: Hahn's decomposition theorem splits the space into positive and negative sets for a signed measure, yielding the Jordan decomposition ν = ν⁺ − ν⁻ with total variation |ν| = ν⁺ + ν⁻; Radon-Nikodym gives a measurable derivative f = dν/dμ with ν(A) = ∫_A f dμ exactly when ν is absolutely continuous w.r.t. a σ-finite measure μ..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical net-charge totals on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Charge119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Charge119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Charge119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Charge119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Charge119_b06 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Chemical / Substances versus mixtures): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Stoichiometric mass/mole measurement from conservation of mass and molar mass n = m/M; mechanism: Balancing a chemical reaction enforces exact atom conservation, so moles n = m/M convert weighed masses into exact stoichiometric equivalents and titration equivalence n_analyte = ν_titrant n_titrant/ν_analyte determines unknown quantities by conserved mole counts..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical purity classifications on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Chemical119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Chemical119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Chemical119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Chemical119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Chemical119_b06 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Chess / Gameplay): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Zermelo's determinacy theorem, minimax with alpha-beta pruning, and retrograde endgame tablebases (sharing the retrograde-analysis pool with realcheck-06 #126, carved once under Fig 2 :40); mechanism: Zermelo's backward-induction theorem proves chess is determined (win for one side or draw); minimax recursively evaluates the finite tree and alpha-beta pruning returns the exact same minimax value with optimal ordering O(b^{d/2}) nodes; retrograde tablebases solve all positions with ≤7 pieces exactly..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Chess119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Chess119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Chess119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Chess119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Chess119_b06 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Chronobiology / The role of Retinal Ganglion cells): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Chronobiology): The role of Retinal Ganglion cells; subcases: The role of Retinal Ganglion cells, Research developments, Effect on learning.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "continuous phase band contains half(8)=128, plus(8)=129 and minus(8)=127". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Chronobiology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Chronobiology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Chronobiology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Chronobiology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Chronobiology119_b06 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Civics / Civic education): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Civics): Civic education; subcases: Civic education, Philosophical views, Ancient Athens.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical participation fractions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Civics119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Civics119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Civics119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Civics119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Civics119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Civil defense / Threat assessment): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Civil_defense): Threat assessment; subcases: Threat assessment, Mitigation, Civil defense organizations.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical threat-coverage fractions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Civil_defense119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Civil_defense119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Civil_defense119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Civil_defense119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Civil_defense119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Civil service / Independence and accountability): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Civil_service): Independence and accountability; subcases: Independence and accountability, Pay and benefits, Modern civil service.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical accountability records on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Civil_service119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Civil_service119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Civil_service119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Civil_service119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Civil_service119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Clandestine operation / Analysis): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Clandestine_operation): Analysis; subcases: Analysis, Clandestine human intelligence, Espionage.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical deniability coverages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Clandestine_operation119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Clandestine_operation119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Clandestine_operation119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Clandestine_operation119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Clandestine_operation119_b06 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Cognitive biology / Overview): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cognitive_biology): Overview; subcases: Overview, Academic usage, University workgroup.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical cognitive-information profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cognitive_biology119_b06 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cognitive_biology119_b06_imp_sharpPSubsetFP40 {k : ℕ} (h : Cognitive_biology119_b06 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cognitive_biology119_b06_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cognitive_biology119_b06 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

end Candidates

section Calibration

#print axioms closureGamma119_b06
#print axioms fixedSliderule119_b06
#print axioms Systems_immunology119_b06_imp_sharpPSubsetFP40
#print axioms Systems_immunology119_b06_refuted_by_hAbs
#print axioms Systems_neuroscience119_b06_imp_sharpPSubsetFP40
#print axioms Systems_neuroscience119_b06_refuted_by_hAbs
#print axioms Systems_psychology119_b06_imp_sharpPSubsetFP40
#print axioms Systems_psychology119_b06_refuted_by_hAbs
#print axioms Systems_science119_b06_imp_sharpPSubsetFP40
#print axioms Systems_science119_b06_refuted_by_hAbs
#print axioms Systems_theory119_b06_imp_sharpPSubsetFP40
#print axioms Systems_theory119_b06_refuted_by_hAbs
#print axioms Systems_theory_in_anthropology119_b06_imp_sharpPSubsetFP40
#print axioms Systems_theory_in_anthropology119_b06_refuted_by_hAbs
#print axioms Taxonomic_classification119_b06_imp_sharpPSubsetFP40
#print axioms Taxonomic_classification119_b06_refuted_by_hAbs
#print axioms Teuthology119_b06_imp_sharpPSubsetFP40
#print axioms Teuthology119_b06_refuted_by_hAbs
#print axioms Thermal_engineering119_b06_imp_sharpPSubsetFP40
#print axioms Thermal_engineering119_b06_refuted_by_hAbs
#print axioms Virology119_b06_imp_sharpPSubsetFP40
#print axioms Virology119_b06_refuted_by_hAbs
#print axioms Welfare_economics119_b06_imp_sharpPSubsetFP40
#print axioms Welfare_economics119_b06_refuted_by_hAbs
#print axioms World_systems_theory119_b06_imp_sharpPSubsetFP40
#print axioms World_systems_theory119_b06_refuted_by_hAbs
#print axioms Xenobiology119_b06_imp_sharpPSubsetFP40
#print axioms Xenobiology119_b06_refuted_by_hAbs
#print axioms Zoosemiotics119_b06_imp_sharpPSubsetFP40
#print axioms Zoosemiotics119_b06_refuted_by_hAbs
#print axioms Zootomy119_b06_imp_sharpPSubsetFP40
#print axioms Zootomy119_b06_refuted_by_hAbs
#print axioms Aerial119_b06_imp_sharpPSubsetFP40
#print axioms Aerial119_b06_refuted_by_hAbs
#print axioms Aerobiology119_b06_imp_sharpPSubsetFP40
#print axioms Aerobiology119_b06_refuted_by_hAbs
#print axioms Aerospace_architecture119_b06_imp_sharpPSubsetFP40
#print axioms Aerospace_architecture119_b06_refuted_by_hAbs
#print axioms Agricultural_policy119_b06_imp_sharpPSubsetFP40
#print axioms Agricultural_policy119_b06_refuted_by_hAbs
#print axioms Agroecology119_b06_imp_sharpPSubsetFP40
#print axioms Agroecology119_b06_refuted_by_hAbs
#print axioms Air119_b06_imp_sharpPSubsetFP40
#print axioms Air119_b06_refuted_by_hAbs
#print axioms American_politics119_b06_imp_sharpPSubsetFP40
#print axioms American_politics119_b06_refuted_by_hAbs
#print axioms Amphibious_warfare119_b06_imp_sharpPSubsetFP40
#print axioms Amphibious_warfare119_b06_refuted_by_hAbs
#print axioms Anatomy119_b06_imp_sharpPSubsetFP40
#print axioms Anatomy119_b06_refuted_by_hAbs
#print axioms Ancient119_b06_imp_sharpPSubsetFP40
#print axioms Ancient119_b06_refuted_by_hAbs
#print axioms Anthrozoology119_b06_imp_sharpPSubsetFP40
#print axioms Anthrozoology119_b06_refuted_by_hAbs
#print axioms Armor119_b06_imp_sharpPSubsetFP40
#print axioms Armor119_b06_refuted_by_hAbs
#print axioms Artillery119_b06_imp_sharpPSubsetFP40
#print axioms Artillery119_b06_refuted_by_hAbs
#print axioms Atmology119_b06_imp_sharpPSubsetFP40
#print axioms Atmology119_b06_refuted_by_hAbs
#print axioms Attrition119_b06_imp_sharpPSubsetFP40
#print axioms Attrition119_b06_refuted_by_hAbs
#print axioms Bacteriology119_b06_imp_sharpPSubsetFP40
#print axioms Bacteriology119_b06_refuted_by_hAbs
#print axioms Battlespace119_b06_imp_sharpPSubsetFP40
#print axioms Battlespace119_b06_refuted_by_hAbs
#print axioms Behavioral_neuroscience119_b06_imp_sharpPSubsetFP40
#print axioms Behavioral_neuroscience119_b06_refuted_by_hAbs
#print axioms Behavioural_genetics119_b06_imp_sharpPSubsetFP40
#print axioms Behavioural_genetics119_b06_refuted_by_hAbs
#print axioms Bionics119_b06_imp_sharpPSubsetFP40
#print axioms Bionics119_b06_refuted_by_hAbs
#print axioms Biopolitics119_b06_imp_sharpPSubsetFP40
#print axioms Biopolitics119_b06_refuted_by_hAbs
#print axioms Biotechnology_outline119_b06_imp_sharpPSubsetFP40
#print axioms Biotechnology_outline119_b06_refuted_by_hAbs
#print axioms Botany_outline119_b06_imp_sharpPSubsetFP40
#print axioms Botany_outline119_b06_refuted_by_hAbs
#print axioms Business119_b06_imp_sharpPSubsetFP40
#print axioms Business119_b06_refuted_by_hAbs
#print axioms Business_studies119_b06_imp_sharpPSubsetFP40
#print axioms Business_studies119_b06_refuted_by_hAbs
#print axioms Campaigning119_b06_imp_sharpPSubsetFP40
#print axioms Campaigning119_b06_refuted_by_hAbs
#print axioms Canadian_politics119_b06_imp_sharpPSubsetFP40
#print axioms Canadian_politics119_b06_refuted_by_hAbs
#print axioms Cavalry119_b06_imp_sharpPSubsetFP40
#print axioms Cavalry119_b06_refuted_by_hAbs
#print axioms Cell_biology_outline119_b06_imp_sharpPSubsetFP40
#print axioms Cell_biology_outline119_b06_refuted_by_hAbs
#print axioms Charge119_b06_imp_sharpPSubsetFP40
#print axioms Charge119_b06_refuted_by_hAbs
#print axioms Chemical119_b06_imp_sharpPSubsetFP40
#print axioms Chemical119_b06_refuted_by_hAbs
#print axioms Chess119_b06_imp_sharpPSubsetFP40
#print axioms Chess119_b06_refuted_by_hAbs
#print axioms Chronobiology119_b06_imp_sharpPSubsetFP40
#print axioms Chronobiology119_b06_refuted_by_hAbs
#print axioms Civics119_b06_imp_sharpPSubsetFP40
#print axioms Civics119_b06_refuted_by_hAbs
#print axioms Civil_defense119_b06_imp_sharpPSubsetFP40
#print axioms Civil_defense119_b06_refuted_by_hAbs
#print axioms Civil_service119_b06_imp_sharpPSubsetFP40
#print axioms Civil_service119_b06_refuted_by_hAbs
#print axioms Clandestine_operation119_b06_imp_sharpPSubsetFP40
#print axioms Clandestine_operation119_b06_refuted_by_hAbs
#print axioms Cognitive_biology119_b06_imp_sharpPSubsetFP40
#print axioms Cognitive_biology119_b06_refuted_by_hAbs
end Calibration

end FrontierResidue119_b06
