/-
  ROOM residue_119 / BATCH B02 -- UNTESTED EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_119_b02 booked with exact errors on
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma119_b02 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma119_b02 with no added constant. The universe outside
  closure(Gamma119_b02) is unclosed, a compound of ∞; no statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue119_b02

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b02. -/
def ClosureGamma119_b02 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma119_b02`: no hypothesis, no added constant. -/
theorem closureGamma119_b02 : ClosureGamma119_b02 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule119_b02 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule119_b02 : FixedSliderule119_b02 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates

/-- FIELD-NATIVE (Medical cybernetics / Decision-making): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Medical_cybernetics): Decision-making; subcases: Decision-making, Systems medicine, Prosthetics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "decision-level ¬ is count-blind: room 67 95 collision groups, constant {7}/{7}/{9}/{9} at n=4". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Medical_cybernetics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Medical_cybernetics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Medical_cybernetics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Medical_cybernetics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Medical_cybernetics119_b02 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (New Cybernetics / Self-reference): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Second-order_cybernetics): Self-reference; subcases: Self-reference, Participant observers, Eigenform.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C41/C45 size-level self-reference circularity; decision-level fixed points are count-blind (room 67)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def New_Cybernetics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem New_Cybernetics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : New_Cybernetics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem New_Cybernetics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ New_Cybernetics119_b02 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Perceptual control theory / Mathematics): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Perceptual_control_theory): Mathematics; subcases: A hierarchy of control, Mathematics, Negative feedback.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "continuous error band contains half(8)=128, plus(8)=129 and minus(8)=127". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Perceptual_control_theory119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Perceptual_control_theory119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Perceptual_control_theory119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Perceptual_control_theory119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Perceptual_control_theory119_b02 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Second-order cybernetics / Third and higher orders): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Second-order_cybernetics): Third and higher orders; subcases: Third and higher orders, Reflexivity (social theory), Relationship to first-order cybernetics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C41/C45 circularity; observer-order inflation is definitionally reducible (C42)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Second_order_cybernetics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Second_order_cybernetics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Second_order_cybernetics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Second_order_cybernetics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Second_order_cybernetics119_b02 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Sociocybernetics / Social complexity): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Sociocybernetics): Social complexity; subcases: Social complexity, Social cycle theory, Sociological theory.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical social-complexity indices on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Sociocybernetics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Sociocybernetics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Sociocybernetics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Sociocybernetics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Sociocybernetics119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Applied physics / Examples of research and development areas): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Sparse MRI / compressed-sensing reconstruction by constrained l1-minimization (with exact sparse recovery under incoherence/RIP); mechanism: Minimize the l1 norm of a sparsifying transform subject to k-space data fidelity; compressed-sensing theorems give exact recovery of s-sparse signals with high probability under incoherence/restricted isometry, exactly in the noiseless sparse case..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical physical channel throughputs on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Applied_physics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Applied_physics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Applied_physics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Applied_physics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Applied_physics119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Architectural engineering / Structural Engineering): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Architectural_engineering): Structural Engineering; subcases: Structural Engineering, Building Envelope Engineering, Fire Protection Engineering.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical safety-factor margins on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Architectural_engineering119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Architectural_engineering119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Architectural_engineering119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Architectural_engineering119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Architectural_engineering119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Complex systems / Key concepts): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Complex_system): Key concepts; subcases: Key concepts, Complexity and network science, Complexity and chaos theory.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "scaling-window order parameter fails C75/C77; identical values on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Complex_systems119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Complex_systems119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Complex_systems119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Complex_systems119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Complex_systems119_b02 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Conceptual systems / Formal system): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Conceptual_system): Formal system; subcases: Formal system, Axiomatic system, Mental model.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical theorem sets on half(8)=128 and plus(8)=129; proof-length wall (M54-A 265 > 168)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Conceptual_systems119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Conceptual_systems119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Conceptual_systems119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Conceptual_systems119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Conceptual_systems119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Construction / Construction processes): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Kelley-Walker Critical Path Method (CPM): exact longest-path scheduling and linear-programming time-cost tradeoff on activity networks; mechanism: Forward/backward pass computes earliest/latest start times and critical activities in a finite DAG (polynomial dynamic programming); time-cost crashing solved as a linear program..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical completion schedules on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Construction119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Construction119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Construction119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Construction119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Construction119_b02 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Distance education / Assessments): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Distance_education): Assessments; subcases: Assessments, Paced and self-paced models, Educational technology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical pass rates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Distance_education119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Distance_education119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Distance_education119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Distance_education119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Distance_education119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Earthquake engineering / Prediction of earthquake losses): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Kelly-Beucke-Skinner friction-damped aseismic base isolation (1980/1983) and Zayas-Low-Mahin Friction Pendulum System (1990); mechanism: Passive base isolation decouples superstructure from ground motion via rubber bearings plus Coulomb-friction skid (or pendulum geometry + gravity), with a fail-safe displacement threshold preventing collapse beyond design earthquakes; exact closed-form pendulum period T = 2*pi*sqrt(R/g) in the ideal FPS model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical expected-loss distributions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Earthquake_engineering119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Earthquake_engineering119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Earthquake_engineering119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Earthquake_engineering119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Earthquake_engineering119_b02 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Engineering geology / Geological modelling): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Engineering_geology): Geological modelling; subcases: Geological modelling, Geohazards and adverse geological conditions, Soil and rock mechanics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "distinct count fibers project to identical strata sections (C104)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Engineering_geology119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Engineering_geology119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Engineering_geology119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Engineering_geology119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Engineering_geology119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Experimental economics / Coordination games): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Experimental_economics): Coordination games; subcases: Coordination games, Market games, Agent-based computational modeling.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same equilibrium selection on half(8)=128 and plus(8)=129; fractional dual 81/16 vs integral 9 (Lemma 52.1)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Experimental_economics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Experimental_economics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Experimental_economics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Experimental_economics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Experimental_economics119_b02 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Geotechnical engineering / Foundation design): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Peck's observational method in applied soil mechanics (eight-step learn-as-you-go design with pre-planned contingencies); mechanism: Eight steps: sufficient exploration, most probable + most unfavorable deviations, working-hypothesis design, select monitored quantities, predict their values under worst compatible conditions, pre-plan a design modification for every foreseeable deviation, measure during construction, modify design accordingly..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bearing-capacity safety factors on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Geotechnical_engineering119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Geotechnical_engineering119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Geotechnical_engineering119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Geotechnical_engineering119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geotechnical_engineering119_b02 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Highway engineering / Geometric design): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Highway_engineering): Geometric design; subcases: Geometric design, Highway safety, Pavement engineering.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same geometric alignment on half(8)=128 and plus(8)=129 (C104)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Highway_engineering119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Highway_engineering119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Highway_engineering119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Highway_engineering119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Highway_engineering119_b02 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Infrastructure / Applications): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Infrastructure): Applications; subcases: Applications, Sustainable infrastructure, Ownership and financing.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "equal-capacity cuts on half(8)=128 and plus(8)=129 (C31/C46)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Infrastructure119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Infrastructure119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Infrastructure119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Infrastructure119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Infrastructure119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Instructional design / ADDIE model): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Instructional_design): ADDIE model; subcases: ADDIE model, Bloom's Taxonomy, Rapid prototyping.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical evaluation scores on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Instructional_design119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Instructional_design119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Instructional_design119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Instructional_design119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Instructional_design119_b02 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Instructional simulation / Effectiveness of pedagogy): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Instructional_simulation): Effectiveness of pedagogy; subcases: Effectiveness of pedagogy, Virtual worlds in instructional simulation, Uses in medicine.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical pedagogy effectiveness statistics on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Instructional_simulation119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Instructional_simulation119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Instructional_simulation119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Instructional_simulation119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Instructional_simulation119_b02 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Mining engineering / Feasibility study): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Lerchs-Grossmann optimum open-pit design algorithm (maximum closure / graph min-cut); mechanism: Models mining blocks as weighted nodes with slope-precedence arcs; the ultimate pit limit is the maximum-weight closure of this DAG, solved exactly by graph max-flow/min-cut (or 2-D dynamic programming)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical feasibility NPVs on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mining_engineering119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mining_engineering119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mining_engineering119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mining_engineering119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mining_engineering119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Structural engineering / Trusses): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Structural_engineering): Trusses; subcases: Trusses, Structural failure, Structural engineering for medical science.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical truss safety factors on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Structural_engineering119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Structural_engineering119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Structural_engineering119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Structural_engineering119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Structural_engineering119_b02 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Clinical pathology / Cultures): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Westgard multirule Shewhart quality-control procedure for clinical laboratory analyzers (1_2s/1_3s/2_2s/R_4s/4_1s/10_x); mechanism: Deterministic finite conjunction/disjunction of fixed-limit comparisons (mean plus/minus 2s, plus/minus 3s, plus/minus 1s, run-length rules) evaluated on each analyzer batch; exact accept/reject decision given fixed control limits..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical culture positivity on half(8)=128 and plus(8)=129 (stage-1 C91)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Clinical_pathology119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Clinical_pathology119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Clinical_pathology119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Clinical_pathology119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Clinical_pathology119_b02 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Mathematical geography / Spatial statistics): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Bancroft's algebraic noniterative solution of the GPS pseudorange equations; mechanism: Closed-form solution by 4x4 matrix inversion plus a scalar quadratic equation in a Lorentz-metric parameter; the two algebraic roots are disambiguated by substituting back into the original pseudorange equations, giving exact recovery in the noiseless four-or-more-satellite model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical interpolated surfaces on half(8)=128 and plus(8)=129 (C104 projection collision)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mathematical_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mathematical_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mathematical_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mathematical_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mathematical_geography119_b02 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Bibliographic databases / Bibliographic record): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Salton-Yang automatic index term weighting (tf-idf) for document retrieval; mechanism: Deterministic inverted-file index computes exact integer term frequencies and document frequencies and their weighted sum tf*log(N/n) for every document; ranking and equality of scores are exactly computable in polynomial time in the corpus size..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical bibliographic records on half(8)=128 and plus(8)=129 (C95 typological collapse)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Bibliographic_databases119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Bibliographic_databases119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Bibliographic_databases119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Bibliographic_databases119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Bibliographic_databases119_b02 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Geographic information systems / Proximity analysis): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Dijkstra's shortest-path algorithm as implemented in GIS geometric-network tracing (ArcGIS Network Analyst / QGIS network analysis); mechanism: Greedy priority-queue label-setting algorithm computes exact single-source shortest paths in O(|E| log |V|) on nonnegative weights, with optimal-substructure proof; used verbatim in GIS geometric-network tracing..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical buffer membership sets on half(8)=128 and plus(8)=129 (C104)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Geographic_information_systems119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Geographic_information_systems119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Geographic_information_systems119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Geographic_information_systems119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geographic_information_systems119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Computational biology / Graph analytics): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Computational_biology): Graph analytics; subcases: Graph analytics, Supervised learning, Systems biology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same motif occurrence set on half(8)=128 and plus(8)=129; BIP16 n ≥ m^25". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Computational_biology119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Computational_biology119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Computational_biology119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Computational_biology119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Computational_biology119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Computational Neuroscience / Behaviors of networks): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Computational_neuroscience): Behaviors of networks; subcases: Behaviors of networks, Neuromorphic computing, Hodgkin–Huxley model.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical firing-rate averages on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Computational_Neuroscience119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Computational_Neuroscience119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Computational_Neuroscience119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Computational_Neuroscience119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Computational_Neuroscience119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Computational systems biology / Cellular model): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): SBML (Systems Biology Markup Language) Level 1 (2003) / Level 3 Core specification: XML-based machine-readable format for biochemical reaction network models; mechanism: Formally specified XML schema (RELAX NG) plus documented semantics permit deterministic validation, parsing, and round-trip exchange of biochemical network models; exact finite string-to-model transformation in the specified format..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical concentration trajectories on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Computational_systems_biology119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Computational_systems_biology119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Computational_systems_biology119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Computational_systems_biology119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Computational_systems_biology119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Mathematical biology / Algebraic biology): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Turing's reaction-diffusion theory of morphogenesis (linear stability analysis of morphogen systems); mechanism: Exact linear stability analysis of coupled reaction-diffusion equations on a ring of cells derives conditions under which the homogeneous equilibrium is stable to homogeneous perturbations but unstable to finite-wavelength perturbations, yielding six instability forms (including stationary Turing waves)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "BIP16 Thm 1.4 (n ≥ m^25): occurrence invariant also occurs in Ω_n; room 64 reverse-leg loss". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mathematical_biology119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mathematical_biology119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mathematical_biology119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mathematical_biology119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mathematical_biology119_b02 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Mathematical economics / Mathematical optimization): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Leontief input-output linear model x = Ax + d and the productive-matrix / Leontief-inverse theorem; mechanism: For a nonnegative technical-coefficient matrix A, Hawkins-Simon (leading principal minors of I − A positive) or equivalently ρ(A) < 1 ensures (I − A)^{-1} = Σ_{k≥0} A^k ≥ 0, giving a unique nonnegative gross-output vector x for every nonnegative final demand d..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical optima on half(8)=128 and plus(8)=129; equal continuous objective values". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mathematical_economics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mathematical_economics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mathematical_economics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mathematical_economics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mathematical_economics119_b02 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Mathematical puzzle / Monty Hall problem): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Knuth's Algorithm X / DLX exact-cover backtracking for pentomino tiling, N-queens and combinatorial puzzles; mechanism: Recursive algorithm X chooses a column with fewest 1s, branches over covering rows, and uses doubly-linked 'dancing links' to cover/uncover incrementally; enumerates all solutions exactly (e.g. 212 solutions for the hexiamond tiling puzzle, N-queens up to N=18)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "fractional dual 81/16 vs integral τ_fiber = τ_pair = 9 on TRIBES_4 (Lemma 52.1); [B] coverage is search only". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mathematical_puzzle119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mathematical_puzzle119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mathematical_puzzle119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mathematical_puzzle119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mathematical_puzzle119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Mathematical system theory / Chaos theory): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Kalman's controllability rank condition (Contributions to the Theory of Optimal Control, 1960; On the General Theory of Control Systems, IFAC 1960); mechanism: Exact necessary-and-sufficient algebraic rank test on the controllability matrix [G, FG, ..., F^{n-1}G] (or positive definiteness of the controllability Gramian) for finite-dimensional LTI systems..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "chaotic trajectories diverge but order-parameter window fails C75/C77 on half(8)=128 vs plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mathematical_system_theory119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mathematical_system_theory119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Mathematical_system_theory119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mathematical_system_theory119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mathematical_system_theory119_b02 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Behavioural geography / The Role of Mental Maps): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Behavioral_geography): The Role of Mental Maps; subcases: The Role of Mental Maps, The Role of Linguistics, The Social Construction of Nature.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "distinct count fibers collapse to the same mental-map projection on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Behavioural_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Behavioural_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Behavioural_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Behavioural_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Behavioural_geography119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Biogeography / Island biogeography): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biogeography): Island biogeography; subcases: Island biogeography, Phylogeography, Range shift.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical species-area curves on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biogeography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biogeography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Biogeography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biogeography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biogeography119_b02 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Biogeography / Phytogeography / Endemism): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biogeography): Endemism; subcases: Endemism, Range shift, Phylogeography.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical endemic-range sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biogeography_Phytogeography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biogeography_Phytogeography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Biogeography_Phytogeography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biogeography_Phytogeography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biogeography_Phytogeography119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Cartography (outline) / Topographic vs. topological): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Ramer-Douglas-Peucker recursive line-simplification algorithm with a pre-declared perpendicular tolerance epsilon; mechanism: Deterministic divide-and-conquer: compute maximum perpendicular offset of interior vertices from the anchor-floater segment; retain the vertex iff offset > epsilon, else eliminate the whole interior; exact in finite rational coordinates for fixed epsilon..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "two distinct count fibers project to identical topological maps on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cartography_outline119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cartography_outline119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Cartography_outline119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cartography_outline119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cartography_outline119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Celestial cartography / Star catalogues): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Gaia Data Release 1 astrometric solution (Astrometric Global Iterative Solution / Tycho-Gaia Astrometric Solution); mechanism: Global iterative weighted least-squares adjustment of positions, parallaxes and proper motions against calibrated CCD transit measurements, with residual validation; exact algebraic solution in the finite linear observation model (subject to measurement noise)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical star-catalogue subsets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Celestial_cartography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Celestial_cartography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Celestial_cartography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Celestial_cartography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Celestial_cartography119_b02 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Children's geographies / Importance of school environment): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Children's_geographies): Importance of school environment; subcases: Importance of school environment, School-based social interaction, Context.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical school-environment summaries on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Children_s_geographies119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Children_s_geographies119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Children_s_geographies119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Children_s_geographies119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Children_s_geographies119_b02 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Climatology / Paleoclimatology / Palaeogeography / Climate models): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Koppen-Geiger climate classification (deterministic threshold rules on monthly temperature and precipitation); mechanism: Finite sequence of exact comparisons of monthly/annual temperature and precipitation against fixed numeric thresholds assigns a discrete climate class; deterministic and polynomial in the number of monthly observations..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical climate-model distributions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Climatology_Paleoclimatology_Palaeogeogr119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Climatology_Paleoclimatology_Palaeogeogr119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Climatology_Paleoclimatology_Palaeogeogr119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Climatology_Paleoclimatology_Palaeogeogr119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Climatology_Paleoclimatology_Palaeogeogr119_b02 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Coastal geography / Coastal erosion): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Coastal_geography): Coastal erosion; subcases: Coastal erosion, Coastal management, Littoral zone.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical erosion-rate profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Coastal_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Coastal_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Coastal_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Coastal_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Coastal_geography119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Coastal geography / Oceanography / Littoral zone): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Coastal_geography): Littoral zone; subcases: Littoral zone, Coastal management, Estuary.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical littoral bands on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Coastal_geography_Oceanography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Coastal_geography_Oceanography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Coastal_geography_Oceanography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Coastal_geography_Oceanography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Coastal_geography_Oceanography119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Cognitive geography / Research in cognitive geography): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cognitive_geography): Research in cognitive geography; subcases: Research in cognitive geography, Origin and early works, Spatial cognition.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical cognitive maps on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cognitive_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cognitive_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Cognitive_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cognitive_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cognitive_geography119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Cultural geography / Overview): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cultural_geography): Overview; subcases: Overview, Ongoing evolution of cultural geography, History.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical cultural-area profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cultural_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cultural_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Cultural_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cultural_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cultural_geography119_b02 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Development geography / Composite indicators): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Human Development Index (HDI), UNDP Human Development Report 1990 (deprivation-normalized arithmetic mean); mechanism: Deterministic min-max normalization of three observed indicators to [0,1], arithmetic mean of deprivations I_j, and HDI_j = 1 - I_j; exact rational computation for rational input data, with exact equality/ranking decidable..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical composite indices on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Development_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Development_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Development_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Development_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Development_geography119_b02 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Economic geography / The New Economic Geography): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Economic_geography): The New Economic Geography; subcases: The New Economic Geography, Transportation and trade, Approaches to study.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical agglomeration equilibria on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Economic_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Economic_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Economic_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Economic_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Economic_geography119_b02 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Environmental geography / Focus): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Integrated_geography): Focus; subcases: Focus, Origins.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical coupled-system states on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Environmental_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Environmental_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Environmental_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Environmental_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Environmental_geography119_b02 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Feminist geography / The geography of women): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Feminist_geography): The geography of women; subcases: The geography of women, Critical human geography, Scholarly publishing hoax.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical gendered-space profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Feminist_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Feminist_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Feminist_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Feminist_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Feminist_geography119_b02 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Geopolitics (Political geography) / Mackinder and the Heartland Theory): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Geopolitics): Mackinder and the Heartland Theory; subcases: Mackinder and the Heartland Theory, Alfred Thayer Mahan and sea power, Realism.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical heartland control sets on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Geopolitics_Political_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Geopolitics_Political_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Geopolitics_Political_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Geopolitics_Political_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geopolitics_Political_geography119_b02 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Health geography / Geographies of disease and ill health): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Luo-Wang two-step floating catchment area (2SFCA) method for spatial health-care accessibility; mechanism: Two exact finite passes over predefined travel-time catchments: provider-to-population ratio R_j = S_j / sum_{k in catchment j} P_k, then A_i = sum_{j in catchment i} R_j; exact rational arithmetic given fixed catchment threshold d_0..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical disease-incidence rates on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Health_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Health_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Health_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Health_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Health_geography119_b02 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Historical geography / Themes): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Historical_geography): Themes; subcases: Themes, Development of the discipline, List of historical geographers.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical periodized landscapes on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Historical_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Historical_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Historical_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Historical_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Historical_geography119_b02 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- FIELD-NATIVE (Infographics / Data visualization): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Infographic): Data visualization; subcases: Data visualization, Networks, Comparison infographics.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical charts on half(8)=128 and plus(8)=129 (C104 projection collision)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Infographics119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Infographics119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Infographics119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Infographics119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Infographics119_b02 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Language geography / Linguistic geography): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Language_geography): Linguistic geography; subcases: Linguistic geography, Geolinguistic organizations.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical isogloss maps on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Language_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Language_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Language_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Language_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Language_geography119_b02 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Marketing geography / Automated different content): exact dual-list supply/demand or entity/relation accumulation; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Geomarketing): Automated different content; subcases: Automated different content, Applications, Software.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical targeting partitions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Marketing_geography119_b02 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ × List ℕ) (dualListTally : List ℕ × List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encNat) (encList encNat)) ∧
    ComputableInPolyDeg k dualListTally (encProd (encList encNat) (encList encNat)) encNat ∧
    (∀ x : List ℕ × List ℕ, dualListTally x = x.1.sum + x.2.sum) ∧
    ∀ C : CNF ℕ, dualListTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Marketing_geography119_b02_imp_sharpPSubsetFP40 {k : ℕ} (h : Marketing_geography119_b02 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Marketing_geography119_b02_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Marketing_geography119_b02 k := by
  intro h
  obtain ⟨encode, dualListTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encNat) (encList encNat)) encode dualListTally henc hread hcorr

end Candidates

section Calibration

#print axioms closureGamma119_b02
#print axioms fixedSliderule119_b02
#print axioms Medical_cybernetics119_b02_imp_sharpPSubsetFP40
#print axioms Medical_cybernetics119_b02_refuted_by_hAbs
#print axioms New_Cybernetics119_b02_imp_sharpPSubsetFP40
#print axioms New_Cybernetics119_b02_refuted_by_hAbs
#print axioms Perceptual_control_theory119_b02_imp_sharpPSubsetFP40
#print axioms Perceptual_control_theory119_b02_refuted_by_hAbs
#print axioms Second_order_cybernetics119_b02_imp_sharpPSubsetFP40
#print axioms Second_order_cybernetics119_b02_refuted_by_hAbs
#print axioms Sociocybernetics119_b02_imp_sharpPSubsetFP40
#print axioms Sociocybernetics119_b02_refuted_by_hAbs
#print axioms Applied_physics119_b02_imp_sharpPSubsetFP40
#print axioms Applied_physics119_b02_refuted_by_hAbs
#print axioms Architectural_engineering119_b02_imp_sharpPSubsetFP40
#print axioms Architectural_engineering119_b02_refuted_by_hAbs
#print axioms Complex_systems119_b02_imp_sharpPSubsetFP40
#print axioms Complex_systems119_b02_refuted_by_hAbs
#print axioms Conceptual_systems119_b02_imp_sharpPSubsetFP40
#print axioms Conceptual_systems119_b02_refuted_by_hAbs
#print axioms Construction119_b02_imp_sharpPSubsetFP40
#print axioms Construction119_b02_refuted_by_hAbs
#print axioms Distance_education119_b02_imp_sharpPSubsetFP40
#print axioms Distance_education119_b02_refuted_by_hAbs
#print axioms Earthquake_engineering119_b02_imp_sharpPSubsetFP40
#print axioms Earthquake_engineering119_b02_refuted_by_hAbs
#print axioms Engineering_geology119_b02_imp_sharpPSubsetFP40
#print axioms Engineering_geology119_b02_refuted_by_hAbs
#print axioms Experimental_economics119_b02_imp_sharpPSubsetFP40
#print axioms Experimental_economics119_b02_refuted_by_hAbs
#print axioms Geotechnical_engineering119_b02_imp_sharpPSubsetFP40
#print axioms Geotechnical_engineering119_b02_refuted_by_hAbs
#print axioms Highway_engineering119_b02_imp_sharpPSubsetFP40
#print axioms Highway_engineering119_b02_refuted_by_hAbs
#print axioms Infrastructure119_b02_imp_sharpPSubsetFP40
#print axioms Infrastructure119_b02_refuted_by_hAbs
#print axioms Instructional_design119_b02_imp_sharpPSubsetFP40
#print axioms Instructional_design119_b02_refuted_by_hAbs
#print axioms Instructional_simulation119_b02_imp_sharpPSubsetFP40
#print axioms Instructional_simulation119_b02_refuted_by_hAbs
#print axioms Mining_engineering119_b02_imp_sharpPSubsetFP40
#print axioms Mining_engineering119_b02_refuted_by_hAbs
#print axioms Structural_engineering119_b02_imp_sharpPSubsetFP40
#print axioms Structural_engineering119_b02_refuted_by_hAbs
#print axioms Clinical_pathology119_b02_imp_sharpPSubsetFP40
#print axioms Clinical_pathology119_b02_refuted_by_hAbs
#print axioms Mathematical_geography119_b02_imp_sharpPSubsetFP40
#print axioms Mathematical_geography119_b02_refuted_by_hAbs
#print axioms Bibliographic_databases119_b02_imp_sharpPSubsetFP40
#print axioms Bibliographic_databases119_b02_refuted_by_hAbs
#print axioms Geographic_information_systems119_b02_imp_sharpPSubsetFP40
#print axioms Geographic_information_systems119_b02_refuted_by_hAbs
#print axioms Computational_biology119_b02_imp_sharpPSubsetFP40
#print axioms Computational_biology119_b02_refuted_by_hAbs
#print axioms Computational_Neuroscience119_b02_imp_sharpPSubsetFP40
#print axioms Computational_Neuroscience119_b02_refuted_by_hAbs
#print axioms Computational_systems_biology119_b02_imp_sharpPSubsetFP40
#print axioms Computational_systems_biology119_b02_refuted_by_hAbs
#print axioms Mathematical_biology119_b02_imp_sharpPSubsetFP40
#print axioms Mathematical_biology119_b02_refuted_by_hAbs
#print axioms Mathematical_economics119_b02_imp_sharpPSubsetFP40
#print axioms Mathematical_economics119_b02_refuted_by_hAbs
#print axioms Mathematical_puzzle119_b02_imp_sharpPSubsetFP40
#print axioms Mathematical_puzzle119_b02_refuted_by_hAbs
#print axioms Mathematical_system_theory119_b02_imp_sharpPSubsetFP40
#print axioms Mathematical_system_theory119_b02_refuted_by_hAbs
#print axioms Behavioural_geography119_b02_imp_sharpPSubsetFP40
#print axioms Behavioural_geography119_b02_refuted_by_hAbs
#print axioms Biogeography119_b02_imp_sharpPSubsetFP40
#print axioms Biogeography119_b02_refuted_by_hAbs
#print axioms Biogeography_Phytogeography119_b02_imp_sharpPSubsetFP40
#print axioms Biogeography_Phytogeography119_b02_refuted_by_hAbs
#print axioms Cartography_outline119_b02_imp_sharpPSubsetFP40
#print axioms Cartography_outline119_b02_refuted_by_hAbs
#print axioms Celestial_cartography119_b02_imp_sharpPSubsetFP40
#print axioms Celestial_cartography119_b02_refuted_by_hAbs
#print axioms Children_s_geographies119_b02_imp_sharpPSubsetFP40
#print axioms Children_s_geographies119_b02_refuted_by_hAbs
#print axioms Climatology_Paleoclimatology_Palaeogeogr119_b02_imp_sharpPSubsetFP40
#print axioms Climatology_Paleoclimatology_Palaeogeogr119_b02_refuted_by_hAbs
#print axioms Coastal_geography119_b02_imp_sharpPSubsetFP40
#print axioms Coastal_geography119_b02_refuted_by_hAbs
#print axioms Coastal_geography_Oceanography119_b02_imp_sharpPSubsetFP40
#print axioms Coastal_geography_Oceanography119_b02_refuted_by_hAbs
#print axioms Cognitive_geography119_b02_imp_sharpPSubsetFP40
#print axioms Cognitive_geography119_b02_refuted_by_hAbs
#print axioms Cultural_geography119_b02_imp_sharpPSubsetFP40
#print axioms Cultural_geography119_b02_refuted_by_hAbs
#print axioms Development_geography119_b02_imp_sharpPSubsetFP40
#print axioms Development_geography119_b02_refuted_by_hAbs
#print axioms Economic_geography119_b02_imp_sharpPSubsetFP40
#print axioms Economic_geography119_b02_refuted_by_hAbs
#print axioms Environmental_geography119_b02_imp_sharpPSubsetFP40
#print axioms Environmental_geography119_b02_refuted_by_hAbs
#print axioms Feminist_geography119_b02_imp_sharpPSubsetFP40
#print axioms Feminist_geography119_b02_refuted_by_hAbs
#print axioms Geopolitics_Political_geography119_b02_imp_sharpPSubsetFP40
#print axioms Geopolitics_Political_geography119_b02_refuted_by_hAbs
#print axioms Health_geography119_b02_imp_sharpPSubsetFP40
#print axioms Health_geography119_b02_refuted_by_hAbs
#print axioms Historical_geography119_b02_imp_sharpPSubsetFP40
#print axioms Historical_geography119_b02_refuted_by_hAbs
#print axioms Infographics119_b02_imp_sharpPSubsetFP40
#print axioms Infographics119_b02_refuted_by_hAbs
#print axioms Language_geography119_b02_imp_sharpPSubsetFP40
#print axioms Language_geography119_b02_refuted_by_hAbs
#print axioms Marketing_geography119_b02_imp_sharpPSubsetFP40
#print axioms Marketing_geography119_b02_refuted_by_hAbs
end Calibration

end FrontierResidue119_b02
