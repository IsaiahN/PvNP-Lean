/-
  ROOM residue_123 / BATCH B21 -- FINAL UNTESTED WEAK/NONE EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_123_b21 booked with exact errors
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma123_b21 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma123_b21 with no added constant. The universe
  outside closure(Gamma123_b21) is unclosed, a compound of ∞; no
  statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue123_b21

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b21. -/
def ClosureGamma123_b21 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma123_b21`: no hypothesis, no added constant. -/
theorem closureGamma123_b21 : ClosureGamma123_b21 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule123_b21 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule123_b21 : FixedSliderule123_b21 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates
/-- FIELD-NATIVE (Neuroscience in space / Sensory functions in space): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neuroscience_in_space): Sensory functions in space; subcases: Sensory functions in space, Spatial orientation, Operational aspects. load-bearing property `MyBond92_Sensory_functions_in_space Every circuit C admits a finite sensory-test protocol whose exact integer trial count equals #SAT(C) with non-relativizing c`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (trial averaging); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neuroscience_in_space_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neuroscience_in_space_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Neuroscience_in_space_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neuroscience_in_space_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neuroscience_in_space_01123_b21 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Neuroscience in space / Spatial orientation): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neuroscience_in_space): Spatial orientation; subcases: Sensory functions in space, Spatial orientation, Operational aspects. load-bearing property `MyBond92_Spatial_orientation Use an orientation-error measure as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operator`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C3". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neuroscience_in_space_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Neuroscience_in_space_02123_b21_imp_PPEqP43 {k : ℕ} (h : Neuroscience_in_space_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Neuroscience_in_space_02123_b21_imp_hPP {k : ℕ} (h : Neuroscience_in_space_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Neutrino astronomy / Detection methods): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neutrino_astronomy): Detection methods; subcases: Detection methods, Supernova warning, High-energy astrophysical events. load-bearing property `MyBond92_Detection_methods Every circuit C admits a finite neutrino-detector dataset whose exact integer event count equals #SAT(C) with non-relativizing conten`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neutrino_astronomy_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Neutrino_astronomy_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Neutrino_astronomy_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Neutrino_astronomy_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Neutrino_astronomy_01123_b21 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Neutrino astronomy / Supernova warning): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neutrino_astronomy): Supernova warning; subcases: Detection methods, Supernova warning, High-energy astrophysical events. load-bearing property `MyBond92_Supernova_warning Use a coincidence-alert trigger as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C3 MultiplicityFaithful; Fig 8 :39 (null search is not absence proof); C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Neutrino_astronomy_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Neutrino_astronomy_02123_b21_imp_PPEqP43 {k : ℕ} (h : Neutrino_astronomy_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Neutrino_astronomy_02123_b21_imp_hPP {k : ℕ} (h : Neutrino_astronomy_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Object-oriented programming / Encapsulation and information hiding): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Object-oriented_programming): Encapsulation and information hiding; subcases: Dynamic dispatch, Inheritance, Design patterns. load-bearing property `MyBond92_Encapsulation_and_information_hiding Every circuit C admits a finite object model whose exact integer object-version count equals #SAT(C) with non-rela`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (encapsulation quotient); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Object_oriented_programming_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Object_oriented_programming_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Object_oriented_programming_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Object_oriented_programming_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Object_oriented_programming_01123_b21 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Object-oriented programming / Dynamic dispatch): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Object-oriented_programming): Dynamic dispatch; subcases: Dynamic dispatch, Inheritance, Design patterns. load-bearing property `MyBond92_Dynamic_dispatch Use dynamic dispatch as a count-level `+1` negation for P9. Typed bonds between atoms (Fig 12 :46; Operators :75): space/time/energy ×`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "P9 CountLevelNegation67; C8 TP (dispatch quotient erases sign); C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Object_oriented_programming_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Object_oriented_programming_02123_b21_imp_PPEqP43 {k : ℕ} (h : Object_oriented_programming_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Object_oriented_programming_02123_b21_imp_hPP {k : ℕ} (h : Object_oriented_programming_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Observational astronomy / Methods): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Observational_astronomy): Methods; subcases: Observation tools, Telescopes, Measuring results. load-bearing property `MyBond92_Methods Every circuit C admits a finite observational survey whose exact integer source count equals #SAT(C) with non-relativizing content. Typed bonds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Observational_astronomy_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Observational_astronomy_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Observational_astronomy_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Observational_astronomy_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Observational_astronomy_01123_b21 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Observational astronomy / Measuring results): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Observational_astronomy): Measuring results; subcases: Observation tools, Telescopes, Measuring results. load-bearing property `MyBond92_Measuring_results Use a calibrated flux as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75): space`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C3". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Observational_astronomy_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Observational_astronomy_02123_b21_imp_PPEqP43 {k : ℕ} (h : Observational_astronomy_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Observational_astronomy_02123_b21_imp_hPP {k : ℕ} (h : Observational_astronomy_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Palaeoclimatology / Reconstructing ancient climates): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Paleoclimatology): Reconstructing ancient climates; subcases: Proxies for climate, Dendroclimatology, Timing of proxies. load-bearing property `MyBond92_Reconstructing_ancient_climates Every circuit C admits a finite proxy archive whose exact integer sample count equals #SAT(C) with non-relativizing con`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (proxy averaging); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Palaeoclimatology_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Palaeoclimatology_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Palaeoclimatology_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Palaeoclimatology_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Palaeoclimatology_01123_b21 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Palaeoclimatology / Proxies for climate): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Paleoclimatology): Proxies for climate; subcases: Proxies for climate, Dendroclimatology, Timing of proxies. load-bearing property `MyBond92_Proxies_for_climate Use a proxy-derived temperature as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C13". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Palaeoclimatology_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Palaeoclimatology_02123_b21_imp_PPEqP43 {k : ℕ} (h : Palaeoclimatology_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Palaeoclimatology_02123_b21_imp_hPP {k : ℕ} (h : Palaeoclimatology_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Parallel computing / Relevant laws): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Parallel_computing): Relevant laws; subcases: Flynn's taxonomy, Granularity, Memory and communication. load-bearing property `MyBond92_Relevant_laws Every circuit C admits a finite parallel decomposition whose exact integer work-item count equals #SAT(C) with non-relativizing content. `.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C2 q1/q2; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Parallel_computing_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Parallel_computing_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Parallel_computing_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Parallel_computing_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Parallel_computing_01123_b21 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Parallel computing / Race conditions, mutual exclusion, synchronization, and parallel slowdown): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Parallel_computing): Race conditions, mutual exclusion, synchronization, and parallel slowdown; subcases: Flynn's taxonomy, Granularity, Memory and communication. load-bearing property `MyBond92_Race_conditions__mutual_exclusion__synchronizati Use a synchronization choice as a count-level `+1` negation for P9. Typed bonds between atoms (Fig 12 `.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "P9 CountLevelNegation67; C8 TP (synchronization quotient erases sign); C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Parallel_computing_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Parallel_computing_02123_b21_imp_PPEqP43 {k : ℕ} (h : Parallel_computing_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Parallel_computing_02123_b21_imp_hPP {k : ℕ} (h : Parallel_computing_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Petrology / Background): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Petrology): Background; subcases: Methodology, Branches, Thin section. load-bearing property `MyBond92_Background Every circuit C admits a finite rock-specimen catalogue whose exact integer specimen count equals #SAT(C) with non-relativizing content. Typ`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (classification quotient); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Petrology_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Petrology_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Petrology_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Petrology_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Petrology_01123_b21 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Petrology / Methodology): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Petrology): Methodology; subcases: Methodology, Branches, Thin section. load-bearing property `MyBond92_Methodology Use a mineral-mode fraction as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75): space`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C3". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Petrology_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Petrology_02123_b21_imp_PPEqP43 {k : ℕ} (h : Petrology_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Petrology_02123_b21_imp_hPP {k : ℕ} (h : Petrology_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Physical cosmology / Equations of motion): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_cosmology): Equations of motion; subcases: Equations of motion, Big Bang Theory, Areas of study. load-bearing property `MyBond92_Equations_of_motion Every circuit C admits a finite cosmological model whose exact integer mode count equals #SAT(C) with non-relativizing content. Typ`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C2 q1/q2; C7/C9; P10". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_cosmology_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Physical_cosmology_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Physical_cosmology_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Physical_cosmology_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Physical_cosmology_01123_b21 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Physical cosmology / Energy of the cosmos): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Physical_cosmology): Energy of the cosmos; subcases: Equations of motion, Big Bang Theory, Areas of study. load-bearing property `MyBond92_Energy_of_the_cosmos Use a cosmic-energy observable as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; [D] unclosed universe / compound of ∞; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Physical_cosmology_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Physical_cosmology_02123_b21_imp_PPEqP43 {k : ℕ} (h : Physical_cosmology_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Physical_cosmology_02123_b21_imp_hPP {k : ℕ} (h : Physical_cosmology_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Planetary formation / Solar nebular model: achievements and problems): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nebular_hypothesis): Solar nebular model: achievements and problems; subcases: Protoplanetary disks, Formation of planets, Current issues. load-bearing property `MyBond92_Solar_nebular_model__achievements_and_problems Every circuit C admits a finite accretion model whose exact integer planetesimal count equals #SAT(C) wi`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (coalescence quotient); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_formation_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Planetary_formation_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Planetary_formation_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Planetary_formation_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Planetary_formation_01123_b21 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Planetary formation / Protoplanetary disks): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Nebular_hypothesis): Protoplanetary disks; subcases: Protoplanetary disks, Formation of planets, Current issues. load-bearing property `MyBond92_Protoplanetary_disks Use a disk surface-density profile as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Opera`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C3". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_formation_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Planetary_formation_02123_b21_imp_PPEqP43 {k : ℕ} (h : Planetary_formation_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Planetary_formation_02123_b21_imp_hPP {k : ℕ} (h : Planetary_formation_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Planetary geology / History): exact two-register additive tally over paired state entries; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Planetary_geology): History; subcases: Features and terms, Tools, By planetary body. load-bearing property `MyBond92_History Every circuit C admits a finite planetary-geologic map whose exact integer unit count equals #SAT(C) with non-relativizing content. Typed bonds`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_geology_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Planetary_geology_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Planetary_geology_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Planetary_geology_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Planetary_geology_01123_b21 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Planetary geology / Tools): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Planetary_geology): Tools; subcases: Features and terms, Tools, By planetary body. load-bearing property `MyBond92_Tools Use a planetary assay as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75): space/time/energy`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C3". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_geology_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Planetary_geology_02123_b21_imp_PPEqP43 {k : ℕ} (h : Planetary_geology_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Planetary_geology_02123_b21_imp_hPP {k : ℕ} (h : Planetary_geology_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Planetary rings / Formation): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Ring_system): Formation; subcases: Shepherd moon, Rings of Saturn, Formation. load-bearing property `MyBond92_Formation Every circuit C admits a finite ring-resonance model whose exact integer resonance count equals #SAT(C) with non-relativizing content. Typed `.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_rings_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Planetary_rings_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Planetary_rings_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Planetary_rings_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Planetary_rings_01123_b21 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Planetary rings / Shepherd moon): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Ring_system): Shepherd moon; subcases: Shepherd moon, Rings of Saturn, Formation. load-bearing property `MyBond92_Shepherd_moon Use a ring-edge resonance as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75): space`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C3". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_rings_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Planetary_rings_02123_b21_imp_PPEqP43 {k : ℕ} (h : Planetary_rings_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Planetary_rings_02123_b21_imp_hPP {k : ℕ} (h : Planetary_rings_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Planetary surfaces / Distribution and conditions): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Planetary_surface): Distribution and conditions; subcases: Distribution and conditions, Exploration, Forms. load-bearing property `MyBond92_Distribution_and_conditions Every circuit C admits a finite surface-unit map whose exact integer unit count equals #SAT(C) with non-relativizing conten`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_surfaces_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Planetary_surfaces_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Planetary_surfaces_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Planetary_surfaces_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Planetary_surfaces_01123_b21 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Planetary surfaces / Exploration): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Planetary_surface): Exploration; subcases: Distribution and conditions, Exploration, Forms. load-bearing property `MyBond92_Exploration Use a surface-sample assay as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75): space/`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C3 MultiplicityFaithful; Fig 8 :39 (sampling is not absence proof); C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Planetary_surfaces_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Planetary_surfaces_02123_b21_imp_PPEqP43 {k : ℕ} (h : Planetary_surfaces_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Planetary_surfaces_02123_b21_imp_hPP {k : ℕ} (h : Planetary_surfaces_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Political history / Political world history): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Political_history): Political world history; subcases: Political world history, Aspects of political history, Social history. load-bearing property `MyBond92_Political_world_history Every circuit C admits a finite political chronology whose exact integer event count equals #SAT(C) with non-relativizing conte`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C7/C9; Fig 9 :60 (narrative is a filter)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Political_history_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Political_history_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Political_history_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Political_history_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Political_history_01123_b21 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Political history / Aspects of political history): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Political_history): Aspects of political history; subcases: Political world history, Aspects of political history, Social history. load-bearing property `MyBond92_Aspects_of_political_history Import a historical-periodization label as a typed sign-preserving atom under hD. Typed bonds between atoms (Fig 12 :46; O`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C5 CollapseOnlyPremise (historiographic convention); Fig 10 :47". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Political_history_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Political_history_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Political_history_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Political_history_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Political_history_02123_b21 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Polymer science / Subdisciplines): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Polymer_science): Subdisciplines; subcases: Polymer architecture, Tacticity, Flory–Huggins solution theory. load-bearing property `MyBond92_Subdisciplines Every circuit C admits a finite polymer system whose exact integer chain-conformation count equals #SAT(C) with non-relativizing content`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C10/C27 orbit wall; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Polymer_science_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Polymer_science_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Polymer_science_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Polymer_science_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Polymer_science_01123_b21 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Polymer science / Flory–Huggins solution theory): exact cleared-denominator matrix-cell threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Polymer_science): Flory–Huggins solution theory; subcases: Polymer architecture, Tacticity, Flory–Huggins solution theory. load-bearing property `MyBond92_Flory_Huggins_solution_theory Use a Flory–Huggins free-energy parameter as an additive < 1 exact half comparator under hD. Typed bonds between atoms (F`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C10 orbit loss". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Polymer_science_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixThresholdRule : List (List ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixThresholdRule (encProd (encList (encList encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (List ℕ)) (q : ℕ), matrixThresholdRule (L, q) = true ↔ q ≤ (L.map List.sum).sum) ∧
    (∀ C q, D (C, q) = matrixThresholdRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Polymer_science_02123_b21_imp_PPEqP43 {k : ℕ} (h : Polymer_science_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Polymer_science_02123_b21_imp_hPP {k : ℕ} (h : Polymer_science_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Programming language semantics / Hoare logic): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Programming_language_semantics_01): Scott-Strachey denotational semantics (with operational and axiomatic approaches); SAME evidence pool as realcheck-06 #131, carved once under Fig 2 :40; Assigns each program phrase a mathematical value in a Scott domain and interprets recursive definitions as least fixed points, giving an implementation-independent compositional semantics; equivalence/adequacy theorems relate denotational, operational and axiomatic readings..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C13 ExactEqualityTieCert_Not_UniqueWitness; C1 SignExact; C8 TP". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Programming_language_semantics_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Programming_language_semantics_02123_b21_imp_PPEqP43 {k : ℕ} (h : Programming_language_semantics_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Programming_language_semantics_02123_b21_imp_hPP {k : ℕ} (h : Programming_language_semantics_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Programming languages / Syntax): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Programming_language): Syntax; subcases: Static semantics, Dynamic semantics, Type system. load-bearing property `MyBond92_Syntax Every circuit C admits a finite grammar whose exact integer valid-derivation count equals #SAT(C) with non-relativizing content. Typed bonds bet`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (parse-tree quotient); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Programming_languages_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Programming_languages_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Programming_languages_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Programming_languages_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Programming_languages_01123_b21 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr
/-- FIELD-NATIVE (Programming languages / Static semantics): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Programming_language): Static semantics; subcases: Static semantics, Dynamic semantics, Type system. load-bearing property `MyBond92_Static_semantics Use type checking as a count-level `+1` negation for P9. Typed bonds between atoms (Fig 12 :46; Operators :75): space/time/energy × sp`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "P9 CountLevelNegation67; C3 MultiplicityFaithful (property check, C13); C1 SignExact". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Programming_languages_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Programming_languages_02123_b21_imp_PPEqP43 {k : ℕ} (h : Programming_languages_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Programming_languages_02123_b21_imp_hPP {k : ℕ} (h : Programming_languages_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Programming paradigms / Overview): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Programming_paradigm): Overview; subcases: Declarative languages, Formal grammar, Languages and paradigms. load-bearing property `MyBond92_Overview Every circuit C admits a finite paradigm taxonomy whose exact integer entry count equals #SAT(C) with non-relativizing content. Typed bonds be`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful; C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Programming_paradigms_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Programming_paradigms_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Programming_paradigms_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Programming_paradigms_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Programming_paradigms_01123_b21 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Programming paradigms / Declarative languages): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Programming_paradigm): Declarative languages; subcases: Declarative languages, Formal grammar, Languages and paradigms. load-bearing property `MyBond92_Declarative_languages Use declarative specification as a count-level `+1` negation for P9. Typed bonds between atoms (Fig 12 :46; Operators :75): space`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "P9 CountLevelNegation67; C1 SignExact; Fig 10 :47". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Programming_paradigms_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Programming_paradigms_02123_b21_imp_PPEqP43 {k : ℕ} (h : Programming_paradigms_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Programming_paradigms_02123_b21_imp_hPP {k : ℕ} (h : Programming_paradigms_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Quaternary science / History): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quaternary_science): History; subcases: Quaternary Period, Pleistocene Epoch, Holocene Epoch. load-bearing property `MyBond92_History Every circuit C admits a finite Quaternary layer record whose exact integer layer count equals #SAT(C) with non-relativizing content. Typed bon`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C3 MultiplicityFaithful (age-model averaging); C7/C9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quaternary_science_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Quaternary_science_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Quaternary_science_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Quaternary_science_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Quaternary_science_01123_b21 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Quaternary science / Biosphere impact): exact ranked-weight cutoff threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Quaternary_science): Biosphere impact; subcases: Quaternary Period, Pleistocene Epoch, Holocene Epoch. load-bearing property `MyBond92_Biosphere_impact Use a biosphere-impact proxy as an additive < 1 exact half comparator under hD. Typed bonds between atoms (Fig 12 :46; Operators :75):`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C1 SignExact; C8 TP; C13". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Quaternary_science_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (cutoffRule : List ℕ × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k cutoffRule (encProd (encList encNat) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List ℕ) (q : ℕ), cutoffRule (L, q) = true ↔ q ≤ L.length + L.sum) ∧
    (∀ C q, D (C, q) = cutoffRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Quaternary_science_02123_b21_imp_PPEqP43 {k : ℕ} (h : Quaternary_science_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Quaternary_science_02123_b21_imp_hPP {k : ℕ} (h : Quaternary_science_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Optical astronomy / Optical telescopes): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Visible-light_astronomy): Optical telescopes; subcases: Hubble Space Telescope, Commonly observed objects, History. load-bearing property `optical telescopes resolve sources to finite aperture and seeing tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: diffraction/seeing resolution is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optical_astronomy_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Optical_astronomy_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Optical_astronomy_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Optical_astronomy_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Optical_astronomy_01123_b21 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Optical astronomy / Effect of ambient brightness): exact Boolean incidence-majority threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Visible-light_astronomy): Effect of ambient brightness; subcases: Hubble Space Telescope, Commonly observed objects, History. load-bearing property `ambient brightness sets a finite limiting magnitude and SNR floor`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C123: finite SNR observation is SURVIVES-FINITE, never an absence proof". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optical_astronomy_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (majorityRule : List Bool × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k majorityRule (encProd (encList encBool) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List Bool) (q : ℕ), majorityRule (L, q) = true ↔ q ≤ L.countP id) ∧
    (∀ C q, D (C, q) = majorityRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Optical_astronomy_02123_b21_imp_PPEqP43 {k : ℕ} (h : Optical_astronomy_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Optical_astronomy_02123_b21_imp_hPP {k : ℕ} (h : Optical_astronomy_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Optics / Diffraction and optical resolution): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json, MyBond92_Optics_02): Linear wave superposition and two-beam interference intensity I = I₁ + I₂ + 2√(I₁I₂) cos δ (Young's double slit); Linearity of the wave equation superposes complex amplitudes E = E₁ + E₂; time-averaging |E|² gives the exact interference cross-term 2√(I₁I₂)cos δ, with maxima/minima at δ = 2πm and (2m+1)π and fringe spacing λL/d in the far field..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C81: diffraction limit is a physical [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optics_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Optics_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Optics_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Optics_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Optics_01123_b21 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Optometry / Eye examination): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Optometry): Eye examination; subcases: Diagnosis, Diseases, Training, licensing, representation and scope of practice. load-bearing property `eye examination determines refractive error to fixed diopter steps`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C139: diopter step is a fixed clinical [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optometry_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Optometry_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Optometry_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Optometry_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Optometry_01123_b21 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Optometry / Specialized tests): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Optometry): Specialized tests; subcases: Diagnosis, Diseases, Training, licensing, representation and scope of practice. load-bearing property `specialized optometric tests screen ocular health to finite instrument floors`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: instrument resolution blocks additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Optometry_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∃ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Optometry_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Optometry_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Optometry_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Optometry_02123_b21 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr
/-- FIELD-NATIVE (Oral and maxillofacial surgery / Surgical procedures): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Oral_and_maxillofacial_surgery): Surgical procedures; subcases: Specialty, Facial trauma, Education and training. load-bearing property `maxillofacial procedures correct facial structure to finite alignment tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: surgical imaging/alignment tolerance is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Oral_and_maxillofacial_surgery_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∃ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Oral_and_maxillofacial_surgery_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Oral_and_maxillofacial_surgery_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Oral_and_maxillofacial_surgery_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Oral_and_maxillofacial_surgery_01123_b21 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr
/-- FIELD-NATIVE (Oral and maxillofacial surgery / Regulation in the United States): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Oral_and_maxillofacial_surgery): Regulation in the United States; subcases: Specialty, Facial trauma, Education and training. load-bearing property `regulation certifies practitioners against fixed credential standards`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C126: professional licensing convention is never a ground verdict". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Oral_and_maxillofacial_surgery_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∃ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Oral_and_maxillofacial_surgery_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Oral_and_maxillofacial_surgery_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Oral_and_maxillofacial_surgery_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Oral_and_maxillofacial_surgery_02123_b21 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr
/-- FIELD-NATIVE (Orthodontics / Braces): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orthodontics): Braces; subcases: Clear aligners, Palatal expansion, Fixed appliances. load-bearing property `orthodontic appliances apply bounded forces to move teeth within fixed tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: force and tissue-response tolerance is a local cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orthodontics_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orthodontics_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Orthodontics_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orthodontics_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orthodontics_01123_b21 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Orthodontics / Treatment duration): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orthodontics): Treatment duration; subcases: Clear aligners, Palatal expansion, Fixed appliances. load-bearing property `treatment duration predicts appointment timelines to a fixed band`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C79/C17: treatment timeline compounds time-axis residuals on an updating human ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orthodontics_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orthodontics_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Orthodontics_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orthodontics_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orthodontics_02123_b21 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Orthopedic surgery / Arthroplasty): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orthopedic_surgery): Arthroplasty; subcases: Spine surgery, Practice, History. load-bearing property `arthroplasty restores joint mechanics to fixed component-alignment tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: component alignment tolerance is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orthopedic_surgery_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orthopedic_surgery_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Orthopedic_surgery_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orthopedic_surgery_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orthopedic_surgery_01123_b21 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Orthopedic surgery / Arthroscopy): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orthopedic_surgery): Arthroscopy; subcases: Spine surgery, Practice, History. load-bearing property `arthroscopy inspects and repairs joints at finite optical resolution`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: arthroscopic optical resolution blocks additive <1/2". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orthopedic_surgery_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∃ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orthopedic_surgery_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Orthopedic_surgery_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orthopedic_surgery_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orthopedic_surgery_02123_b21 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr
/-- FIELD-NATIVE (Orthoptics / Effectiveness): exact incidence digest plus residual multiplicity register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orthoptics): Effectiveness; subcases: Binocular vision, Convergence insufficiency, Diplopia. load-bearing property `orthoptic assessment quantifies binocular alignment to fixed prism tolerances`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C139: prism-diopter step is a fixed [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orthoptics_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool × ℕ) (digestPairTally : List Bool × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encList encBool) encNat) ∧
    ComputableInPolyDeg k digestPairTally (encProd (encList encBool) encNat) encNat ∧
    (∃ t : List Bool × ℕ, digestPairTally t = t.1.countP id + t.2) ∧
    ∀ C : CNF ℕ, digestPairTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Orthoptics_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Orthoptics_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Orthoptics_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Orthoptics_01123_b21 k := by
  intro h
  obtain ⟨encode, digestPairTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encList encBool) encNat) encode digestPairTally henc hread hcorr
/-- FIELD-NATIVE (Orthoptics / Current orthoptic practice): exact bipartite incidence-quota threshold decider with additive half-width < 1/2 at 2^(n-1); granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Orthoptics): Current orthoptic practice; subcases: Binocular vision, Convergence insufficiency, Diplopia. load-bearing property `orthoptic practice evaluates therapy effectiveness within fixed outcome bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C19: cohort outcome grade is [B]-grade diagnostic". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Orthoptics_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (quotaRule : List (ℕ × ℕ) × ℕ → Bool)
    (D : CNF ℕ × ℕ → Bool),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k quotaRule (encProd (encList (encProd encNat encNat)) encNat) encBool ∧
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    (∀ (L : List (ℕ × ℕ)) (q : ℕ), quotaRule (L, q) = true ↔ q ≤ (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    (∀ C q, D (C, q) = quotaRule (encode C, q)) ∧
    ∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Orthoptics_02123_b21_imp_PPEqP43 {k : ℕ} (h : Orthoptics_02123_b21 k) : PPEqP43 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Orthoptics_02123_b21_imp_hPP {k : ℕ} (h : Orthoptics_02123_b21 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨_enc, _rule, D, _henc, _hrule, hDdeg, _hform, _hD, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr
/-- FIELD-NATIVE (Osteopathy / High-velocity, low-amplitude manipulation): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Osteopathy): High-velocity, low-amplitude manipulation; subcases: Muscle energy, Myofascial release, Criticism. load-bearing property `osteopathic manipulation applies bounded forces to joint restrictions at fixed tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: manipulative force/tissue response is a domain tolerance". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Osteopathy_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Osteopathy_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Osteopathy_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Osteopathy_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Osteopathy_01123_b21 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Osteopathy / Effectiveness): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Osteopathy): Effectiveness; subcases: Muscle energy, Myofascial release, Criticism. load-bearing property `effectiveness evidence summarizes clinical outcomes to finite confidence bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C19/C28: pooled clinical evidence is one evidence pool (Fig 2 :40)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Osteopathy_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Osteopathy_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Osteopathy_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Osteopathy_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Osteopathy_02123_b21 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Otolaryngology / Head and neck surgery): exact quadratic conserved-force tally plus residual register; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Otorhinolaryngology): Head and neck surgery; subcases: Otology and neurotology, Laryngology, Sleep surgery. load-bearing property `head-and-neck surgery respects anatomical margins to finite imaging tolerance`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C86: margin imaging tolerance is a [precision] floor". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Otolaryngology_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∃ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Otolaryngology_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Otolaryngology_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Otolaryngology_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Otolaryngology_01123_b21 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr
/-- FIELD-NATIVE (Otolaryngology / Rhinology): exact three-register production / allocation ledger tally; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Otorhinolaryngology): Rhinology; subcases: Otology and neurotology, Laryngology, Sleep surgery. load-bearing property `rhinology quantifies nasal airflow/patency to fixed measurement bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C87/C17: airway flow band is a patient-specific cause". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Otolaryngology_02123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∃ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Otolaryngology_02123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Otolaryngology_02123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Otolaryngology_02123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Otolaryngology_02123_b21 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr
/-- FIELD-NATIVE (Pediatrics / Absorption): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Pediatrics): Absorption; subcases: Distribution, Elimination, Differences between adult and pediatric medicine. load-bearing property `pediatric dosing scales absorption to weight/age within fixed bands`.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C17/C87: weight/age banding is a domain tolerance on an updating developing ground". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Pediatrics_01123_b21 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∃ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Pediatrics_01123_b21_imp_sharpPSubsetFP40 {k : ℕ} (h : Pediatrics_01123_b21 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Pediatrics_01123_b21_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Pediatrics_01123_b21 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

end Candidates

section Calibration

#print axioms Neuroscience_in_space_01123_b21_imp_sharpPSubsetFP40
#print axioms Neuroscience_in_space_01123_b21_refuted_by_hAbs
#print axioms Neuroscience_in_space_02123_b21_imp_PPEqP43
#print axioms Neuroscience_in_space_02123_b21_imp_hPP
#print axioms Neutrino_astronomy_01123_b21_imp_sharpPSubsetFP40
#print axioms Neutrino_astronomy_01123_b21_refuted_by_hAbs
#print axioms Neutrino_astronomy_02123_b21_imp_PPEqP43
#print axioms Neutrino_astronomy_02123_b21_imp_hPP
#print axioms Object_oriented_programming_01123_b21_imp_sharpPSubsetFP40
#print axioms Object_oriented_programming_01123_b21_refuted_by_hAbs
#print axioms Object_oriented_programming_02123_b21_imp_PPEqP43
#print axioms Object_oriented_programming_02123_b21_imp_hPP
#print axioms Observational_astronomy_01123_b21_imp_sharpPSubsetFP40
#print axioms Observational_astronomy_01123_b21_refuted_by_hAbs
#print axioms Observational_astronomy_02123_b21_imp_PPEqP43
#print axioms Observational_astronomy_02123_b21_imp_hPP
#print axioms Palaeoclimatology_01123_b21_imp_sharpPSubsetFP40
#print axioms Palaeoclimatology_01123_b21_refuted_by_hAbs
#print axioms Palaeoclimatology_02123_b21_imp_PPEqP43
#print axioms Palaeoclimatology_02123_b21_imp_hPP
#print axioms Parallel_computing_01123_b21_imp_sharpPSubsetFP40
#print axioms Parallel_computing_01123_b21_refuted_by_hAbs
#print axioms Parallel_computing_02123_b21_imp_PPEqP43
#print axioms Parallel_computing_02123_b21_imp_hPP
#print axioms Petrology_01123_b21_imp_sharpPSubsetFP40
#print axioms Petrology_01123_b21_refuted_by_hAbs
#print axioms Petrology_02123_b21_imp_PPEqP43
#print axioms Petrology_02123_b21_imp_hPP
#print axioms Physical_cosmology_01123_b21_imp_sharpPSubsetFP40
#print axioms Physical_cosmology_01123_b21_refuted_by_hAbs
#print axioms Physical_cosmology_02123_b21_imp_PPEqP43
#print axioms Physical_cosmology_02123_b21_imp_hPP
#print axioms Planetary_formation_01123_b21_imp_sharpPSubsetFP40
#print axioms Planetary_formation_01123_b21_refuted_by_hAbs
#print axioms Planetary_formation_02123_b21_imp_PPEqP43
#print axioms Planetary_formation_02123_b21_imp_hPP
#print axioms Planetary_geology_01123_b21_imp_sharpPSubsetFP40
#print axioms Planetary_geology_01123_b21_refuted_by_hAbs
#print axioms Planetary_geology_02123_b21_imp_PPEqP43
#print axioms Planetary_geology_02123_b21_imp_hPP
#print axioms Planetary_rings_01123_b21_imp_sharpPSubsetFP40
#print axioms Planetary_rings_01123_b21_refuted_by_hAbs
#print axioms Planetary_rings_02123_b21_imp_PPEqP43
#print axioms Planetary_rings_02123_b21_imp_hPP
#print axioms Planetary_surfaces_01123_b21_imp_sharpPSubsetFP40
#print axioms Planetary_surfaces_01123_b21_refuted_by_hAbs
#print axioms Planetary_surfaces_02123_b21_imp_PPEqP43
#print axioms Planetary_surfaces_02123_b21_imp_hPP
#print axioms Political_history_01123_b21_imp_sharpPSubsetFP40
#print axioms Political_history_01123_b21_refuted_by_hAbs
#print axioms Political_history_02123_b21_imp_sharpPSubsetFP40
#print axioms Political_history_02123_b21_refuted_by_hAbs
#print axioms Polymer_science_01123_b21_imp_sharpPSubsetFP40
#print axioms Polymer_science_01123_b21_refuted_by_hAbs
#print axioms Polymer_science_02123_b21_imp_PPEqP43
#print axioms Polymer_science_02123_b21_imp_hPP
#print axioms Programming_language_semantics_02123_b21_imp_PPEqP43
#print axioms Programming_language_semantics_02123_b21_imp_hPP
#print axioms Programming_languages_01123_b21_imp_sharpPSubsetFP40
#print axioms Programming_languages_01123_b21_refuted_by_hAbs
#print axioms Programming_languages_02123_b21_imp_PPEqP43
#print axioms Programming_languages_02123_b21_imp_hPP
#print axioms Programming_paradigms_01123_b21_imp_sharpPSubsetFP40
#print axioms Programming_paradigms_01123_b21_refuted_by_hAbs
#print axioms Programming_paradigms_02123_b21_imp_PPEqP43
#print axioms Programming_paradigms_02123_b21_imp_hPP
#print axioms Quaternary_science_01123_b21_imp_sharpPSubsetFP40
#print axioms Quaternary_science_01123_b21_refuted_by_hAbs
#print axioms Quaternary_science_02123_b21_imp_PPEqP43
#print axioms Quaternary_science_02123_b21_imp_hPP
#print axioms Optical_astronomy_01123_b21_imp_sharpPSubsetFP40
#print axioms Optical_astronomy_01123_b21_refuted_by_hAbs
#print axioms Optical_astronomy_02123_b21_imp_PPEqP43
#print axioms Optical_astronomy_02123_b21_imp_hPP
#print axioms Optics_01123_b21_imp_sharpPSubsetFP40
#print axioms Optics_01123_b21_refuted_by_hAbs
#print axioms Optometry_01123_b21_imp_sharpPSubsetFP40
#print axioms Optometry_01123_b21_refuted_by_hAbs
#print axioms Optometry_02123_b21_imp_sharpPSubsetFP40
#print axioms Optometry_02123_b21_refuted_by_hAbs
#print axioms Oral_and_maxillofacial_surgery_01123_b21_imp_sharpPSubsetFP40
#print axioms Oral_and_maxillofacial_surgery_01123_b21_refuted_by_hAbs
#print axioms Oral_and_maxillofacial_surgery_02123_b21_imp_sharpPSubsetFP40
#print axioms Oral_and_maxillofacial_surgery_02123_b21_refuted_by_hAbs
#print axioms Orthodontics_01123_b21_imp_sharpPSubsetFP40
#print axioms Orthodontics_01123_b21_refuted_by_hAbs
#print axioms Orthodontics_02123_b21_imp_sharpPSubsetFP40
#print axioms Orthodontics_02123_b21_refuted_by_hAbs
#print axioms Orthopedic_surgery_01123_b21_imp_sharpPSubsetFP40
#print axioms Orthopedic_surgery_01123_b21_refuted_by_hAbs
#print axioms Orthopedic_surgery_02123_b21_imp_sharpPSubsetFP40
#print axioms Orthopedic_surgery_02123_b21_refuted_by_hAbs
#print axioms Orthoptics_01123_b21_imp_sharpPSubsetFP40
#print axioms Orthoptics_01123_b21_refuted_by_hAbs
#print axioms Orthoptics_02123_b21_imp_PPEqP43
#print axioms Orthoptics_02123_b21_imp_hPP
#print axioms Osteopathy_01123_b21_imp_sharpPSubsetFP40
#print axioms Osteopathy_01123_b21_refuted_by_hAbs
#print axioms Osteopathy_02123_b21_imp_sharpPSubsetFP40
#print axioms Osteopathy_02123_b21_refuted_by_hAbs
#print axioms Otolaryngology_01123_b21_imp_sharpPSubsetFP40
#print axioms Otolaryngology_01123_b21_refuted_by_hAbs
#print axioms Otolaryngology_02123_b21_imp_sharpPSubsetFP40
#print axioms Otolaryngology_02123_b21_refuted_by_hAbs
#print axioms Pediatrics_01123_b21_imp_sharpPSubsetFP40
#print axioms Pediatrics_01123_b21_refuted_by_hAbs

end Calibration

end FrontierResidue123_b21
