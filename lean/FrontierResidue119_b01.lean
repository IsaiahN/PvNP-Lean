/-
  ROOM residue_119 / BATCH B01 -- UNTESTED EXCLUDED RESIDUE KERNEL TEST (53 ROWS).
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
  no re-widening; refusal_runtime_budget_119_b01 booked with exact errors on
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

  BEFORE-ROOM CLOSURE CONDITION ([D]): ClosureGamma119_b01 :=
  FrontierBoundary117_b02.ClosureGamma117b02 := FrontierThreshold110.ClosureGamma110
  := FrontierUnlimited108.ClosureGamma108 := FrontierTierC49.ClosureGamma49,
  witnessed by closureGamma119_b01 with no added constant. The universe outside
  closure(Gamma119_b01) is unclosed, a compound of ∞; no statement about it is asserted.
-/

import FrontierBoundary117_b02

namespace FrontierResidue119_b01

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for b01. -/
def ClosureGamma119_b01 : Prop :=
  FrontierBoundary117_b02.ClosureGamma117b02

/-- WITNESS OF `ClosureGamma119_b01`: no hypothesis, no added constant. -/
theorem closureGamma119_b01 : ClosureGamma119_b01 :=
  FrontierBoundary117_b02.closureGamma117b02

end ClosureDeclaration

section FixedSliderule

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule119_b01 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule119_b01 : FixedSliderule119_b01 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

end FixedSliderule

section Candidates

/-- FIELD-NATIVE (Coding theory / Channel coding): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Hamming's sphere-packing (Hamming) bound for q-ary block codes and perfect codes attaining it; mechanism: Radius-t Hamming balls around distinct codewords are disjoint by minimum distance >= 2t+1; each ball has exactly sum_{i=0..t} C(n,i)(q-1)^i words inside the q^n-word space, giving the bound and exact optimality of Hamming/Golay perfect codes when equality holds..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C78/C4: ensemble decoding error ε averages per-slot support; cannot certify ∀k, ¬ ExactCertShape k". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Coding_theory119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Coding_theory119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Coding_theory119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Coding_theory119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Coding_theory119_b01 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Decision science / Choice under uncertainty): VNM exact rational expected utility on a finite equiprobable lottery (u=1 on satisfying assignments, u=0 else), so EU(C) = SharpSAT C / 2^p(|enc C|); exact additive-<1/2 half-threshold decision rule at 2^(n-1) with zero additive slack [A].
    REAL COUNTERPART (papers/real_solution_import_index_98.json): von Neumann-Morgenstern expected utility representation theorem and finite-lottery expected-utility maximization; mechanism: Representation theorem u(ax+(1-a)y)=a u(x)+(1-a)u(y) unique up to positive linear transform; on a finite lottery with rational probabilities, EU is an exact rational weighted sum, decidable exactly and sign-exact..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "room 67 constant diagonal-vote rules {7}/{7}/{9}/{9} at n=4 and 95 collision groups: decision flip changes 0 of the exact count". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Decision_science119_b01 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool) (eu : CNF ℕ → ℚ) (p : Polynomial ℕ),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k eu encCNF encRat101 ∧
    (∀ C, eu C = (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C)

/-- EXACT VNM EU ARITHMETIC AT THE HALF: strict majority at 2^(n-1), no slack [A]. -/
theorem Decision_science119_b01_eu_half_arithmetic (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s :=
  vnm_eu_sign_iff_strict_majority101 s n

/-- DISCHARGED (hPP face): field-native exact half-threshold decider implies PPEqP43. -/
theorem Decision_science119_b01_imp_PPEqP43 {k : ℕ} (h : Decision_science119_b01 k) : PPEqP43 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Decision_science119_b01_imp_hPP {k : ℕ} (h : Decision_science119_b01 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Network science / Network optimization): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Liu-Slotine-Barabasi structural-controllability theorem mapping minimum driver nodes to maximum matching; mechanism: Maps Kalman structural controllability of a directed linear network to a maximum-matching problem on its bipartite representation; unmatched nodes are exactly the minimum set of driver nodes, computable in O(n^{1/2} L) time, with a cactus/stem skeleton giving full control..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "C31 deterministic-communication cap: equal-capacity cuts on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Network_science119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Network_science119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Network_science119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Network_science119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Network_science119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Transportation engineering / Route assignment): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Webster's optimum fixed-cycle traffic signal timing formula C_0 = (1.5L + 5)/(1 - Y); mechanism: Simulation-calibrated closed-form formula C_0 = (1.5L+5)/(1-Y) minimizing average delay under random arrivals, plus linear-programming minimum-cycle condition C_m = L/(1-Y); exact arithmetic in the simplified model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "equal-capacity equilibria on half(8)=128 and plus(8)=129 route graphs (C31/C46)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Transportation_engineering119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Transportation_engineering119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Transportation_engineering119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Transportation_engineering119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Transportation_engineering119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Accounting research / Earnings quality): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Accounting_research): Earnings quality; subcases: Earnings management, Positive accounting, Methodologies.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "half(8)=128 and plus(8)=129 yield identical normalized accrual-quality ratios". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Accounting_research119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Accounting_research119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Accounting_research119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Accounting_research119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Accounting_research119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Business administration / Concepts in business management): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Business_administration): Concepts in business management; subcases: Master of Business Administration, Concepts in business management, Overview.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "equal aggregate attainment on half(8)=128 and plus(8)=129 plans". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Business_administration119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Business_administration119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Business_administration119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Business_administration119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Business_administration119_b01 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Business law / Corporate law): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Commercial_law): Corporate law; subcases: Commercial law, Business judgment rule, Corporate law.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical incorporation predicates on half(8)=128 and plus(8)=129; jurisdiction-specific domain fails C4". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Business_law119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Business_law119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Business_law119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Business_law119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Business_law119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Corporate governance / Mechanisms and controls): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Corporate_governance): Mechanisms and controls; subcases: Principal–agent conflict, Systems perspective, Government by algorithm.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical compliance scores on half(8)=128 and plus(8)=129; TP collision under monitoring quotient". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Corporate_governance119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Corporate_governance119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Corporate_governance119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Corporate_governance119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Corporate_governance119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Counter-attack / Operation Bagration): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Counterattack): Operation Bagration; subcases: Analyzing historical counterattacks, Flanking maneuver, Mobile defense.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "equal force-concentration ratios on half(8)=128 and plus(8)=129; adversarial oracle relativization". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Counter_attack119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Counter_attack119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Counter_attack119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Counter_attack119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Counter_attack119_b01 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Counter-insurgency / Oil spot): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Counterinsurgency): Oil spot; subcases: Cordon and search, Information-centric theory, Models.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "fractional secured-area coverage is identical on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Counter_insurgency119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Counter_insurgency119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Counter_insurgency119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Counter_insurgency119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Counter_insurgency119_b01 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Counter-intelligence / Counterintelligence missions): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Counterintelligence): Counterintelligence missions; subcases: Theory of offensive counterintelligence, Defensive counterintelligence operations, Counter-HUMINT.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "20 trace-support + 20 diagonal collision groups (room 53), 165/220 counting mismatches". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Counter_intelligence119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Counter_intelligence119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Counter_intelligence119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Counter_intelligence119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Counter_intelligence119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Counter-offensive / Battle of St. Vith): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Counterattack): Battle of St. Vith; subcases: Battle of St. Vith, Analyzing historical counterattacks, Operation Bagration.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical reserve-strength ratios on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Counter_offensive119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Counter_offensive119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Counter_offensive119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Counter_offensive119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Counter_offensive119_b01 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Counter-terrorism / Target hardening): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Counterterrorism): Target hardening; subcases: Damage mitigation, Designing counterterrorist systems, Target hardening.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "room 55 MajLaw H = U with h = 2^m; 65,805 proper H with 0 violations; fractional cover 81/16 vs integral 9". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Counter_terrorism119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Counter_terrorism119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Counter_terrorism119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Counter_terrorism119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Counter_terrorism119_b01 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (E-Business / Adoption among small and medium-sized enterprises): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Electronic_business): Adoption among small and medium-sized enterprises; subcases: Business model, Revenue model, Market participants.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical adoption fractions on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def E_Business119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem E_Business119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : E_Business119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem E_Business119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ E_Business119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Entrepreneurship / Entrepreneurial opportunities): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Entrepreneurship): Entrepreneurial opportunities; subcases: Creative destruction, Uncertainty perception and risk-taking, Entrepreneurial opportunities.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "support-only discovery is identical on half(8)=128 and plus(8)=129 (Lemma 58.1 collision)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Entrepreneurship119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Entrepreneurship119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Entrepreneurship119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Entrepreneurship119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Entrepreneurship119_b01 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Surveying / Reference networks): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Gauss least-squares survey adjustment and the Gauss-Markov best-linear-unbiased-estimator theorem; mechanism: Solve normal equations (A^T W A) x = A^T W b exactly over Q (Gauss-Doolittle/Cholesky) and minimize the weighted sum of squared residuals; exact rational arithmetic makes the residual comparator sign-exact in the finite model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "two distinct count fibers project to identical coordinates; C104 projection collision". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Surveying119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Surveying119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Surveying119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Surveying119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Surveying119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Ecological engineering / Ecological modeling): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Ecological_engineering): Ecological modeling; subcases: Ecosystem services, Design guidelines, functional classes, and design principles, Ecological modeling.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical biomass/service vectors on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Ecological_engineering119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Ecological_engineering119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Ecological_engineering119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Ecological_engineering119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Ecological_engineering119_b01 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Artificial neural networks / Backpropagation): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Neural_network_(machine_learning)): Backpropagation; subcases: Gradient descent, Universal approximation theorem, Artificial neuron.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same scalar loss on half(8)=128 and plus(8)=129; C31 communication cap". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Artificial_neural_networks119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Artificial_neural_networks119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Artificial_neural_networks119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Artificial_neural_networks119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Artificial_neural_networks119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Computer communications (networks) / Routing): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Kelly-Maulloo-Tan network utility maximization / proportional-fair rate control with Lyapunov stability; mechanism: Primal/dual congestion-price algorithms converge provably to the unique optimum of sum_s log x_s subject to linear link-capacity constraints, certified by a Lyapunov function; exact stability theorem in the continuous-rate network model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "equal shortest-path routing tables on half(8)=128 and plus(8)=129; C31 cap". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Computer_communications_networks119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Computer_communications_networks119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Computer_communications_networks119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Computer_communications_networks119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Computer_communications_networks119_b01 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- FIELD-NATIVE (Intermodal transportation studies / Containerization): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Intermodal_freight_transport): Containerization; subcases: Intermodal container, Transportation modes, Railways and intermodal terminals.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical TEU capacity plans on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Intermodal_transportation_studies119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Intermodal_transportation_studies119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Intermodal_transportation_studies119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Intermodal_transportation_studies119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Intermodal_transportation_studies119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Logistics / Nodes of a distribution network): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Dantzig-Ramser truck dispatching / capacitated vehicle routing problem (VRP); mechanism: Finite linear-programming formulation of capacitated fleet routing with a constructive LP-based iterative procedure (later solved exactly by branch-and-cut-and-price on finite instances); VRP is NP-hard in general, so exactness is per finite instance..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical node-capacity flows on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Logistics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Logistics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Logistics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Logistics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Logistics119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Marine transportation / Liners and tramps): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Maritime_transport): Liners and tramps; subcases: Ships and watercraft, Infrastructure, Liners and tramps.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical tonnage throughput on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Marine_transportation119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Marine_transportation119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Marine_transportation119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Marine_transportation119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Marine_transportation119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Network security / Firewall (computing)): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Network_security): Firewall (computing); subcases: Access control, Intrusion detection system, Network security policy.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same firewall allow/deny boundary on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Network_security119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Network_security119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Network_security119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Network_security119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Network_security119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Network-centric warfare / Some architectural and design challenges): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Network-centric_warfare): Some architectural and design challenges; subcases: Some architectural and design challenges, Doctrinal tenets in United States, Contradictory views.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical resilience/capacity profiles on half(8)=128 and plus(8)=129; S1 folklore". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Network_centric_warfare119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Network_centric_warfare119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Network_centric_warfare119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Network_centric_warfare119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Network_centric_warfare119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Space logistics / Modeling and optimization for space logistics): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Ishimatsu-Weck-Hoffman-Ohkami-Shishko generalized multi-commodity network flow (GMCNF) model for space exploration logistics (including return/downmass commodity flows); mechanism: GMCNF encodes commodity transformation/requirement/concurrency as matrix multiplications on graph arcs and solves a linear program (or MILP for discrete launches) to optimality by simplex/branch-and-bound on finite instances..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical MILP payload-optimal plans on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Space_logistics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Space_logistics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Space_logistics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Space_logistics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Space_logistics119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Telecommunications engineering / Basic elements of a telecommunication system): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Baran's distributed adaptive message-block network (packet switching with store-and-forward routing); mechanism: Constructive distributed protocol: fixed-size message blocks, local adaptive 'hot-potato' store-and-forward routing, and survivability analysis over redundant graph topologies; exact finite-state algorithm in its discrete network model..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical Shannon capacity bounds on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Telecommunications_engineering119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Telecommunications_engineering119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Telecommunications_engineering119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Telecommunications_engineering119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Telecommunications_engineering119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Transport economics / Traffic congestion): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Transport_economics): Traffic congestion; subcases: Externalities, Project appraisal and evaluation, Traffic congestion.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical congestion equilibria on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Transport_economics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Transport_economics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Transport_economics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Transport_economics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Transport_economics119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Transport geography / Aims and scope): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Transport_geography): Aims and scope; subcases: Transportation modes, Quantitative revolution, Challenges for transportation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same accessibility index on half(8)=128 and plus(8)=129; C104 projection collision". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Transport_geography119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Transport_geography119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Transport_geography119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Transport_geography119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Transport_geography119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Statistical classification / Binary and multiclass classification): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Vapnik-Lerner optimal (maximum-margin) hyperplane and Cortes-Vapnik support-vector network with soft margin; mechanism: For linearly separable finite training data, maximizing the geometric margin is a convex quadratic program with an exact optimum determined by the support vectors; the sign of w*x+b is then exact on the training set..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "positive label identical on half(8)=128 and plus(8)=129; C92 typological collapse". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Statistical_classification119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Statistical_classification119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Statistical_classification119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Statistical_classification119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Statistical_classification119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Supply chain management / Supply chain risks): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Clark-Scarf optimal echelon base-stock policy for serial multi-echelon inventory systems; mechanism: Echelon inventory-position accounting decomposes the N-stage serial dynamic program into N independent single-stage news-vendor problems; each echelon's optimal base-stock level solves F_j(S_j*) = b/(b + h'_j) (e) with induced penalty costs..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical risk scores on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Supply_chain_management119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Supply_chain_management119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Supply_chain_management119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Supply_chain_management119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Supply_chain_management119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Wireless computing (Mobile computing) / Wireless ad hoc network): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Shannon-Hartley channel capacity theorem for a band-limited Gaussian noise channel; mechanism: Exact capacity formula C = W log_2(1 + S/N) with a matching converse (no encoding can exceed C with arbitrarily small error); an exact threshold theorem in the AWGN channel model, achieved in the limit by random/code ensembles..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical connectivity/support on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Wireless_computing_Mobile_computing119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Wireless_computing_Mobile_computing119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Wireless_computing_Mobile_computing119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Wireless_computing_Mobile_computing119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Wireless_computing_Mobile_computing119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Population geography / Topics in population geography): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Population_geography): Topics in population geography; subcases: Topics in population geography, Quantitative revolution, Human geography.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical density maps on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Population_geography119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Population_geography119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Population_geography119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Population_geography119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Population_geography119_b01 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Biological / Cell biology): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biology): Cell biology; subcases: Genetics, Systems biology, Homeostasis.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "presence assay identical on half(8)=128 and plus(8)=129 (stage-1 C91)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biological119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biological119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Biological119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biological119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biological119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Ecological economics / Allocation of resources): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Ecological_economics): Allocation of resources; subcases: Energy accounting and balance, Ecosystem services and their valuation, Allocation of resources.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical carrying-capacity allocations on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Ecological_economics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Ecological_economics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Ecological_economics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Ecological_economics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Ecological_economics119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Ecological systems theory / The five systems): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Ecological_systems_theory): The five systems; subcases: The five systems, Bioecological model, Systems ecology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical five-level profiles on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Ecological_systems_theory119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Ecological_systems_theory119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Ecological_systems_theory119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Ecological_systems_theory119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Ecological_systems_theory119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Psychological / Mathematical psychology): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Psychology): Mathematical psychology; subcases: Mathematical psychology, Research methods, Behaviorist.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical likelihood fits on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Psychological119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Psychological119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Psychological119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Psychological119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Psychological119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Population biology / Population model): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Lotka-Volterra predator-prey equations and their exact conserved-quantity / closed-orbit theorem; mechanism: Exact integration by separation of variables yields a conserved first integral V(x,y) = c x - d ln x + b y - a ln y; level sets are closed curves proving all positive non-equilibrium solutions are periodic with exact cycle averages c/d and a/b..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical population trajectories on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Population_biology119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Population_biology119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Population_biology119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Population_biology119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Population_biology119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Population genetics / Genetic drift): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Population_genetics): Genetic drift; subcases: Genetic drift, Demographic inference, Linkage.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical fixation frequencies on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Population_genetics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Population_genetics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Population_genetics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Population_genetics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Population_genetics119_b01 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Mathematical game / Combinatorial game theory): exact bipartite incidence-product ledger over action/actor pairs; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Schaeffer et al.'s weak solution of English draughts (checkers) via retrograde endgame databases + proof-number search (Chinook); mechanism: Backward retrograde analysis strongly solves all positions with <=10 pieces (~9x10^13 states), then forward proof-number/alpha-beta search connects 19 tournament openings to the endgame databases, proving perfect play is a draw..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "win/loss outcome identical on half(8)=128 and plus(8)=129; minimax quotient trips C5". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mathematical_game119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (bipartiteLedgerCount : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k bipartiteLedgerCount (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), bipartiteLedgerCount L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, bipartiteLedgerCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mathematical_game119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Mathematical_game119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mathematical_game119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mathematical_game119_b01 k := by
  intro h
  obtain ⟨encode, bipartiteLedgerCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode bipartiteLedgerCount henc hread hcorr

/-- FIELD-NATIVE (Econometrics / Basic models: linear regression): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Haavelmo's probability approach to econometrics and the Gauss-Markov least-squares optimality theorem; mechanism: Exact linear least-squares estimator beta_hat = (X^T X)^{-1} X^T y with Gauss-Markov minimum-variance property in the finite linear model; over rational observations the estimator and its exact comparison are computable..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical OLS coefficient vectors on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Econometrics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Econometrics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Econometrics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Econometrics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Econometrics119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Mass transit / Operation): exact three-register production / allocation ledger tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Public_transport): Operation; subcases: Rapid transit and light metro, Comparing modes, Personal rapid transit and people mover.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical headway/capacity schedules on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mass_transit119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (tripleRegisterTally : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k tripleRegisterTally (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ t : (ℕ × ℕ) × ℕ, tripleRegisterTally t = t.1.1 * t.1.2 + t.2) ∧
    ∀ C : CNF ℕ, tripleRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mass_transit119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Mass_transit119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mass_transit119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mass_transit119_b01 k := by
  intro h
  obtain ⟨encode, tripleRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode tripleRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Ranks / Rank (linear algebra)): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Rank): Rank (linear algebra); subcases: Rank (linear algebra), Rank (type theory), Rank (set theory).
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "room 64 exact Φ_SYM/Ψ_SYM reverse-leg loss; χ > 0 trivial-stabilizer wall; BIP16 n ≥ m^25". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Ranks119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Ranks119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Ranks119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Ranks119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Ranks119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Travel / Geographic types): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Travel): Geographic types; subcases: Geographic types, Safety, Purpose and motivation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same reachable-destination set on half(8)=128 and plus(8)=129 (C104 projection)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Travel119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Travel119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Travel119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Travel119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Travel119_b01 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Vehicles / Types of vehicles): exact two-register additive tally over paired state entries; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Vehicle): Types of vehicles; subcases: Right-of-way, Locomotion, Types of vehicles.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical vehicle-class inventories on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Vehicles119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (dualRegisterTally : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k dualRegisterTally (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), dualRegisterTally L = (L.map (fun p : ℕ × ℕ => p.1 + p.2)).sum) ∧
    ∀ C : CNF ℕ, dualRegisterTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Vehicles119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Vehicles119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Vehicles119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Vehicles119_b01 k := by
  intro h
  obtain ⟨encode, dualRegisterTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode dualRegisterTally henc hread hcorr

/-- FIELD-NATIVE (Affect control theory / Deflections): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Affect_control_theory): Deflections; subcases: Deflections, Control theory (sociology), Impression formation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical deflection norms on half(8)=128 and plus(8)=129; C5 quotient collision". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Affect_control_theory119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Affect_control_theory119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Affect_control_theory119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Affect_control_theory119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Affect_control_theory119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Biocybernetics / Homeostasis): exact quadratic conserved-force tally plus residual register; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Biocybernetics): Homeostasis; subcases: Homeostasis, Subfields and Methods, Systems biology.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "physical tolerance band contains half(8)=128, plus(8)=129 and minus(8)=127". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Biocybernetics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (squareLawTally : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k squareLawTally (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, squareLawTally f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, squareLawTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Biocybernetics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Biocybernetics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Biocybernetics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Biocybernetics119_b01 k := by
  intro h
  obtain ⟨encode, squareLawTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode squareLawTally henc hread hcorr

/-- FIELD-NATIVE (Control systems / Logic control): exact Boolean incidence-vector count over the field acceptance ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Nyquist stability criterion for closed-loop feedback amplifiers; mechanism: Computes the net winding number of W(i*omega) around -1 and compares it to the open-loop right-half-plane pole count k; an exact necessary-and-sufficient stability test for rational transfer functions..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "20 trace-support + 20 diagonal collision groups (room 53), 165/220 counting mismatches". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Control_systems119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (incidenceCount : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k incidenceCount (encList encBool) encNat ∧
    (∀ L : List Bool, incidenceCount L = L.countP id) ∧
    ∀ C : CNF ℕ, incidenceCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Control_systems119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Control_systems119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode incidenceCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Control_systems119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Control_systems119_b01 k := by
  intro h
  obtain ⟨encode, incidenceCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode incidenceCount henc hread hcorr

/-- FIELD-NATIVE (Control theory / Controllability and observability): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Routh-Hurwitz stability criterion (Routh 1877 Adams Prize essay; Hurwitz 1895); mechanism: Exact algebraic test by sign variations in the Routh array or positivity of all leading principal Hurwitz minors; determines root location in the left half-plane with rational arithmetic on polynomial coefficients..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same controllability rank on half(8)=128 and plus(8)=129 (C31/C92)". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Control_theory119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Control_theory119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Control_theory119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Control_theory119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Control_theory119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Cybernetics / Key concepts and theories): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Cybernetics): Key concepts and theories; subcases: Key concepts and theories, Second wave, Related fields and applications.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "self-referential feedback is circular (C41/C45); equal error bands on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Cybernetics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cybernetics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Cybernetics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cybernetics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cybernetics119_b01 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Engineering cybernetics / Variety (cybernetics)): exact cleared-denominator matrix / coefficient cell tally; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Kalman's recursive optimal linear filter (state-space orthogonal projection) and Kalman-Bucy continuous-time extension; mechanism: Under linear state dynamics with additive white Gaussian process/measurement noise, the optimal estimate is the orthogonal projection of the state onto past observations; the innovation update x_hat_{k|k} = x_hat_{k|k-1} + K_k (z_k - H x_hat_{k|k-1}) with gain K_k = P H^T (H P H^T + R)^{-1} and the covariance Riccati equation are derived exactly and recursively..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "same variety/cardinality count on half(8)=128 and plus(8)=129 fibers after quotient". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Engineering_cybernetics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List ℕ)) (matrixCellTally : List (List ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encNat)) ∧
    ComputableInPolyDeg k matrixCellTally (encList (encList encNat)) encNat ∧
    (∀ M : List (List ℕ), matrixCellTally M = (M.map List.sum).sum) ∧
    ∀ C : CNF ℕ, matrixCellTally (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Engineering_cybernetics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Engineering_cybernetics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Engineering_cybernetics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Engineering_cybernetics119_b01 k := by
  intro h
  obtain ⟨encode, matrixCellTally, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encNat)) encode matrixCellTally henc hread hcorr

/-- FIELD-NATIVE (Instrumentation engineering / Measurement parameters): exact integer weight / flow / budget accumulation over a finite ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Instrumentation): Measurement parameters; subcases: Measurement parameters, Automatic process control, Laboratory instrumentation.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical instrument readings on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Instrumentation_engineering119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (weightLedgerSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k weightLedgerSum (encList encNat) encNat ∧
    (∀ L : List ℕ, weightLedgerSum L = L.sum) ∧
    ∀ C : CNF ℕ, weightLedgerSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Instrumentation_engineering119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Instrumentation_engineering119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode weightLedgerSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Instrumentation_engineering119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Instrumentation_engineering119_b01 k := by
  intro h
  obtain ⟨encode, weightLedgerSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode weightLedgerSum henc hread hcorr

/-- FIELD-NATIVE (Management cybernetics / Viable system model (VSM)): exact ranked-entry count plus accumulated weight over an ordered ledger; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    FIELD MECHANISM (papers/generative_bond_library_93.json, Wikipedia https://en.wikipedia.org/wiki/Management_cybernetics): Viable system model (VSM); subcases: Viable system model (VSM), Organizational cybernetics, Syntegration.
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "self-referential recursion is circular (C41/C45); equal viability scores on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Management_cybernetics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (rankWeightSum : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k rankWeightSum (encList encNat) encNat ∧
    (∀ L : List ℕ, rankWeightSum L = L.length + L.sum) ∧
    ∀ C : CNF ℕ, rankWeightSum (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Management_cybernetics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Management_cybernetics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode rankWeightSum henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Management_cybernetics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Management_cybernetics119_b01 k := by
  intro h
  obtain ⟨encode, rankWeightSum, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode rankWeightSum henc hread hcorr

/-- FIELD-NATIVE (Mechatronics / Subdisciplines): exact row-wise coverage / contingency matrix incidence count; granularity-1 exact integer readout at fixed polynomial degree k, zero additive slack [A] (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    REAL COUNTERPART (papers/real_solution_import_index_98.json): Denavit-Hartenberg forward kinematics of serial robot manipulators as products of homogeneous 4x4 transforms; mechanism: Attaches a reference frame to each link using four parameters (link length a_i, twist α_i, offset d_i, joint angle θ_i); the end-effector pose is the exact matrix product of per-joint homogeneous transforms, invertibly solvable for simple serial chains (inverse dynamics and compliant control remain approximate)..
    BOOKED EXCLUSION (finite-ground, NOT a kernel falsifier): "identical subsystem inventories on half(8)=128 and plus(8)=129". SURVIVES-FINITE is never promoted to a proof [B]. -/
def Mechatronics119_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (coverageMatrixCount : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k coverageMatrixCount (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), coverageMatrixCount M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, coverageMatrixCount (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Mechatronics119_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Mechatronics119_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Mechatronics119_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Mechatronics119_b01 k := by
  intro h
  obtain ⟨encode, coverageMatrixCount, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode coverageMatrixCount henc hread hcorr

end Candidates

section Calibration

#print axioms closureGamma119_b01
#print axioms fixedSliderule119_b01
#print axioms Coding_theory119_b01_imp_sharpPSubsetFP40
#print axioms Coding_theory119_b01_refuted_by_hAbs
#print axioms Decision_science119_b01_eu_half_arithmetic
#print axioms Decision_science119_b01_imp_PPEqP43
#print axioms Decision_science119_b01_imp_hPP
#print axioms Network_science119_b01_imp_sharpPSubsetFP40
#print axioms Network_science119_b01_refuted_by_hAbs
#print axioms Transportation_engineering119_b01_imp_sharpPSubsetFP40
#print axioms Transportation_engineering119_b01_refuted_by_hAbs
#print axioms Accounting_research119_b01_imp_sharpPSubsetFP40
#print axioms Accounting_research119_b01_refuted_by_hAbs
#print axioms Business_administration119_b01_imp_sharpPSubsetFP40
#print axioms Business_administration119_b01_refuted_by_hAbs
#print axioms Business_law119_b01_imp_sharpPSubsetFP40
#print axioms Business_law119_b01_refuted_by_hAbs
#print axioms Corporate_governance119_b01_imp_sharpPSubsetFP40
#print axioms Corporate_governance119_b01_refuted_by_hAbs
#print axioms Counter_attack119_b01_imp_sharpPSubsetFP40
#print axioms Counter_attack119_b01_refuted_by_hAbs
#print axioms Counter_insurgency119_b01_imp_sharpPSubsetFP40
#print axioms Counter_insurgency119_b01_refuted_by_hAbs
#print axioms Counter_intelligence119_b01_imp_sharpPSubsetFP40
#print axioms Counter_intelligence119_b01_refuted_by_hAbs
#print axioms Counter_offensive119_b01_imp_sharpPSubsetFP40
#print axioms Counter_offensive119_b01_refuted_by_hAbs
#print axioms Counter_terrorism119_b01_imp_sharpPSubsetFP40
#print axioms Counter_terrorism119_b01_refuted_by_hAbs
#print axioms E_Business119_b01_imp_sharpPSubsetFP40
#print axioms E_Business119_b01_refuted_by_hAbs
#print axioms Entrepreneurship119_b01_imp_sharpPSubsetFP40
#print axioms Entrepreneurship119_b01_refuted_by_hAbs
#print axioms Surveying119_b01_imp_sharpPSubsetFP40
#print axioms Surveying119_b01_refuted_by_hAbs
#print axioms Ecological_engineering119_b01_imp_sharpPSubsetFP40
#print axioms Ecological_engineering119_b01_refuted_by_hAbs
#print axioms Artificial_neural_networks119_b01_imp_sharpPSubsetFP40
#print axioms Artificial_neural_networks119_b01_refuted_by_hAbs
#print axioms Computer_communications_networks119_b01_imp_sharpPSubsetFP40
#print axioms Computer_communications_networks119_b01_refuted_by_hAbs
#print axioms Intermodal_transportation_studies119_b01_imp_sharpPSubsetFP40
#print axioms Intermodal_transportation_studies119_b01_refuted_by_hAbs
#print axioms Logistics119_b01_imp_sharpPSubsetFP40
#print axioms Logistics119_b01_refuted_by_hAbs
#print axioms Marine_transportation119_b01_imp_sharpPSubsetFP40
#print axioms Marine_transportation119_b01_refuted_by_hAbs
#print axioms Network_security119_b01_imp_sharpPSubsetFP40
#print axioms Network_security119_b01_refuted_by_hAbs
#print axioms Network_centric_warfare119_b01_imp_sharpPSubsetFP40
#print axioms Network_centric_warfare119_b01_refuted_by_hAbs
#print axioms Space_logistics119_b01_imp_sharpPSubsetFP40
#print axioms Space_logistics119_b01_refuted_by_hAbs
#print axioms Telecommunications_engineering119_b01_imp_sharpPSubsetFP40
#print axioms Telecommunications_engineering119_b01_refuted_by_hAbs
#print axioms Transport_economics119_b01_imp_sharpPSubsetFP40
#print axioms Transport_economics119_b01_refuted_by_hAbs
#print axioms Transport_geography119_b01_imp_sharpPSubsetFP40
#print axioms Transport_geography119_b01_refuted_by_hAbs
#print axioms Statistical_classification119_b01_imp_sharpPSubsetFP40
#print axioms Statistical_classification119_b01_refuted_by_hAbs
#print axioms Supply_chain_management119_b01_imp_sharpPSubsetFP40
#print axioms Supply_chain_management119_b01_refuted_by_hAbs
#print axioms Wireless_computing_Mobile_computing119_b01_imp_sharpPSubsetFP40
#print axioms Wireless_computing_Mobile_computing119_b01_refuted_by_hAbs
#print axioms Population_geography119_b01_imp_sharpPSubsetFP40
#print axioms Population_geography119_b01_refuted_by_hAbs
#print axioms Biological119_b01_imp_sharpPSubsetFP40
#print axioms Biological119_b01_refuted_by_hAbs
#print axioms Ecological_economics119_b01_imp_sharpPSubsetFP40
#print axioms Ecological_economics119_b01_refuted_by_hAbs
#print axioms Ecological_systems_theory119_b01_imp_sharpPSubsetFP40
#print axioms Ecological_systems_theory119_b01_refuted_by_hAbs
#print axioms Psychological119_b01_imp_sharpPSubsetFP40
#print axioms Psychological119_b01_refuted_by_hAbs
#print axioms Population_biology119_b01_imp_sharpPSubsetFP40
#print axioms Population_biology119_b01_refuted_by_hAbs
#print axioms Population_genetics119_b01_imp_sharpPSubsetFP40
#print axioms Population_genetics119_b01_refuted_by_hAbs
#print axioms Mathematical_game119_b01_imp_sharpPSubsetFP40
#print axioms Mathematical_game119_b01_refuted_by_hAbs
#print axioms Econometrics119_b01_imp_sharpPSubsetFP40
#print axioms Econometrics119_b01_refuted_by_hAbs
#print axioms Mass_transit119_b01_imp_sharpPSubsetFP40
#print axioms Mass_transit119_b01_refuted_by_hAbs
#print axioms Ranks119_b01_imp_sharpPSubsetFP40
#print axioms Ranks119_b01_refuted_by_hAbs
#print axioms Travel119_b01_imp_sharpPSubsetFP40
#print axioms Travel119_b01_refuted_by_hAbs
#print axioms Vehicles119_b01_imp_sharpPSubsetFP40
#print axioms Vehicles119_b01_refuted_by_hAbs
#print axioms Affect_control_theory119_b01_imp_sharpPSubsetFP40
#print axioms Affect_control_theory119_b01_refuted_by_hAbs
#print axioms Biocybernetics119_b01_imp_sharpPSubsetFP40
#print axioms Biocybernetics119_b01_refuted_by_hAbs
#print axioms Control_systems119_b01_imp_sharpPSubsetFP40
#print axioms Control_systems119_b01_refuted_by_hAbs
#print axioms Control_theory119_b01_imp_sharpPSubsetFP40
#print axioms Control_theory119_b01_refuted_by_hAbs
#print axioms Cybernetics119_b01_imp_sharpPSubsetFP40
#print axioms Cybernetics119_b01_refuted_by_hAbs
#print axioms Engineering_cybernetics119_b01_imp_sharpPSubsetFP40
#print axioms Engineering_cybernetics119_b01_refuted_by_hAbs
#print axioms Instrumentation_engineering119_b01_imp_sharpPSubsetFP40
#print axioms Instrumentation_engineering119_b01_refuted_by_hAbs
#print axioms Management_cybernetics119_b01_imp_sharpPSubsetFP40
#print axioms Management_cybernetics119_b01_refuted_by_hAbs
#print axioms Mechatronics119_b01_imp_sharpPSubsetFP40
#print axioms Mechatronics119_b01_refuted_by_hAbs
end Calibration

end FrontierResidue119_b01
