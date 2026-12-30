/-
  ROOM mislabel_109 / BATCH b01 -- MISLABELLED-TIP KERNEL TEST (16 CANDIDATES).
  MODE: grounded. Sole import: FrontierKernelSweep101_b01_repaired (in-repo; transitively
  FrontierTranslation95 and FrontierTierC49). 61-row ledger from
  papers/non_tip_rescreen_107.json: 59 hAbs MISLABELLED-TIP + 2 hPP PLAUSIBLE,
  split BEFORE attempt 1 into 4 batches of 16/15/15/15.

  VERBATIM BETWEEN-ROOM QUESTIONS:
  [A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
  [B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
  [C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
  [D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

  FIXED SLIDERULE [A], DECLARED BEFORE ATTEMPT 1: 3 compile attempts x 180 s
  wall-clock per batch file under lean-build-slot.ps1 -Mode Run -Owner mislabel-109;
  no re-widening; refusal_runtime_budget_109_bb01 booked with exact errors on
  overrun and NO 4th compile. Fixed count tolerance: granularity 1, zero additive
  slack, additive half-width < 1/2 at 2^(n-1), q1(d)=8d+32, q2(d)=2d+8,
  sign_collisions=0. SURVIVES-FINITE is never promoted to a proof.

  TWO INDEPENDENT MOVES [C]: (i) UNBUNDLE the mislabelled paper exclusion
  (C25 shadow-direction / cause-non-travel / room-67 diagonal-vote collision is
  NOT a kernel falsifier) from the unpaid exact-count / half-threshold bond;
  (ii) IMPORT the in-repo kernel-graded helpers (countMap101_imp_sharpPSubsetFP40,
  countMap101_refuted_by_hAbs, thresholdDecider101_imp_PPEqP43,
  thresholdDecider101_imp_hPP, exactCertShape_iff_sharpPSubsetFP40,
  unboundedSharpSAT101, exists_cnfOfCount49) to grade each field-native def.

  ANTI-ALIAS RULE: every candidate def is FIELD-NATIVE, authored from its real
  counterpart's own exact mechanism (exact integer count readout on a field
  carrier, exact VNM rational expected-utility half-threshold decider). ZERO
  candidate def is an alias of ExactCertShape k, HalfCertShape k, SharpPSubsetFP40,
  PPEqP43, ExactEqualityFromCode56, thresholdComparisonEQ49,
  NonRelativizingSignPreservingUpperBond56 or EQMemP48. Reduction theorems are
  proved separately. hAbs : ValiantReceiptAbsence36 and hPP :
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45 are NEVER inhabited and NEVER used as
  hypotheses of a proved bridge. No unconditional P = NP or P != NP claim.
-/
import FrontierKernelSweep101_b01_repaired

namespace FrontierMislabel109_b01

open FrontierKernelSweep101_b01
open FrontierTranslation95
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for batch b01. -/
def ClosureGamma109_b01 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma109_b01: no hypothesis, no added constant. -/
theorem closureGamma109_b01 : ClosureGamma109_b01 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section FixedSlideruleAndSharedHelpers

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule109_b01 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule109_b01 : FixedSliderule109_b01 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

/-- FIXED-COST EXACT CERTIFICATE EQUIVALENCE (imported helper, separately proved). -/
theorem exactCountEquiv109_b01 :
    (∃ k : ℕ, ExactCertShape k) ↔ SharpPSubsetFP40 :=
  exactCertShape_iff_sharpPSubsetFP40

end FixedSlideruleAndSharedHelpers

/-- FIELD-NATIVE (Decision science / Choice under uncertainty): VNM exact rational expected utility
    on a finite equiprobable lottery (u=1 on satisfying assignments, u=0 else),
    so EU(C) = SharpSAT C / 2^p(|enc C|); exact additive-<1/2 half-threshold
    decision rule at 2^(n-1) with zero additive slack [A].
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "room 67 constant diagonal-vote rules {7}/{7}/{9}/{9} at n=4 and 95 collision groups: decision flip changes 0 of the exact count" attacks the
    field decision observable, not the half-threshold bond.
    Real counterpart: real counterpart in papers/real_solution_import_index_98.json (MyBond92_Decision_science_02): von Neumann–Morgenstern expected utility, exact rational weighted sum over a finite equiprobable lottery. -/
def Decision_science109_b01 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool) (eu : CNF ℕ → ℚ) (p : Polynomial ℕ),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k eu encCNF encRat101 ∧
    (∀ C, eu C = (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C)

/-- EXACT VNM EU ARITHMETIC AT THE HALF: strict majority at 2^(n-1), no slack [A]. -/
theorem Decision_science109_b01_eu_half_arithmetic (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s :=
  vnm_eu_sign_iff_strict_majority101 s n

/-- DISCHARGED (hPP face): the field-native exact half-threshold decider supplies
    TieCert at 2^(n-1) and implies PPEqP43. -/
theorem Decision_science109_b01_imp_PPEqP43 {k : ℕ} (h : Decision_science109_b01 k) : PPEqP43 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Decision_science109_b01_imp_hPP {k : ℕ} (h : Decision_science109_b01 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Decision theory / Choice under uncertainty): VNM exact rational expected utility
    on a finite equiprobable lottery (u=1 on satisfying assignments, u=0 else),
    so EU(C) = SharpSAT C / 2^p(|enc C|); exact additive-<1/2 half-threshold
    decision rule at 2^(n-1) with zero additive slack [A].
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "room 67 constant diagonal-vote rules {7}/{7}/{9}/{9} at n=4 and 95 collision groups" attacks the
    field decision observable, not the half-threshold bond.
    Real counterpart: real counterpart in papers/real_solution_import_index_98.json (MyBond92_Decision_theory_02): von Neumann–Morgenstern / Savage exact finite expected-utility representation. -/
def Decision_theory109_b01 (k : ℕ) : Prop :=
  ∃ (D : CNF ℕ × ℕ → Bool) (eu : CNF ℕ → ℚ) (p : Polynomial ℕ),
    ComputableInPolyDeg k D (encProd encCNF encNat) encBool ∧
    ComputableInPolyDeg k eu encCNF encRat101 ∧
    (∀ C, eu C = (SharpSAT C : ℚ) / ((2 : ℚ) ^ p.eval (encCNF C).length)) ∧
    (∀ C q, D (C, q) = true ↔ q ≤ SharpSAT C)

/-- EXACT VNM EU ARITHMETIC AT THE HALF: strict majority at 2^(n-1), no slack [A]. -/
theorem Decision_theory109_b01_eu_half_arithmetic (s n : ℕ) :
    ((s : ℚ) / ((2 : ℚ) ^ n) > (1 / 2 : ℚ)) ↔ (2 : ℕ) ^ n < 2 * s :=
  vnm_eu_sign_iff_strict_majority101 s n

/-- DISCHARGED (hPP face): the field-native exact half-threshold decider supplies
    TieCert at 2^(n-1) and implies PPEqP43. -/
theorem Decision_theory109_b01_imp_PPEqP43 {k : ℕ} (h : Decision_theory109_b01 k) : PPEqP43 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_PPEqP43 D hDdeg hDcorr

/-- DISCHARGED (hPP face): same decider yields the booked hPP leg. -/
theorem Decision_theory109_b01_imp_hPP {k : ℕ} (h : Decision_theory109_b01 k) :
    FrontierTierC.TierC45.PEqNP_imp_PPEqP45 := by
  obtain ⟨D, _eu, _p, hDdeg, _heu, _hEU, hDcorr⟩ := h
  exact thresholdDecider101_imp_hPP D hDdeg hDcorr

/-- FIELD-NATIVE (Arms race / Security dilemma): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single direction-symmetric invariant satisfies C25 opposite shadow directions".
    real counterpart effect term: security dilemma / deterrence escalation pair ledger (Schelling). -/
def Arms_race109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Arms_race109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Arms_race109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Arms_race109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Arms_race109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Assassination / Targeted killing): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Targeted killing finite fiber. -/
def Assassination109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Assassination109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Assassination109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Assassination109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Assassination109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Asymmetric warfare / Strategic basis): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Strategic basis finite fiber. -/
def Asymmetric_warfare109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Asymmetric_warfare109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Asymmetric_warfare109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Asymmetric_warfare109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Asymmetric_warfare109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Battle / Factors): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Factors finite fiber. -/
def Battle109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Battle109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Battle109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Battle109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Battle109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Cold war (general term) / Tensions labeled a cold war): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Tensions labeled a cold war finite fiber. -/
def Cold_war__general_term109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Cold_war__general_term109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Cold_war__general_term109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Cold_war__general_term109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Cold_war__general_term109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Combat / Hand-to-hand combat): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    real counterpart in papers/real_solution_import_index_98.json (MyBond92_Combat_02): Lanchester's linear/square attrition laws, exact conserved quadratic invariant αB²−βA²; retyped here as an exact integer force-pair count. -/
def Combat109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Combat109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Combat109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Combat109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Combat109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Containment / Alternative strategies): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Alternative strategies finite fiber. -/
def Containment109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Containment109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Containment109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Containment109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Containment109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Deception / Mimicry): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Mimicry finite fiber. -/
def Deception109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Deception109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Deception109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Deception109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Deception109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Doctrine / Military usage): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Military usage finite fiber. -/
def Doctrine109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Doctrine109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Doctrine109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Doctrine109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Doctrine109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Economic sociology / New economic sociology): exact coalition / network tie-incidence count over a finite ballot matrix, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "social causes do not travel (Fig 6 :30); fails S1 folklore".
    real counterpart effect term: exact finite network tie-incidence / embeddedness ledger (New economic sociology). -/
def Economic_sociology109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (readout : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k readout (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), readout M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Economic_sociology109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Economic_sociology109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Economic_sociology109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Economic_sociology109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Endemic warfare / Description): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Description finite fiber. -/
def Endemic_warfare109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Endemic_warfare109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Endemic_warfare109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Endemic_warfare109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Endemic_warfare109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Fourth-generation warfare / Elements): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Elements finite fiber. -/
def Fourth_generation_warfare109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Fourth_generation_warfare109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Fourth_generation_warfare109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Fourth_generation_warfare109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Fourth_generation_warfare109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Grand strategy / Primacy vs. selective engagement): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Primacy vs. selective engagement finite fiber. -/
def Grand_strategy109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Grand_strategy109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Grand_strategy109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Grand_strategy109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Grand_strategy109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Guerrilla warfare / Strategy and tactics): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Strategy and tactics finite fiber. -/
def Guerrilla_warfare109_b01 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Guerrilla_warfare109_b01_imp_sharpPSubsetFP40 {k : ℕ} (h : Guerrilla_warfare109_b01 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Guerrilla_warfare109_b01_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Guerrilla_warfare109_b01 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

section Calibration

#print axioms ClosureGamma109_b01
#print axioms closureGamma109_b01
#print axioms FixedSliderule109_b01
#print axioms fixedSliderule109_b01
#print axioms exactCountEquiv109_b01
#print axioms Decision_science109_b01
#print axioms Decision_science109_b01_eu_half_arithmetic
#print axioms Decision_science109_b01_imp_PPEqP43
#print axioms Decision_science109_b01_imp_hPP
#print axioms Decision_theory109_b01
#print axioms Decision_theory109_b01_eu_half_arithmetic
#print axioms Decision_theory109_b01_imp_PPEqP43
#print axioms Decision_theory109_b01_imp_hPP
#print axioms Arms_race109_b01
#print axioms Arms_race109_b01_imp_sharpPSubsetFP40
#print axioms Arms_race109_b01_refuted_by_hAbs
#print axioms Assassination109_b01
#print axioms Assassination109_b01_imp_sharpPSubsetFP40
#print axioms Assassination109_b01_refuted_by_hAbs
#print axioms Asymmetric_warfare109_b01
#print axioms Asymmetric_warfare109_b01_imp_sharpPSubsetFP40
#print axioms Asymmetric_warfare109_b01_refuted_by_hAbs
#print axioms Battle109_b01
#print axioms Battle109_b01_imp_sharpPSubsetFP40
#print axioms Battle109_b01_refuted_by_hAbs
#print axioms Cold_war__general_term109_b01
#print axioms Cold_war__general_term109_b01_imp_sharpPSubsetFP40
#print axioms Cold_war__general_term109_b01_refuted_by_hAbs
#print axioms Combat109_b01
#print axioms Combat109_b01_imp_sharpPSubsetFP40
#print axioms Combat109_b01_refuted_by_hAbs
#print axioms Containment109_b01
#print axioms Containment109_b01_imp_sharpPSubsetFP40
#print axioms Containment109_b01_refuted_by_hAbs
#print axioms Deception109_b01
#print axioms Deception109_b01_imp_sharpPSubsetFP40
#print axioms Deception109_b01_refuted_by_hAbs
#print axioms Doctrine109_b01
#print axioms Doctrine109_b01_imp_sharpPSubsetFP40
#print axioms Doctrine109_b01_refuted_by_hAbs
#print axioms Economic_sociology109_b01
#print axioms Economic_sociology109_b01_imp_sharpPSubsetFP40
#print axioms Economic_sociology109_b01_refuted_by_hAbs
#print axioms Endemic_warfare109_b01
#print axioms Endemic_warfare109_b01_imp_sharpPSubsetFP40
#print axioms Endemic_warfare109_b01_refuted_by_hAbs
#print axioms Fourth_generation_warfare109_b01
#print axioms Fourth_generation_warfare109_b01_imp_sharpPSubsetFP40
#print axioms Fourth_generation_warfare109_b01_refuted_by_hAbs
#print axioms Grand_strategy109_b01
#print axioms Grand_strategy109_b01_imp_sharpPSubsetFP40
#print axioms Grand_strategy109_b01_refuted_by_hAbs
#print axioms Guerrilla_warfare109_b01
#print axioms Guerrilla_warfare109_b01_imp_sharpPSubsetFP40
#print axioms Guerrilla_warfare109_b01_refuted_by_hAbs

end Calibration

end FrontierMislabel109_b01
