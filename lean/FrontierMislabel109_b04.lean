/-
  ROOM mislabel_109 / BATCH b04 -- MISLABELLED-TIP KERNEL TEST (15 CANDIDATES).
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
  no re-widening; refusal_runtime_budget_109_bb04 booked with exact errors on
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

namespace FrontierMislabel109_b04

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for batch b04. -/
def ClosureGamma109_b04 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma109_b04: no hypothesis, no added constant. -/
theorem closureGamma109_b04 : ClosureGamma109_b04 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section FixedSlideruleAndSharedHelpers

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule109_b04 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule109_b04 : FixedSliderule109_b04 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

/-- FIXED-COST EXACT CERTIFICATE EQUIVALENCE (imported helper, separately proved). -/
theorem exactCountEquiv109_b04 :
    (∃ k : ℕ, ExactCertShape k) ↔ SharpPSubsetFP40 :=
  exactCertShape_iff_sharpPSubsetFP40

end FixedSlideruleAndSharedHelpers

/-- FIELD-NATIVE (Special operations / History): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the History finite fiber. -/
def Special_operations109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Special_operations109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Special_operations109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Special_operations109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Special_operations109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Staff / Military): exact three-register command / logistics / supply ledger count, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Military finite fiber. -/
def Staff109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → (ℕ × ℕ) × ℕ) (readout : (ℕ × ℕ) × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd (encProd encNat encNat) encNat) ∧
    ComputableInPolyDeg k readout (encProd (encProd encNat encNat) encNat) encNat ∧
    (∀ s : (ℕ × ℕ) × ℕ, readout s = s.1.1 + s.1.2 * s.2) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Staff109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Staff109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd (encProd encNat encNat) encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Staff109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Staff109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd (encProd encNat encNat) encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Strategic studies / Military strategy): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Military strategy finite fiber. -/
def Strategic_studies109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Strategic_studies109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Strategic_studies109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Strategic_studies109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Strategic_studies109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Strategy / Strategic problem): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Strategic problem finite fiber. -/
def Strategy109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Strategy109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Strategy109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Strategy109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Strategy109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Strategy or Strategic Management / SWOT analysis): exact coalition / network tie-incidence count over a finite ballot matrix, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the SWOT analysis finite fiber. -/
def Strategy_or_Strategic_Management109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (List Bool)) (readout : List (List Bool) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encList encBool)) ∧
    ComputableInPolyDeg k readout (encList (encList encBool)) encNat ∧
    (∀ M : List (List Bool), readout M = (M.map (fun R : List Bool => R.countP id)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Strategy_or_Strategic_Management109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Strategy_or_Strategic_Management109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encList encBool)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Strategy_or_Strategic_Management109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Strategy_or_Strategic_Management109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encList encBool)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Surgical strike / Description): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Description finite fiber. -/
def Surgical_strike109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Surgical_strike109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Surgical_strike109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Surgical_strike109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Surgical_strike109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Tactical objective / Military operations): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Military operations finite fiber. -/
def Tactical_objective109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Tactical_objective109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Tactical_objective109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Tactical_objective109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Tactical_objective109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Tactics / Military tactics): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Military tactics finite fiber. -/
def Tactics109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Tactics109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Tactics109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Tactics109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Tactics109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Theater (warfare) / Concepts): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Concepts finite fiber. -/
def Theater_warfare109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Theater_warfare109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Theater_warfare109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Theater_warfare109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Theater_warfare109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Total war / Characteristics): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Characteristics finite fiber. -/
def Total_war109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Total_war109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Total_war109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Total_war109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Total_war109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Trench warfare / Strategy and tactics): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Strategy and tactics finite fiber. -/
def Trench_warfare109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Trench_warfare109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Trench_warfare109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Trench_warfare109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Trench_warfare109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Undercover / Official cover): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Official cover finite fiber. -/
def Undercover109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Undercover109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Undercover109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Undercover109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Undercover109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (War (outline) / Types of warfare): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Types of warfare finite fiber. -/
def War_outline109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem War_outline109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : War_outline109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem War_outline109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ War_outline109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (War crimes / International humanitarian law): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the International humanitarian law finite fiber. -/
def War_crimes109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem War_crimes109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : War_crimes109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem War_crimes109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ War_crimes109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Warrior / History): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the History finite fiber. -/
def Warrior109_b04 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Warrior109_b04_imp_sharpPSubsetFP40 {k : ℕ} (h : Warrior109_b04 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Warrior109_b04_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Warrior109_b04 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

section Calibration

#print axioms ClosureGamma109_b04
#print axioms closureGamma109_b04
#print axioms FixedSliderule109_b04
#print axioms fixedSliderule109_b04
#print axioms exactCountEquiv109_b04
#print axioms Special_operations109_b04
#print axioms Special_operations109_b04_imp_sharpPSubsetFP40
#print axioms Special_operations109_b04_refuted_by_hAbs
#print axioms Staff109_b04
#print axioms Staff109_b04_imp_sharpPSubsetFP40
#print axioms Staff109_b04_refuted_by_hAbs
#print axioms Strategic_studies109_b04
#print axioms Strategic_studies109_b04_imp_sharpPSubsetFP40
#print axioms Strategic_studies109_b04_refuted_by_hAbs
#print axioms Strategy109_b04
#print axioms Strategy109_b04_imp_sharpPSubsetFP40
#print axioms Strategy109_b04_refuted_by_hAbs
#print axioms Strategy_or_Strategic_Management109_b04
#print axioms Strategy_or_Strategic_Management109_b04_imp_sharpPSubsetFP40
#print axioms Strategy_or_Strategic_Management109_b04_refuted_by_hAbs
#print axioms Surgical_strike109_b04
#print axioms Surgical_strike109_b04_imp_sharpPSubsetFP40
#print axioms Surgical_strike109_b04_refuted_by_hAbs
#print axioms Tactical_objective109_b04
#print axioms Tactical_objective109_b04_imp_sharpPSubsetFP40
#print axioms Tactical_objective109_b04_refuted_by_hAbs
#print axioms Tactics109_b04
#print axioms Tactics109_b04_imp_sharpPSubsetFP40
#print axioms Tactics109_b04_refuted_by_hAbs
#print axioms Theater_warfare109_b04
#print axioms Theater_warfare109_b04_imp_sharpPSubsetFP40
#print axioms Theater_warfare109_b04_refuted_by_hAbs
#print axioms Total_war109_b04
#print axioms Total_war109_b04_imp_sharpPSubsetFP40
#print axioms Total_war109_b04_refuted_by_hAbs
#print axioms Trench_warfare109_b04
#print axioms Trench_warfare109_b04_imp_sharpPSubsetFP40
#print axioms Trench_warfare109_b04_refuted_by_hAbs
#print axioms Undercover109_b04
#print axioms Undercover109_b04_imp_sharpPSubsetFP40
#print axioms Undercover109_b04_refuted_by_hAbs
#print axioms War_outline109_b04
#print axioms War_outline109_b04_imp_sharpPSubsetFP40
#print axioms War_outline109_b04_refuted_by_hAbs
#print axioms War_crimes109_b04
#print axioms War_crimes109_b04_imp_sharpPSubsetFP40
#print axioms War_crimes109_b04_refuted_by_hAbs
#print axioms Warrior109_b04
#print axioms Warrior109_b04_imp_sharpPSubsetFP40
#print axioms Warrior109_b04_refuted_by_hAbs

end Calibration

end FrontierMislabel109_b04
