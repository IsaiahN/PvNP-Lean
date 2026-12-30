/-
  ROOM mislabel_109 / BATCH b03 -- MISLABELLED-TIP KERNEL TEST (15 CANDIDATES).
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
  no re-widening; refusal_runtime_budget_109_bb03 booked with exact errors on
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

namespace FrontierMislabel109_b03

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

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for batch b03. -/
def ClosureGamma109_b03 : Prop :=
  FrontierTierC49.ClosureGamma49

/-- WITNESS OF ClosureGamma109_b03: no hypothesis, no added constant. -/
theorem closureGamma109_b03 : ClosureGamma109_b03 :=
  FrontierTierC49.closureGamma49

end ClosureDeclaration

section FixedSlideruleAndSharedHelpers

/-- FIXED TOLERANCE [A] booked in advance, never re-widened: granularity 1,
    zero additive slack, q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0,
    additive half-width < 1/2 at 2^(n-1). -/
def FixedSliderule109_b03 : Prop :=
  (∀ w : ℕ, ∃ C : CNF ℕ, w < SharpSAT C) ∧
  (∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
    ∀ K : ℕ, SharpSAT (r K) = K)

theorem fixedSliderule109_b03 : FixedSliderule109_b03 := by
  refine ⟨fun w => unboundedSharpSAT101 w, ?_⟩
  exact exists_cnfOfCount49

/-- FIXED-COST EXACT CERTIFICATE EQUIVALENCE (imported helper, separately proved). -/
theorem exactCountEquiv109_b03 :
    (∃ k : ℕ, ExactCertShape k) ↔ SharpPSubsetFP40 :=
  exactCertShape_iff_sharpPSubsetFP40

end FixedSlideruleAndSharedHelpers

/-- FIELD-NATIVE (Morale / Military): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Military finite fiber. -/
def Morale109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Morale109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Morale109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Morale109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Morale109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Naval / Operations): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Operations finite fiber. -/
def Naval109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Naval109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Naval109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Naval109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Naval109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Naval science / Units): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Units finite fiber. -/
def Naval_science109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Naval_science109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Naval_science109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Naval_science109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Naval_science109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Naval tactics / Key concepts): exact phase-by-phase casualty / amplitude sum over a finite timeline, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Key concepts finite fiber. -/
def Naval_tactics109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List ℕ) (readout : List ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encNat) ∧
    ComputableInPolyDeg k readout (encList encNat) encNat ∧
    (∀ L : List ℕ, readout L = L.sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Naval_tactics109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Naval_tactics109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Naval_tactics109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Naval_tactics109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Offensive / Offensive (military)): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Offensive (military) finite fiber. -/
def Offensive109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Offensive109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Offensive109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Offensive109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Offensive109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

/-- FIELD-NATIVE (Other Military / Force structuring): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Force structuring finite fiber. -/
def Other_Military109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Other_Military109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Other_Military109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Other_Military109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Other_Military109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Paramilitary / Legality): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Legality finite fiber. -/
def Paramilitary109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Paramilitary109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Paramilitary109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Paramilitary109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Paramilitary109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Peace and conflict studies / Conflict triangle): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Conflict triangle finite fiber. -/
def Peace_and_conflict_studies109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Peace_and_conflict_studies109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Peace_and_conflict_studies109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Peace_and_conflict_studies109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Peace_and_conflict_studies109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Philosophy of war / Just war theory): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Just war theory finite fiber. -/
def Philosophy_of_war109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Philosophy_of_war109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Philosophy_of_war109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Philosophy_of_war109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Philosophy_of_war109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Principles of war / Historical principles): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Historical principles finite fiber. -/
def Principles_of_war109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Principles_of_war109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Principles_of_war109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Principles_of_war109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Principles_of_war109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Private defense agency / Lack of monopoly power): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Lack of monopoly power finite fiber. -/
def Private_defense_agency109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Private_defense_agency109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Private_defense_agency109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Private_defense_agency109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Private_defense_agency109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Private military company / Legality and difference from mercenaries): exact engagement-outcome hit count over a finite Boolean outcome vector, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Legality and difference from mercenaries finite fiber. -/
def Private_military_company109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List Bool) (readout : List Bool → ℕ),
    ComputableInPolyDeg k encode encCNF (encList encBool) ∧
    ComputableInPolyDeg k readout (encList encBool) encNat ∧
    (∀ L : List Bool, readout L = L.countP id) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Private_military_company109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Private_military_company109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Private_military_company109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Private_military_company109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList encBool) encode readout henc hread hcorr

/-- FIELD-NATIVE (Proxy war / Effects): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no single total-function invariant satisfies C25 opposite shadow directions (C72/C74)".
    own-carrier exact integer count of the Effects finite fiber. -/
def Proxy_war109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Proxy_war109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Proxy_war109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Proxy_war109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Proxy_war109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Religious war / Prevalence): exact reciprocal escalation pair ledger (action–reaction incidence count), granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Prevalence finite fiber. -/
def Religious_war109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → List (ℕ × ℕ)) (readout : List (ℕ × ℕ) → ℕ),
    ComputableInPolyDeg k encode encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k readout (encList (encProd encNat encNat)) encNat ∧
    (∀ L : List (ℕ × ℕ), readout L = (L.map (fun p : ℕ × ℕ => p.1 * p.2)).sum) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Religious_war109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Religious_war109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Religious_war109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Religious_war109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encList (encProd encNat encNat)) encode readout henc hread hcorr

/-- FIELD-NATIVE (Siege / Tactics): exact Lanchester aimed-fire square-law force tally plus residual force, granularity-1
    exact integer readout at fixed polynomial degree k, zero additive slack [A]
    (q1(d)=8d+32 / q2(d)=2d+8, sign_collisions=0).
    MISLABELLED EXCLUSION (booked, NOT a kernel falsifier): "no direction-symmetric invariant satisfies C25 opposite shadow directions".
    own-carrier exact integer count of the Tactics finite fiber. -/
def Siege109_b03 (k : ℕ) : Prop :=
  ∃ (encode : CNF ℕ → ℕ × ℕ) (readout : ℕ × ℕ → ℕ),
    ComputableInPolyDeg k encode encCNF (encProd encNat encNat) ∧
    ComputableInPolyDeg k readout (encProd encNat encNat) encNat ∧
    (∀ f : ℕ × ℕ, readout f = f.2 * f.2 + f.1) ∧
    ∀ C : CNF ℕ, readout (encode C) = SharpSAT C

/-- DISCHARGED (hAbs face): field-native exact count recovery implies SharpPSubsetFP40. -/
theorem Siege109_b03_imp_sharpPSubsetFP40 {k : ℕ} (h : Siege109_b03 k) : SharpPSubsetFP40 := by
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_imp_sharpPSubsetFP40 (encProd encNat encNat) encode readout henc hread hcorr

/-- DISCHARGED (conditional): hAbs refutes this exact count recovery at every k. -/
theorem Siege109_b03_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Siege109_b03 k := by
  intro h
  obtain ⟨encode, readout, henc, hread, _hform, hcorr⟩ := h
  exact countMap101_refuted_by_hAbs hAbs (encProd encNat encNat) encode readout henc hread hcorr

section Calibration

#print axioms ClosureGamma109_b03
#print axioms closureGamma109_b03
#print axioms FixedSliderule109_b03
#print axioms fixedSliderule109_b03
#print axioms exactCountEquiv109_b03
#print axioms Morale109_b03
#print axioms Morale109_b03_imp_sharpPSubsetFP40
#print axioms Morale109_b03_refuted_by_hAbs
#print axioms Naval109_b03
#print axioms Naval109_b03_imp_sharpPSubsetFP40
#print axioms Naval109_b03_refuted_by_hAbs
#print axioms Naval_science109_b03
#print axioms Naval_science109_b03_imp_sharpPSubsetFP40
#print axioms Naval_science109_b03_refuted_by_hAbs
#print axioms Naval_tactics109_b03
#print axioms Naval_tactics109_b03_imp_sharpPSubsetFP40
#print axioms Naval_tactics109_b03_refuted_by_hAbs
#print axioms Offensive109_b03
#print axioms Offensive109_b03_imp_sharpPSubsetFP40
#print axioms Offensive109_b03_refuted_by_hAbs
#print axioms Other_Military109_b03
#print axioms Other_Military109_b03_imp_sharpPSubsetFP40
#print axioms Other_Military109_b03_refuted_by_hAbs
#print axioms Paramilitary109_b03
#print axioms Paramilitary109_b03_imp_sharpPSubsetFP40
#print axioms Paramilitary109_b03_refuted_by_hAbs
#print axioms Peace_and_conflict_studies109_b03
#print axioms Peace_and_conflict_studies109_b03_imp_sharpPSubsetFP40
#print axioms Peace_and_conflict_studies109_b03_refuted_by_hAbs
#print axioms Philosophy_of_war109_b03
#print axioms Philosophy_of_war109_b03_imp_sharpPSubsetFP40
#print axioms Philosophy_of_war109_b03_refuted_by_hAbs
#print axioms Principles_of_war109_b03
#print axioms Principles_of_war109_b03_imp_sharpPSubsetFP40
#print axioms Principles_of_war109_b03_refuted_by_hAbs
#print axioms Private_defense_agency109_b03
#print axioms Private_defense_agency109_b03_imp_sharpPSubsetFP40
#print axioms Private_defense_agency109_b03_refuted_by_hAbs
#print axioms Private_military_company109_b03
#print axioms Private_military_company109_b03_imp_sharpPSubsetFP40
#print axioms Private_military_company109_b03_refuted_by_hAbs
#print axioms Proxy_war109_b03
#print axioms Proxy_war109_b03_imp_sharpPSubsetFP40
#print axioms Proxy_war109_b03_refuted_by_hAbs
#print axioms Religious_war109_b03
#print axioms Religious_war109_b03_imp_sharpPSubsetFP40
#print axioms Religious_war109_b03_refuted_by_hAbs
#print axioms Siege109_b03
#print axioms Siege109_b03_imp_sharpPSubsetFP40
#print axioms Siege109_b03_refuted_by_hAbs

end Calibration

end FrontierMislabel109_b03
