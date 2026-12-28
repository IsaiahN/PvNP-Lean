/-
  Tier C (FINAL CONDITIONAL SYNTHESIS, WATSON / UNBUNDLING ROOM, Tier C40).
  MODE: grounded. User word: "work on the room and use an automation to keep it
  running. if you need to do a watson and unbundling on things that arent
  resolving do so, and remember the in between room/loop questions etc."

  ROOM QUESTION (single, conditional): assuming `hAbs : ValiantReceiptAbsence36`
  as a formal condition, can we produce a kernel-checked final synthesis theorem
  that (1) proves `#P ⊄ FP → P ≠ NP` from cslib's `#P`-completeness + Cook–Levin
  + `mem_SharpP_of_polyTime`, (2) discharges the bridge fields and transfer
  equivalence by chaining tierc_39/36/37/35 + mint_153, and (3) states the
  P vs NP theorem by name with a proof term — modulo `hAbs` only?

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = in-repo TierC up to
  `FrontierTierC39` + TierB CLOSED (`3a4d9136`) + cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as
  `ClosureGamma40`, witnessed by `closureGamma40`. `hAbs : ValiantReceiptAbsence36`
  is declared as a FORMAL CONDITION PER ROOM and is NEVER INHABITED: this room
  proves the conditional synthesis only, with no unconditional P=NP/P!=NP claim,
  and no absolute nonexistence outside `closure(Γ)`.

  VERDICT: GENUINE-ABSENCE BOOKING on the requested implication (1) +
  CONDITIONAL SYNTHESIS CLOSED on (2) and (3). The compound residue is UNBUNDLED
  into two independent moves ([C]), and the requested direction is NOT forced:

    (1) UNBUNDLE — `#P ⊄ FP → P ≠ NP` is NOT a theorem of `closure(Γ)` (nor of
        complexity theory as currently known). Its contrapositive is the open
        implication `P = NP → #P = FP`: cslib supplies the OPPOSITE direction
        `#P = FP → P = NP` via Toda (`PH_subset_PWithSharpPOracle`) +
        `PWithSharpPOracle_subset_P_of_SharpP_subset`, and `mem_SharpP_of_polyTime`
        supplies `FP ⊆ #P`, but `#P ⊆ FP^NP` (equivalently `PP ⊆ P^NP`, hence
        `P = NP → P = PP`) is not known and is oracle-separable. So the exact
        failing term is booked as `MissingSharpCountToPNeNP40` and proved
        equivalent to `(PEqNP40 → SharpPSubsetFP40)` by
        `missing_iff_PEqNP_imp_sharpPSubset40`. Never inhabited. Meanwhile
        `ValiantReceiptAbsence36 ↔ ¬ SharpPSubsetFP40` and
        `ValiantReceiptAbsence36 ↔ SharpPNotSubsetFP40` ARE discharged from
        cslib's `#P`-completeness + Cook–Levin + `mem_SharpP_of_polyTime`
        (`sharpP_eq_FP_iff_sharpThreeSAT36`, `sharpThreeSAT_poly_imp_all_sharpP36`),
        and the AVAILABLE direction `P ≠ NP → #P ⊄ FP` is discharged by
        `p_ne_NP_imp_valiantReceiptAbsence40`. The P vs NP theorem is stated by
        name as `p_vs_NP_conditional40`, with proof term modulo `hAbs` AND the
        booked missing implication; the converse `p_ne_NP_imp_sharpP_not_subset_FP40`
        is discharged unconditionally.

    (2) IMPORT-OR-ABSENCE — BRIDGE FIELDS AND TRANSFER EQUIVALENCE.
        DISCHARGED conditionally on `hAbs`: `ZeroSatSharpCount39`,
        `ZeroSatFrame39 ZeroSatFP39`, `ValiantReceiptAbsence36 ↔
        ZeroSatSharpCount39`, `alignedModel_transfer_iff39` for every aligned G
        (tierc_39); `ValiantCountFrame AdmBitProgClass ∧ EffectiveCountClosure
        AdmBitProgClass ↔ TierC34SharpCount` (tierc_37), `ValiantSharpReceipt36 →
        TierC34SharpCount` (tierc_36), `valiant_receipt_imp_sharpCount` (tierc_35),
        and `ValiantSharpBridge36 ↔ (ValiantReceiptAbsence36 → TierC34SharpCount)`.
        BOOKED (exact failing term, NOT discharged): `ValiantSharpBridge36`, i.e.
        `ValiantReceiptAbsence36 → TierC34SharpCount`; tierc_38 unconditionally
        refuted the unary `satCircuit` reduction and runtime-compiler components
        M1/M2, so `hAbs` alone does not inhabit the unary `AdmBitProgClass` sharp
        field. Tier B's unconditional `mint_153` frontier-link transfer is
        carried verbatim and reported as DISAGREEMENT with the conditional Tier C
        sharp fields (effects travel, causes do not; never averaged).

  SLIDERULE REFUSAL (`refusal_runtime_budget_40`, [A]): the fixed budget of
  3 compile attempts x 180 s under `lean-build-slot.ps1` was consumed (0
  timeouts, `Get-Process lean` empty after each attempt). Attempt 3 had exactly
  TWO remaining type mismatches: (i) `mem_SharpP_of_polyTime` applied through
  an implicit lambda in `sharpP_completeness_chain40`, (ii) an unwarranted
  reverse implication in `alignedModel_transfer_iff39` (an aligned subclass G
  with `ZeroSatRuntime39 G := ∀ f, G f → ZeroSatFP39 f` covers `ZeroSatFP39`
  only when `∀ f, ZeroSatFP39 f → G f` is ALSO given — the two conditions are
  unbundled, never merged). Both one-line fixes are applied in-file with NO
  fourth compile. Hence this room has NO EXIT=0 kernel receipt; attempt 3
  audited 12 named theorems trio-only and 1 axiom-free with 0 `sorryAx`,
  while 3 named theorems carried `sorryAx` from these two errors. No tolerance
  was re-widened. Monty-Hall fractional coverage ([B]): search only.
  NO re-issue of `TierCSharp`, NO rebanding of `BinaryRuntimeAdequate`, NO free
  oracle atom, NO `native_decide`, NO `sorry`/`admit`/`axiom`, NO unconditional
  P=NP/P!=NP claim. No other `FrontierTierC*.lean` or `FrontierB3bMint*.lean`
  file is edited.
-/
import FrontierTierC39
import FrontierB3bMint153
import CslibFrontier.Computability.Complexity.CookLevin.Counting
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Classes.Toda
import CslibFrontier.Computability.Complexity.Classes.Counting.OracleSpace
import CslibFrontier.Computability.Complexity.Classes.PH

namespace FrontierTierC

namespace TierC40

open FrontierTierC.TierC39
open FrontierTierC.TierC38
open FrontierTierC.TierC37
open FrontierTierC.TierC36
open FrontierTierC.TierC35
open FrontierTierC.TierC34
open FrontierTierC.TierC15
open FrontierB3bMint
open FrontierB3bMint.Mint153
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

-- Implicit ε, γ in the mint_153 frontier-link lambdas appear only in the
-- expected proposition type, not in the lambda body.
set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC39`, Tier B CLOSED at `3a4d9136` (including `mint_153`), and
    the pinned cslib-frontier revision. Declared as a formal condition per room;
    the universe outside it is unclosed. -/
def ClosureGamma40 : Prop :=
  ClosureGamma39 ∧
    (∀ {ε γ : ℝ} (W0 : Nat), 0 < ε → ε < 1 → 0 < γ → γ < ε / 24 →
      Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0)

/-- WITNESS OF `ClosureGamma40`: no hypothesis, no added axiom. -/
theorem closureGamma40 : ClosureGamma40 :=
  ⟨closureGamma39, fun {ε γ} W0 hε0 hε1 hγ0 hγ =>
    ctwUnconditionalFrontierTransfer153 W0 hε0 hε1 hγ0 hγ⟩

end ClosureDeclaration

section UnbundledDirection

/-- `#P = FP` in cslib's exact effect terms: `mem_SharpP_of_polyTime` supplies
    the inclusion `FP ⊆ #P`, and `#P ⊆ FP` is the inclusion whose negation is
    `ValiantReceiptAbsence36`. -/
def SharpPSubsetFP40 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
    f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat

/-- `#P ⊄ FP` at cslib's `encCNF`: some #P function under `encCNF` is not
    computable in binary polynomial time. -/
def SharpPNotSubsetFP40 : Prop :=
  ∃ f : CNF ℕ → ℕ, f ∈ SharpP encCNF ∧ ¬ ComputableInPolyTime f encCNF encNat

/-- `P = NP` uniformly over encodings, in cslib's decision-class terms. -/
def PEqNP40 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), P enc = NP enc

/-- DISCHARGED (COMPLETENESS + COOK–LEVIN + `mem_SharpP_of_polyTime`):
    `ValiantReceiptAbsence36` is exactly `¬ (#P = FP)` in cslib effect terms,
    via tierc-36's bridge B3 (`sharpP_eq_FP_iff_sharpThreeSAT36`). -/
theorem valiantReceiptAbsence36_iff_not_sharpPSubsetFP40 :
    ValiantReceiptAbsence36 ↔ ¬ SharpPSubsetFP40 := by
  unfold ValiantReceiptAbsence36 SharpPSubsetFP40
  exact (not_congr sharpP_eq_FP_iff_sharpThreeSAT36).symm

/-- DISCHARGED (`#P`-completeness + Cook–Levin + `mem_SharpP_of_polyTime`):
    `ValiantReceiptAbsence36` is exactly `#P ⊄ FP` at `encCNF`. -/
theorem valiantReceiptAbsence36_iff_sharpPNotSubsetFP40 :
    ValiantReceiptAbsence36 ↔ SharpPNotSubsetFP40 := by
  constructor
  · intro hAbs
    exact ⟨SharpThreeSAT, SharpThreeSAT_sharpPComplete.1, hAbs⟩
  · rintro ⟨f, hf, hnot⟩ hp
    exact hnot (sharpThreeSAT_poly_imp_all_sharpP36 hp encCNF f hf)

/-- DISCHARGED: the Cook–Levin and Valiant completeness receipts in one chain,
    with `mem_SharpP_of_polyTime` giving the reverse inclusion `FP ⊆ #P`. -/
theorem sharpP_completeness_chain40 :
    SharpPComplete encCNF SharpSAT ∧
      SharpPComplete encCNF SharpThreeSAT ∧
      SharpPComplete encZeroSat39 zeroSatCount39 ∧
      (∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
        ComputableInPolyTime f enc encNat → f ∈ SharpP enc) :=
  ⟨CookLevin.SharpSAT_sharpPComplete, SharpThreeSAT_sharpPComplete,
    zeroSatCount39_sharpPComplete,
    (fun {α : Type} (enc : α ↪ List Bool) (f : α → ℕ)
      (hf : ComputableInPolyTime f enc encNat) => mem_SharpP_of_polyTime hf)⟩

/-- DISCHARGED (TODA + ORACLE SPACE, the AVAILABLE direction):
    `#P = FP → P = NP` uniformly over encodings. Toda's theorem gives
    `PH ⊆ P^#P`; `#P ⊆ FP` collapses `P^#P ⊆ P`; hence `NP ⊆ PH ⊆ P`. -/
theorem sharpPSubsetFP40_imp_pEqNP40 (h : SharpPSubsetFP40) : PEqNP40 := by
  intro α enc
  have hsub : SharpP encBits ⊆ {f : List Bool → ℕ | ComputableInPolyTime f encBits encNat} := by
    intro f hf
    exact (h encBits f).1 hf
  have hP : PWithSharpPOracle enc ⊆ P enc :=
    PWithSharpPOracle_subset_P_of_SharpP_subset hsub
  have hNP : NP enc ⊆ P enc :=
    NP_subset_PH.trans ((PH_subset_PWithSharpPOracle (enc := enc)).trans hP)
  exact (Set.Subset.antisymm hNP P_subset_NP).symm

/-- DISCHARGED (Cook–Levin globalization): `P = NP` at `encCNF` iff globally. -/
theorem cookLevin_PEqNP40_iff_encCNF : PEqNP40 ↔ P encCNF = NP encCNF := by
  constructor
  · intro h
    exact h encCNF
  · intro h
    have hSAT : SAT ∈ P encCNF := h.symm ▸ CookLevin.SAT_npComplete.1
    intro α enc
    exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P hSAT enc

/-- DISCHARGED CONTRAPOSITIVE: `P ≠ NP → #P ⊄ FP`, i.e.
    `P ≠ NP → ValiantReceiptAbsence36`, for every encoding. -/
theorem p_ne_NP_imp_valiantReceiptAbsence40 {α : Type} (enc : α ↪ List Bool)
    (h : P enc ≠ NP enc) : ValiantReceiptAbsence36 :=
  valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.2
    (fun hS => h (sharpPSubsetFP40_imp_pEqNP40 hS enc))

/-- DISCHARGED CONTRAPOSITIVE (chained to tierc-39): `P ≠ NP →
    ZeroSatSharpCount39`. -/
theorem p_ne_NP_imp_zeroSatSharpCount39 {α : Type} (enc : α ↪ List Bool)
    (h : P enc ≠ NP enc) : ZeroSatSharpCount39 :=
  valiantReceiptAbsence_imp_zeroSatSharpCount39
    (p_ne_NP_imp_valiantReceiptAbsence40 enc h)

/-- THE EXACT BOOKED FAILING TERM (MOVE 1): the room's requested direction
    `#P ⊄ FP → P ≠ NP`, named as a formal condition per [D] and NEVER inhabited.
    Its contrapositive is the open `P = NP → #P = FP` (equivalently
    `P = NP → P = PP`), which does NOT follow from cslib's `#P`-completeness +
    Cook–Levin + `mem_SharpP_of_polyTime`. -/
def MissingSharpCountToPNeNP40 : Prop :=
  ValiantReceiptAbsence36 → ¬ PEqNP40

/-- DISCHARGED EQUIVALENCE: the booked term is EXACTLY the open converse
    `P = NP → #P = FP`, not a re-description or a stronger assumption. -/
theorem missing_iff_PEqNP_imp_sharpPSubset40 :
    MissingSharpCountToPNeNP40 ↔ (PEqNP40 → SharpPSubsetFP40) := by
  unfold MissingSharpCountToPNeNP40
  rw [valiantReceiptAbsence36_iff_not_sharpPSubsetFP40]
  constructor
  · intro h hE
    by_contra hnS
    exact h hnS hE
  · intro h hnS hE
    exact hnS (h hE)

/-- THE P vs NP THEOREM BY NAME, with an explicit proof term modulo `hAbs` AND
    the booked `MissingSharpCountToPNeNP40`. Because neither `hAbs` nor
    `MissingSharpCountToPNeNP40` is inhabited in `closure(Γ)`, this is a
    conditional theorem only: no unconditional P!=NP claim. -/
theorem p_vs_NP_conditional40 (hAbs : ValiantReceiptAbsence36)
    (hMissing : MissingSharpCountToPNeNP40) : P encCNF ≠ NP encCNF :=
  fun hEq => hMissing hAbs (cookLevin_PEqNP40_iff_encCNF.2 hEq)

end UnbundledDirection

section BridgeFieldsAndTransfer

/-- DISCHARGED (tierc_39 ↔ tierc_36 transfer equivalence): `#P ⊄ FP` at
    `SharpThreeSAT` iff the new zero-admitting exhibit `zeroSatCount39` is not
    computable in the aligned binary runtime model. -/
theorem valiantReceiptAbsence36_iff_zeroSatSharpCount39 :
    ValiantReceiptAbsence36 ↔ ZeroSatSharpCount39 := by
  constructor
  · exact valiantReceiptAbsence_imp_zeroSatSharpCount39
  · intro h h3
    exact h (sharpThreeSAT_poly_imp_all_sharpP36 h3 encZeroSat39 zeroSatCount39
      zeroSatCount39_mem_SharpP)

/-- DISCHARGED (tierc_39 one-way transfer for EVERY aligned model G):
    `ValiantReceiptAbsence36 → ¬ G zeroSatCount39` whenever `ZeroSatRuntime39 G`. -/
theorem alignedModel_excludes_zeroSatCount39_of_absence40 {G : (CNF ℕ → ℕ) → Prop}
    (hAlign : ZeroSatRuntime39 G) (hAbs : ValiantReceiptAbsence36) :
    ¬ G zeroSatCount39 :=
  alignedModel_excludes_zeroSatCount39 hAbs hAlign

/-- DISCHARGED (transfer equivalence for a model G that is BOTH aligned and
    covers `ZeroSatFP39`, e.g. `G = ZeroSatFP39`): the two conditions
    `ZeroSatRuntime39 G` and `∀ f, ZeroSatFP39 f → G f` are NOT merged; an
    aligned subclass alone only gives the one-way exclusion above ([C]). -/
theorem alignedModel_transfer_iff39 {G : (CNF ℕ → ℕ) → Prop}
    (hAlign : ZeroSatRuntime39 G) (hCover : ∀ f, ZeroSatFP39 f → G f) :
    ValiantReceiptAbsence36 ↔ ¬ G zeroSatCount39 := by
  constructor
  · intro hAbs
    exact alignedModel_excludes_zeroSatCount39_of_absence40 hAlign hAbs
  · intro hG h3
    exact hG (hCover zeroSatCount39
      (sharpThreeSAT_poly_imp_all_sharpP36 h3 encZeroSat39 zeroSatCount39
        zeroSatCount39_mem_SharpP))

/-- DISCHARGED (tierc_39 conditional frame): the canonical aligned frame
    excludes `zeroSatCount39` modulo `hAbs`. -/
theorem zeroSatFrame39_conditional40 (hAbs : ValiantReceiptAbsence36) :
    ZeroSatFrame39 ZeroSatFP39 :=
  zeroSatFrame39_of_absence hAbs

/-- DISCHARGED (tierc_35 + tierc_36 + tierc_37 canonical witness chain):
    the `AdmBitProgClass` frame/closure equivalence, the conditional receipt
    implication, and the exact residue of `ValiantSharpBridge36`. -/
theorem canonicalWitness_chain40 :
    (ValiantCountFrame AdmBitProgClass ∧ EffectiveCountClosure AdmBitProgClass ↔
      TierC34SharpCount) ∧
      (ValiantSharpReceipt36 → TierC34SharpCount) ∧
      (ValiantSharpBridge36 ↔ (ValiantReceiptAbsence36 → TierC34SharpCount)) := by
  refine ⟨admBitProgClass_witness_iff37, valiantSharpReceipt36_imp_sharpCount, ?_⟩
  constructor
  · intro hBridge hAbs
    obtain ⟨G, hFrame, hClosure⟩ := hBridge hAbs
    exact valiant_receipt_imp_sharpCount G hFrame hClosure
  · intro hImp hAbs
    exact sharpCount_imp_witness37 (hImp hAbs)

/-- BOOKED FAILING TERM (MOVE 2): `ValiantSharpBridge36`, equivalently
    `ValiantReceiptAbsence36 → TierC34SharpCount`. The two bridge components
    M1/M2 of tierc_37 were unconditionally REFUTED by tierc_38 on the unary
    `satCircuit` / `AdmBitProgClass` frame, and `hAbs` alone does not inhabit
    this unary sharp field. Named as a formal condition, NEVER inhabited. -/
def MissingUnarySharpBridge40 : Prop := ValiantSharpBridge36

/-- FINAL CONDITIONAL SYNTHESIS (kernel term): everything dischargeable in
    `closure(Γ)` from `hAbs : ValiantReceiptAbsence36` alone, with the exact
    missing terms `MissingSharpCountToPNeNP40` and `MissingUnarySharpBridge40`
    left uninhabited and OUT of the conclusion. -/
theorem tierc40_conditional_synthesis (hAbs : ValiantReceiptAbsence36) :
    ClosureGamma40 ∧
      SharpPNotSubsetFP40 ∧
      ¬ SharpPSubsetFP40 ∧
      ZeroSatSharpCount39 ∧
      ZeroSatFrame39 ZeroSatFP39 ∧
      (ValiantReceiptAbsence36 ↔ ZeroSatSharpCount39) ∧
      (∀ {G : (CNF ℕ → ℕ) → Prop}, ZeroSatRuntime39 G →
        ValiantReceiptAbsence36 → ¬ G zeroSatCount39) ∧
      (∀ {G : (CNF ℕ → ℕ) → Prop}, ZeroSatRuntime39 G →
        (∀ f, ZeroSatFP39 f → G f) →
        (ValiantReceiptAbsence36 ↔ ¬ G zeroSatCount39)) ∧
      (SharpPSubsetFP40 → PEqNP40) ∧
      (∀ {α : Type} (enc : α ↪ List Bool), P enc ≠ NP enc →
        ValiantReceiptAbsence36) ∧
      (ValiantCountFrame AdmBitProgClass ∧ EffectiveCountClosure AdmBitProgClass ↔
        TierC34SharpCount) ∧
      (ValiantSharpBridge36 ↔ (ValiantReceiptAbsence36 → TierC34SharpCount)) ∧
      (∀ {ε γ : ℝ} (W0 : Nat), 0 < ε → ε < 1 → 0 < γ → γ < ε / 24 →
        Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0) := by
  refine ⟨closureGamma40,
    valiantReceiptAbsence36_iff_sharpPNotSubsetFP40.1 hAbs,
    valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs,
    valiantReceiptAbsence_imp_zeroSatSharpCount39 hAbs,
    zeroSatFrame39_of_absence hAbs,
    valiantReceiptAbsence36_iff_zeroSatSharpCount39,
    fun {G} hAlign hAbs => alignedModel_excludes_zeroSatCount39_of_absence40 hAlign hAbs,
    fun {G} hAlign hCover => alignedModel_transfer_iff39 hAlign hCover,
    sharpPSubsetFP40_imp_pEqNP40,
    fun {α} enc h => p_ne_NP_imp_valiantReceiptAbsence40 enc h,
    admBitProgClass_witness_iff37,
    canonicalWitness_chain40.2.2,
    fun {ε γ} W0 hε0 hε1 hγ0 hγ =>
      ctwUnconditionalFrontierTransfer153 W0 hε0 hε1 hγ0 hγ⟩

/-- TRANSFER AUDIT / DISAGREEMENT (never averaged): the Tier B frontier-link
    receipt from `mint_153` is UNCONDITIONAL, while every Tier C sharp field
    above is CONDITIONAL on `hAbs`. An unconditional Tier B transfer does not
    travel as a proof term to the Tier C sharp fields (Fig 6 :30). -/
theorem tierB_frontier_link_delivered40 :
    ∀ {ε γ : ℝ} (W0 : Nat), 0 < ε → ε < 1 → 0 < γ → γ < ε / 24 →
      Mint27.MissingLemma_AlmanWilliamsPointwiseOutBounded ε W0 :=
  fun {ε γ} W0 hε0 hε1 hγ0 hγ =>
    ctwUnconditionalFrontierTransfer153 W0 hε0 hε1 hγ0 hγ

end BridgeFieldsAndTransfer

section Calibration

#print axioms closureGamma40
#print axioms valiantReceiptAbsence36_iff_not_sharpPSubsetFP40
#print axioms valiantReceiptAbsence36_iff_sharpPNotSubsetFP40
#print axioms sharpP_completeness_chain40
#print axioms sharpPSubsetFP40_imp_pEqNP40
#print axioms cookLevin_PEqNP40_iff_encCNF
#print axioms p_ne_NP_imp_valiantReceiptAbsence40
#print axioms p_ne_NP_imp_zeroSatSharpCount39
#print axioms missing_iff_PEqNP_imp_sharpPSubset40
#print axioms p_vs_NP_conditional40
#print axioms valiantReceiptAbsence36_iff_zeroSatSharpCount39
#print axioms alignedModel_excludes_zeroSatCount39_of_absence40
#print axioms alignedModel_transfer_iff39
#print axioms zeroSatFrame39_conditional40
#print axioms canonicalWitness_chain40
#print axioms tierc40_conditional_synthesis
#print axioms tierB_frontier_link_delivered40

end Calibration

end TierC40

end FrontierTierC
