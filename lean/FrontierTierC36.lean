/-
  Tier C (STEP 7 IMPORT-OR-ABSENCE, Tier C — external Valiant/#P kernel receipt).
  Single room question: is there an existing formal kernel receipt — in
  cslib-frontier or in-repo — for Valiant's #P-completeness of circuit counting
  or for `#P ⊄ FP`, which could inhabit `ValiantCountFrame G` /
  `EffectiveCountClosure G` and thereby discharge `TierC34SharpCount`; or must
  the exact external absence be booked in `closure(Γ)`?

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = in-repo TierC files up
  to `FrontierTierC35` (plus `FrontierTierC31` now committed) together with
  the pinned `.lake/packages/cslib-frontier` (rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`). Declared in-file as
  `ClosureGamma36`, witnessed by `closureGamma36`. The universe is unclosed:
  no absolute nonexistence is claimed outside `closure(Γ)`.

  VERDICT (kernel-checked here): GENUINE-ABSENCE BOOKING, with one verbatim
  import of Valiant's #P-completeness receipts and three effect-term bridges.
  The census splits the two named errors apart ([C]):

    (1) OUTWARD / IMPORT (PRIMARY) — MATCH FOR #P-COMPLETENESS (CONDITIONAL).
        cslib-frontier proves Valiant's theorem in kernel form:
        `CookLevin.SharpSAT_sharpPComplete`, `SharpThreeSAT_sharpPComplete`,
        `SharpThreeSATThree_sharpPComplete`, `intPermanent_sharpPMetricHard`,
        `zeroOnePermanent_sharpPMetricComplete` (Arora--Barak Thm 9.8),
        `zeroOnePermanent_computableInPolyTimeWithOracle`, and the conditional
        collapse `mem_SharpP_iff_computableInPolyTime_of_bitGraph`.
        Imported verbatim and bridged in effect terms:
        `sharpThreeSAT_poly_imp_all_sharpP36`,
        `zeroOnePermanent_poly_imp_all_sharpP36`,
        `sharpP_eq_FP_iff_sharpThreeSAT36`,
        `sharpP_eq_FP_iff_zeroOnePermanent36`. Axiom audit: trio only.

    (2) IMPORT-OR-ABSENCE — NO UNCONDITIONAL RECEIPT IN `closure(Γ)`.
        Every completeness theorem above is a CONDITIONAL collapse: it yields
        `#P = FP` IF a #P-complete function is polynomial-time computable
        (`cslib_conditional_collapse36` keeps that hypothesis visible). No
        theorem in `closure(Γ)` proves `#P ⊄ FP`, no `P_ne_NP` theorem is
        unconditional (all are conditional on SH, Berman--Hartmanis,
        `EXP ≠ NEXP`, etc.), and no reduction from cslib's `SharpSAT` /
        `ZeroOnePermanent` to our in-repo `satCircuit` family exists.
        Hence `ValiantCountFrame G ∧ EffectiveCountClosure G` is NOT inhabited
        in `closure(Γ)`, and the carried `TierC34SharpCount` is NOT discharged.
        Booked exactly as `ValiantReceiptAbsence36` (the single external
        theorem still owed, `#P ⊄ FP` in cslib effect terms) plus the named
        encoding bridge `ValiantSharpBridge36`; their conjunction
        `ValiantSharpReceipt36` implies `TierC34SharpCount` conditionally.

  NO re-issue of `TierCSharp` under a new name, NO rebanding of
  `BinaryRuntimeAdequate`, NO free `.cnt`-style oracle atom, no
  `native_decide`, no P=NP / P!=NP claim. No other `FrontierTierC*.lean` or
  `FrontierB3bMint*.lean` file is edited.
-/
import FrontierTierC35
import CslibFrontier.Computability.Complexity.Problems.Permanent.Valiant

namespace FrontierTierC

namespace TierC36

open FrontierTierC.TierC35
open FrontierTierC.TierC34
open FrontierTierC.TierC33
open FrontierTierC.TierC15
open Cslib.Complexity
open Cslib.Encoding
open Turing.MultiTapeTM

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): the exact positive receipt
    available in `closure(Γ)` (in-repo TierC files up to `FrontierTierC35`
    plus `FrontierTierC31`, together with the pinned cslib-frontier package).
    Declared as a formal condition per room; the universe outside `closure(Γ)`
    is unclosed. -/
def ClosureGamma36 : Prop :=
  SharpPComplete encCNF SharpThreeSAT ∧
    SharpPMetricComplete encBoolTable ZeroOnePermanent ∧
    (∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
      f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph encCNF SharpThreeSAT) f enc encNat) ∧
    (∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
      f ∈ SharpP enc →
        ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) f enc encNat)

/-- WITNESS OF `ClosureGamma36`: all four conjuncts are kernel receipts in
    `closure(Γ)`, with no hypothesis and no added axiom. -/
theorem closureGamma36 : ClosureGamma36 := by
  refine ⟨SharpThreeSAT_sharpPComplete, zeroOnePermanent_sharpPMetricComplete, ?_, ?_⟩
  · intro α enc f hf
    exact SharpThreeSAT_sharpPComplete.sharpPMetricComplete.computableInPolyTimeWithOracle hf
  · intro α enc f hf
    exact zeroOnePermanent_sharpPMetricComplete.computableInPolyTimeWithOracle hf

end ClosureDeclaration

section ImportedReceipts

/-- VERBATIM IMPORT #1 [Valiant1979, Arora--Barak §17.3]: `#3SAT` is #P-complete
    under parsimonious reductions. -/
theorem valiant_sharpThreeSAT_receipt36 : SharpPComplete encCNF SharpThreeSAT :=
  SharpThreeSAT_sharpPComplete

/-- VERBATIM IMPORT #2 [Valiant1979, Arora--Barak Thm 9.8, Goldreich Thm 6.20]:
    the 0/1 permanent is #P-complete under metric (one-query) reductions. -/
theorem valiant_zeroOnePermanent_receipt36 :
    SharpPMetricComplete encBoolTable ZeroOnePermanent :=
  zeroOnePermanent_sharpPMetricComplete

/-- VERBATIM IMPORT #3 [Arora--Barak Def 9.5]: every function in #P lies in
    `FP^(0/1 permanent)`, via the bit graph of the permanent. -/
theorem valiant_oracle_receipt36 {α : Type} (enc : α ↪ List Bool) (f : α → ℕ)
    (hf : f ∈ SharpP enc) :
    ComputableInPolyTimeWithOracle (bitGraph encBoolTable ZeroOnePermanent) f enc encNat :=
  zeroOnePermanent_computableInPolyTimeWithOracle hf

/-- EFFECT-TERM BRIDGE B1: a poly-time `#3SAT` count collapses #P into FP
    (conditional; no exclusion of poly-time counting). -/
theorem sharpThreeSAT_poly_imp_all_sharpP36
    (h : ComputableInPolyTime SharpThreeSAT encCNF encNat)
    {α : Type} (enc : α ↪ List Bool) (f : α → ℕ) (hf : f ∈ SharpP enc) :
    ComputableInPolyTime f enc encNat :=
  SharpThreeSAT_sharpPComplete.2.sharpPMetricHard.computableInPolyTime h hf

/-- EFFECT-TERM BRIDGE B2: a poly-time 0/1 permanent count collapses #P into FP
    (conditional; Valiant's theorem in collapse form). -/
theorem zeroOnePermanent_poly_imp_all_sharpP36
    (h : ComputableInPolyTime ZeroOnePermanent encBoolTable encNat)
    {α : Type} (enc : α ↪ List Bool) (f : α → ℕ) (hf : f ∈ SharpP enc) :
    ComputableInPolyTime f enc encNat :=
  zeroOnePermanent_sharpPMetricComplete.2.computableInPolyTime h hf

/-- EFFECT-TERM BRIDGE B3: exact `#P = FP` equivalence at `#3SAT`, importing
    `mem_SharpP_of_polyTime` for the reverse inclusion. -/
theorem sharpP_eq_FP_iff_sharpThreeSAT36 :
    (∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
      f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat) ↔
      ComputableInPolyTime SharpThreeSAT encCNF encNat := by
  constructor
  · intro h
    exact (h encCNF SharpThreeSAT).1 SharpThreeSAT_sharpPComplete.1
  · intro h α enc f
    exact ⟨fun hf => sharpThreeSAT_poly_imp_all_sharpP36 h enc f hf,
      fun hf => mem_SharpP_of_polyTime hf⟩

/-- EFFECT-TERM BRIDGE B4: the same equivalence at the 0/1 permanent. -/
theorem sharpP_eq_FP_iff_zeroOnePermanent36 :
    (∀ {α : Type} (enc : α ↪ List Bool) (f : α → ℕ),
      f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat) ↔
      ComputableInPolyTime ZeroOnePermanent encBoolTable encNat := by
  constructor
  · intro h
    exact (h encBoolTable ZeroOnePermanent).1 zeroOnePermanent_sharpPMetricComplete.1
  · intro h α enc f
    exact ⟨fun hf => zeroOnePermanent_poly_imp_all_sharpP36 h enc f hf,
      fun hf => mem_SharpP_of_polyTime hf⟩

/-- CALIBRATION: cslib's collapse theorem is stated WITH an explicit
    `ComputableInPolyTime g encB encNat` hypothesis; completeness alone never
    yields an unconditional exclusion of FP. This is the exact reason the
    Valiant import cannot inhabit `ValiantCountFrame G`. -/
theorem cslib_conditional_collapse36 :
    ∀ {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
      (_D : Decoder encB) (g : β → ℕ),
      (∀ f : α → ℕ, f ∈ SharpP encA →
        ComputableInPolyTimeWithOracle (bitGraph encB g) f encA encNat) →
      ComputableInPolyTime g encB encNat →
      ∀ f : α → ℕ, f ∈ SharpP encA ↔ ComputableInPolyTime f encA encNat := by
  intro α β encA encB _D g hcomplete hg f
  exact mem_SharpP_iff_computableInPolyTime_of_bitGraph _D hcomplete hg

end ImportedReceipts

section ExactAbsence

/-- THE SINGLE EXTERNAL THEOREM STILL OWED, booked in `closure(Γ)`:
    `#P ⊄ FP`, in the exact kernel shape of cslib's Valiant receipt —
    `#3SAT` is NOT polynomial-time computable. Named as a formal condition,
    NEVER inhabited. (Outside `closure(Γ)` no nonexistence is asserted;
    mathematically this theorem would imply `P ≠ NP`, which cslib-frontier
    likewise does not prove unconditionally.) -/
def ValiantReceiptAbsence36 : Prop :=
  ¬ ComputableInPolyTime SharpThreeSAT encCNF encNat

/-- The owed theorem transfers verbatim between the `#3SAT` and permanent
    encodings via bridges B1/B2, so the absence is encoding-independent at
    Valiant's two canonical complete problems. -/
theorem valiantReceiptAbsence36_iff_permanent :
    ValiantReceiptAbsence36 ↔
      ¬ ComputableInPolyTime ZeroOnePermanent encBoolTable encNat := by
  constructor
  · intro h hp
    exact h (zeroOnePermanent_poly_imp_all_sharpP36 hp encCNF SharpThreeSAT
      SharpThreeSAT_sharpPComplete.1)
  · intro h hp
    exact h (sharpThreeSAT_poly_imp_all_sharpP36 hp encBoolTable ZeroOnePermanent
      zeroOnePermanent_sharpPMetricComplete.1)

/-- THE MISSING ENCODING BRIDGE (named formal condition, never inhabited):
    transfer of `#P ⊄ FP` from cslib's `SharpSAT`/`ZeroOnePermanent` to the
    in-repo effect terms `ValiantCountFrame G` + `EffectiveCountClosure G`,
    i.e. a poly-time counting reduction to the in-repo `satCircuit` family and
    an honest FP-like class `G` ranging over `AdmBitProgClass`. -/
def ValiantSharpBridge36 : Prop :=
  ValiantReceiptAbsence36 →
    ∃ G : (Nat → ℝ) → Prop, ValiantCountFrame G ∧ EffectiveCountClosure G

/-- THE EXACT BOOKED RECEIPT CONDITION for the carried `TierC34SharpCount`
    relative to `closure(Γ)`: the single external theorem owed plus its
    encoding bridge. Neither conjunct is inhabited here. -/
def ValiantSharpReceipt36 : Prop :=
  ValiantReceiptAbsence36 ∧ ValiantSharpBridge36

/-- CONDITIONAL DISCHARGE (not an inhabitant): the booked external receipt
    implies the carried sharp field via TierC35's exact receipt implication. -/
theorem valiantSharpReceipt36_imp_sharpCount (h : ValiantSharpReceipt36) :
    TierC34.TierC34SharpCount := by
  obtain ⟨G, hFrame, hClosure⟩ := h.2 h.1
  exact valiant_receipt_imp_sharpCount G hFrame hClosure

/-- CONTRAPOSITIVE CALIBRATION: any kernel falsifier of `TierC34SharpCount`
    (`SharpCountFalsifier35`) refutes the booked external receipt. -/
theorem sharpCountFalsifier35_refutes_receipt36
    (hFals : SharpCountFalsifier35) : ¬ ValiantSharpReceipt36 := by
  intro h
  obtain ⟨G, hFrame, hClosure⟩ := h.2 h.1
  exact valiant_receipt_refutes_falsifier G hFrame hClosure hFals

/-- ABSENCE BOOKING RECORD: everything in `closure(Γ)` that IS received,
    paired with the exact owed external receipt that is NOT. -/
theorem tierc36_verdict (hReceipt : ValiantSharpReceipt36) :
    ClosureGamma36 ∧
      SharpPComplete encCNF SharpThreeSAT ∧
      SharpPMetricComplete encBoolTable ZeroOnePermanent ∧
      TierC34.TierC34SharpCount ∧
      ¬ SharpCountFalsifier35 :=
  ⟨closureGamma36, valiant_sharpThreeSAT_receipt36,
    valiant_zeroOnePermanent_receipt36,
    valiantSharpReceipt36_imp_sharpCount hReceipt,
    fun hFals => sharpCountFalsifier35_refutes_receipt36 hFals hReceipt⟩

end ExactAbsence

section Calibration

#print axioms closureGamma36
#print axioms valiant_sharpThreeSAT_receipt36
#print axioms valiant_zeroOnePermanent_receipt36
#print axioms valiant_oracle_receipt36
#print axioms sharpThreeSAT_poly_imp_all_sharpP36
#print axioms zeroOnePermanent_poly_imp_all_sharpP36
#print axioms sharpP_eq_FP_iff_sharpThreeSAT36
#print axioms sharpP_eq_FP_iff_zeroOnePermanent36
#print axioms cslib_conditional_collapse36
#print axioms valiantReceiptAbsence36_iff_permanent
#print axioms valiantSharpReceipt36_imp_sharpCount
#print axioms sharpCountFalsifier35_refutes_receipt36
#print axioms tierc36_verdict

end Calibration

end TierC36

end FrontierTierC
