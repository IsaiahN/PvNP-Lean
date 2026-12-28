/-
  Tier C (REDUCED FINAL SYNTHESIS, Tier C45, substituting the now-complete
  Arora-Barak Lemma 17.7 into tierc_40). MODE: grounded.

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = in-repo TierC up to
  `FrontierTierC42` + TierB CLOSED (`3a4d9136`) + cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as
  `ClosureGamma45`, witnessed by `closureGamma45`; since `FrontierTierC41`..43
  add no closure atom, `ClosureGamma45 := TierC42.ClosureGamma42` is
  definitionally `TierC40.ClosureGamma40`. `hAbs : ValiantReceiptAbsence36`
  and the reduced open leg `PEqNP_imp_PPEqP45 : PEqNP40 → PPEqP43` are FORMAL
  CONDITIONS PER ROOM, NEVER INHABITED.

  VERDICT: REDUCED SYNTHESIS DISCHARGED (kernel-checked, conditional).
    (1) `pp_eq_p_imp_sharpP_eq_FP42` (tierc_42, Arora-Barak Lemma 17.7
        nontrivial direction `PP = P ⇒ #P = FP`) and
        `sharpPEqFP43_imp_pPEqP43` (tierc_43, easy direction) together give
        the unconditional equivalence `PPEqP43 ↔ SharpPEqFP43`, so
        tierc-43's named `PPHubConverse43` is now a kernel theorem
        (`ppHubConverse43_holds`).
    (2) Consequently the exact reduction
        `missing_iff_PEqNP_imp_PPEqP45 :
          MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)`
        is a kernel theorem with NO extra hypothesis, and
        `p_vs_NP_conditional45 (hAbs) (hPP : PEqNP40 → PPEqP43) :
          P encCNF ≠ NP encCNF` leaves NO other hypothesis in its conclusion.
    (3) Equivalent forms of the single remaining open leg are kernel-checked:
        `P = NP ⇒ PP = P`, `NP ⊆ P ⇒ PP ⊆ P`, `P^NP ⊆ P ⇒ PP ⊆ P`
        (canonical NP oracle `encCNF '' SAT`), `P = NP ⇒ #P = FP`,
        `P = NP ↔ PP = P`, and `MissingSharpCountToPNeNP40`. Its
        oracle-separability is external corroboration only (not a kernel
        receipt): there are oracles with `P^A = NP^A` and `PP^A ≠ P^A`, so
        the leg does not relativize and is not provable from `closure(Γ)`.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s
  wall-clock under `lean-build-slot.ps1` with verified child-`lean` kill on
  timeout and `Get-Process lean` confirmed empty. No widening, no fourth
  attempt. Monty-Hall fractional coverage ([B]) is search only, never a proof
  obligation. Two independent moves ([C]): UNBUNDLE the formerly compound
  residue into (i) Lemma 17.7's two directions (already closed in tierc_42/43)
  and (ii) the single reduced open leg; IMPORT-OR-ABSENCE: import the exact
  tierc-40/42/43 + cslib receipts and book the reduced leg, never inhabited.
  Closure is a formal condition per room ([D]); unclosed universe unasserted.
  NO `native_decide`, NO `sorry`/`admit`/`axiom`, NO unconditional
  P=NP/P!=NP claim, NO other file edited.
-/
import FrontierTierC42
import FrontierTierC43
import FrontierTierC40
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Tactic.PolyTime

namespace FrontierTierC

namespace TierC45

open FrontierTierC.TierC40
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC39
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

-- Implicit ε, γ in the mint_153 frontier-link lambdas appear only in the
-- expected proposition type, not in the lambda body.
set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC42`, Tier B CLOSED at `3a4d9136`, and the pinned
    cslib-frontier revision. Declared as a formal condition per room; the
    universe outside it is unclosed. -/
def ClosureGamma45 : Prop :=
  TierC42.ClosureGamma42

/-- WITNESS OF `ClosureGamma45`: no hypothesis, no added axiom. -/
theorem closureGamma45 : ClosureGamma45 :=
  TierC42.closureGamma42

/-- THE SINGLE REMAINING OPEN LEG, in reduced class-equality form. Formal
    condition per room ([D]), NEVER inhabited in `closure(Γ)`. -/
def PEqNP_imp_PPEqP45 : Prop :=
  PEqNP40 → PPEqP43

/-- BOOKED EXTERNAL CONDITION: the reduced open leg is oracle-separable and
    outside `closure(Γ)`. Named here for booking only, NEVER inhabited. -/
def ReducedOpenLeg45 : Prop :=
  PEqNP_imp_PPEqP45

end ClosureDeclaration

section Lemma17PointSeven

/-- DISCHARGED (bridge between tierc-42's and tierc-43's effect terms):
    `SharpPEqFP42` (`SharpP enc = FP enc`) gives `SharpPEqFP43`
    (`∀ enc f, f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat`). -/
theorem sharpPEqFP42_imp_sharpPEqFP43 (h : SharpPEqFP42) : SharpPEqFP43 := by
  intro α enc f
  simpa only [TierC42.FP, Set.mem_ofPred_eq] using (Set.ext_iff.mp (h enc) f)

/-- DISCHARGED (reverse bridge, [C] unbundled): `SharpPEqFP43` gives
    `SharpPEqFP42`, using `mem_SharpP_of_polyTime` for `FP ⊆ #P`. -/
theorem sharpPEqFP43_imp_sharpPEqFP42 (h : SharpPEqFP43) : SharpPEqFP42 := by
  intro α enc
  apply Set.Subset.antisymm
  · intro f hf
    exact (h enc f).1 hf
  · intro f hf
    exact mem_SharpP_of_polyTime hf

/-- **ARORA-BARAK LEMMA 17.7, FULL EQUIVALENCE (kernel theorem in `closure(Γ)`):**
    `PP = P ↔ #P = FP`, uniformly over encodings. Forward: tierc-42
    `pp_eq_p_imp_sharpP_eq_FP42`; reverse: tierc-43
    `sharpPEqFP43_imp_pPEqP43`. Neither side is inhabited. -/
theorem lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 : PPEqP43 ↔ SharpPEqFP43 := by
  constructor
  · intro hQ
    exact sharpPEqFP42_imp_sharpPEqFP43 (pp_eq_p_imp_sharpP_eq_FP42 hQ)
  · exact sharpPEqFP43_imp_pPEqP43

/-- DISCHARGED: tierc-43's named condition `PPHubConverse43` is now a kernel
    theorem (tierc-42's nontrivial direction). -/
theorem ppHubConverse43_holds : PPHubConverse43 :=
  fun hQ => sharpPEqFP42_imp_sharpPEqFP43 (pp_eq_p_imp_sharpP_eq_FP42 hQ)

end Lemma17PointSeven

section ReducedEquivalences

/-- DISCHARGED: from the reduced open leg, `P = NP` gives `#P = FP`. -/
theorem leg45_imp_sharpPSubsetFP40 (hLeg : PEqNP_imp_PPEqP45)
    (hN : PEqNP40) : SharpPSubsetFP40 :=
  sharpPEqFP42_imp_sharpPEqFP43 (pp_eq_p_imp_sharpP_eq_FP42 (hLeg hN))

/-- **THE EXACT REDUCTION (now an unconditional kernel theorem):**
    `MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43)`. Forward uses
    tierc-43's `#P = FP ⇒ PP = P`; reverse uses tierc-42's
    `PP = P ⇒ #P = FP` substituted into tierc-40's
    `ValiantReceiptAbsence36 ↔ ¬ SharpPSubsetFP40`. Neither side is inhabited. -/
theorem missing_iff_PEqNP_imp_PPEqP45 :
    MissingSharpCountToPNeNP40 ↔ (PEqNP40 → PPEqP43) := by
  constructor
  · exact missingSharpCount43_imp_pEqNP_imp_pPEqP43
  · intro hLeg hAbs hN
    exact (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs)
      (leg45_imp_sharpPSubsetFP40 hLeg hN)

/-- DISCHARGED: the open leg is exactly the `#P = FP` converse. -/
theorem leg45_iff_PEqNP_imp_sharpPSubsetFP45 :
    PEqNP_imp_PPEqP45 ↔ (PEqNP40 → SharpPSubsetFP40) := by
  constructor
  · exact leg45_imp_sharpPSubsetFP40
  · intro h hN
    exact sharpPEqFP43_imp_pPEqP43 (h hN)

/-- DISCHARGED: the open leg is exactly the biconditional `P = NP ↔ PP = P`
    (one direction is unconditional by `pPEqP43_imp_pEqNP40`). -/
theorem leg45_iff_PEqNP_iff_PPEqP45 :
    PEqNP_imp_PPEqP45 ↔ (PEqNP40 ↔ PPEqP43) := by
  constructor
  · intro h
    exact ⟨h, pPEqP43_imp_pEqNP40⟩
  · intro h
    exact h.1

/-- DISCHARGED: tierc-43's conditional biconditional-to-missing equivalence is
    now unconditional because `PPHubConverse43` is discharged. -/
theorem pEqNP_iff_pPEqP_iff_missingSharpCount45 :
    (PEqNP40 ↔ PPEqP43) ↔ MissingSharpCountToPNeNP40 :=
  pEqNP_iff_pPEqP43_iff_missingSharpCount43 ppHubConverse43_holds

/-- **REDUCED FINAL SYNTHESIS, THE P vs NP THEOREM BY NAME.** Modulo
    `hAbs : ValiantReceiptAbsence36` and the single reduced open leg
    `hPP : PEqNP40 → PPEqP43`, with NO other hypothesis in the conclusion.
    Neither hypothesis is inhabited in `closure(Γ)`: conditional only. -/
theorem p_vs_NP_conditional45 (hAbs : ValiantReceiptAbsence36)
    (hPP : PEqNP40 → PPEqP43) : P encCNF ≠ NP encCNF :=
  p_vs_NP_conditional40 hAbs (missing_iff_PEqNP_imp_PPEqP45.2 hPP)

end ReducedEquivalences

section InclusionAndOracleForms

/-- INCLUSION FORM OF THE LEG: `NP ⊆ P ⇒ PP ⊆ P`. -/
def NPSubsetPImpPPSubsetP45 : Prop :=
  (∀ {α : Type} (enc : α ↪ List Bool), NP enc ⊆ P enc) →
  (∀ {α : Type} (enc : α ↪ List Bool), PP enc ⊆ P enc)

/-- DISCHARGED: `P = NP` iff `NP ⊆ P` (using `P ⊆ NP`). -/
theorem PEqNP40_iff_NP_subset_P45 :
    PEqNP40 ↔ ∀ {α : Type} (enc : α ↪ List Bool), NP enc ⊆ P enc := by
  constructor
  · intro h α enc
    exact (h enc).symm.subset
  · intro h α enc
    exact (Set.Subset.antisymm (h enc) P_subset_NP).symm

/-- DISCHARGED: `PP = P` iff `PP ⊆ P` (using `P ⊆ BPP ⊆ PP`). -/
theorem PPEqP43_iff_PP_subset_P45 :
    PPEqP43 ↔ ∀ {α : Type} (enc : α ↪ List Bool), PP enc ⊆ P enc := by
  constructor
  · intro h α enc
    exact (h enc).subset
  · intro h α enc
    exact Set.Subset.antisymm (h enc) (P_subset_BPP.trans BPP_subset_PP)

/-- DISCHARGED EQUIVALENCE #1: the reduced open leg in inclusion form
    `NP ⊆ P ⇒ PP ⊆ P`. -/
theorem leg45_iff_NPSubsetP_imp_PPSubsetP45 :
    PEqNP_imp_PPEqP45 ↔ NPSubsetPImpPPSubsetP45 := by
  unfold PEqNP_imp_PPEqP45 NPSubsetPImpPPSubsetP45
  rw [PEqNP40_iff_NP_subset_P45, PPEqP43_iff_PP_subset_P45]

/-- CANONICAL NP ORACLE: the encodings of satisfiable CNF formulas. -/
def NPOracle45 : Set (List Bool) :=
  encCNF '' SAT

/-- ORACLE FORM OF THE LEG: `P^NP ⊆ P` at the canonical NP oracle. -/
def PNPSubsetP45 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), PWithOracle NPOracle45 enc ⊆ P enc

/-- DISCHARGED: `SAT ∈ P^{encCNF '' SAT}` by one oracle query to its own
    image encoding, with the reduction computed in polynomial time by copying
    the input encoding. -/
theorem sat_mem_PWithOracle_NPOracle45 : SAT ∈ PWithOracle NPOracle45 encCNF := by
  classical
  refine ⟨fun a => decide (encCNF a ∈ NPOracle45), ?_, ?_⟩
  · exact (computableInPolyTimeWithOracle_mem NPOracle45).preprocess
      (ComputableInPolyTime.of_eq (fun _ : CNF ℕ => rfl))
  · intro a
    simp only [decide_eq_true_eq, NPOracle45, Set.mem_image]
    constructor
    · intro ha
      exact ⟨a, ha, rfl⟩
    · rintro ⟨b, hb, hba⟩
      exact encCNF.injective hba ▸ hb

/-- DISCHARGED: `P = NP` iff `P^{encCNF '' SAT} ⊆ P`. Forward: Cook-Levin
    puts `encCNF '' SAT ∈ NP encBits`, hence in `P encBits`, and
    `PWithOracle_eq_P` collapses the oracle. Reverse: `SAT` is decidable with
    one oracle query, hence in `P encCNF`, and Cook-Levin globalizes. -/
theorem PEqNP40_iff_PNPSubsetP45 : PEqNP40 ↔ PNPSubsetP45 := by
  constructor
  · intro h α enc
    have hO : NPOracle45 ∈ P encBits := by
      change encCNF '' SAT ∈ P encBits
      rw [h encBits]
      exact image_SAT_mem_NP
    exact (PWithOracle_eq_P hO enc).subset
  · intro h
    exact CookLevin.SAT_npComplete.P_eq_NP_of_mem_P (h encCNF sat_mem_PWithOracle_NPOracle45)

/-- DISCHARGED EQUIVALENCE #2: the reduced open leg in oracle form
    `P^NP ⊆ P ⇒ PP ⊆ P`. -/
theorem leg45_iff_PNPSubsetP_imp_PPSubsetP45 :
    PEqNP_imp_PPEqP45 ↔
      (PNPSubsetP45 → ∀ {α : Type} (enc : α ↪ List Bool), PP enc ⊆ P enc) := by
  unfold PEqNP_imp_PPEqP45
  rw [PEqNP40_iff_PNPSubsetP45, PPEqP43_iff_PP_subset_P45]

end InclusionAndOracleForms

section FinalReducedSynthesis

/-- **REDUCED FINAL SYNTHESIS (kernel term).** Everything dischargeable in
    `closure(Γ)` once `hAbs` and the single reduced open leg are supplied as
    formal conditions, with `MissingSharpCountToPNeNP40`, `PPHubConverse43`
    and every other hypothesis OUT of the conclusion. -/
theorem tierc45_reduced_synthesis (hAbs : ValiantReceiptAbsence36)
    (hLeg : PEqNP_imp_PPEqP45) :
    ClosureGamma45 ∧
      P encCNF ≠ NP encCNF ∧
      SharpPNotSubsetFP40 ∧
      ¬ SharpPSubsetFP40 ∧
      (PPEqP43 ↔ SharpPEqFP43) ∧
      (MissingSharpCountToPNeNP40 ↔ PEqNP_imp_PPEqP45) ∧
      (PEqNP40 → SharpPSubsetFP40) ∧
      (PEqNP40 ↔ PPEqP43) ∧
      (PEqNP40 ↔ PNPSubsetP45) ∧
      NPSubsetPImpPPSubsetP45 ∧
      (PNPSubsetP45 → ∀ {α : Type} (enc : α ↪ List Bool), PP enc ⊆ P enc) ∧
      ZeroSatSharpCount39 ∧
      ZeroSatFrame39 ZeroSatFP39 ∧
      (ValiantReceiptAbsence36 ↔ ZeroSatSharpCount39) := by
  refine ⟨closureGamma45,
    p_vs_NP_conditional45 hAbs hLeg,
    valiantReceiptAbsence36_iff_sharpPNotSubsetFP40.1 hAbs,
    valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs,
    lemma17_7_pp_eq_p_iff_sharpP_eq_FP45,
    missing_iff_PEqNP_imp_PPEqP45,
    leg45_imp_sharpPSubsetFP40 hLeg,
    leg45_iff_PEqNP_iff_PPEqP45.1 hLeg,
    PEqNP40_iff_PNPSubsetP45,
    leg45_iff_NPSubsetP_imp_PPSubsetP45.1 hLeg,
    leg45_iff_PNPSubsetP_imp_PPSubsetP45.1 hLeg,
    valiantReceiptAbsence_imp_zeroSatSharpCount39 hAbs,
    zeroSatFrame39_of_absence hAbs,
    valiantReceiptAbsence36_iff_zeroSatSharpCount39⟩

end FinalReducedSynthesis

section Calibration

#print axioms closureGamma45
#print axioms sharpPEqFP42_imp_sharpPEqFP43
#print axioms sharpPEqFP43_imp_sharpPEqFP42
#print axioms lemma17_7_pp_eq_p_iff_sharpP_eq_FP45
#print axioms ppHubConverse43_holds
#print axioms leg45_imp_sharpPSubsetFP40
#print axioms missing_iff_PEqNP_imp_PPEqP45
#print axioms leg45_iff_PEqNP_imp_sharpPSubsetFP45
#print axioms leg45_iff_PEqNP_iff_PPEqP45
#print axioms pEqNP_iff_pPEqP_iff_missingSharpCount45
#print axioms p_vs_NP_conditional45
#print axioms PEqNP40_iff_NP_subset_P45
#print axioms PPEqP43_iff_PP_subset_P45
#print axioms leg45_iff_NPSubsetP_imp_PPSubsetP45
#print axioms sat_mem_PWithOracle_NPOracle45
#print axioms PEqNP40_iff_PNPSubsetP45
#print axioms leg45_iff_PNPSubsetP_imp_PPSubsetP45
#print axioms tierc45_reduced_synthesis

end Calibration

end TierC45

end FrontierTierC
