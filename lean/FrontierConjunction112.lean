/-
  Tier C (CONJUNCTION RECEIPT, room conjunction_112). MODE: grounded.

  USER DIRECTION: "at this point, it might be easier just to prove
  ¬(hAbs ∧ hPP)" — motivated by the logical consequence
  hAbs ∧ hPP ↔ ¬ PEqNP40, which makes ¬(hAbs ∧ hPP) equivalent to
  uniform P = NP. This room KERNEL-RECEIPTS that exact equivalence and
  closes the shortcut honestly: proving ¬(hAbs ∧ hPP) IS proving P = NP;
  proving hAbs ∧ hPP IS proving uniform P ≠ NP. NO unconditional proof
  or refutation of PEqNP40, ValiantReceiptAbsence36, PPEqP43,
  hAbs ∧ hPP, or ¬(hAbs ∧ hPP) is possible or claimed; none of them is
  smuggled as a hypothesis of an unconditional theorem.

  SOLE IN-REPO IMPORT: FrontierTierC45 (and its transitive cone).

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `ClosureGamma112 :=
  TierC45.ClosureGamma45`, i.e. in-repo TierC up to `FrontierTierC42` +
  TierB CLOSED (`3a4d9136`) + cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as a
  formal condition per room; the universe outside it is unclosed and
  unasserted. Every theorem below is conditional or an equivalence of
  uninhabited Props; no side is inhabited in `closure(Γ)`.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: 3 compile attempts
  x 180 s wall-clock under `lean-build-slot.ps1` with serialized slot
  `-Owner conjunction-112`, verified child-`lean` kill on timeout, and
  `Get-Process lean` confirmed empty. No widening, no fourth attempt;
  on overrun book `refusal_runtime_budget_112` with exact errors.
  Monty-Hall fractional coverage ([B]) is search only, never a proof
  obligation. Two independent moves ([C]): UNBUNDLE the compound residue
  into named errors (E1 `¬ hAbs ↔ PP = P`, forward direction of
  `hAbs ∧ hPP → ¬ PEqNP40`, reverse direction `¬ PEqNP40 → hAbs ∧ hPP`)
  vs IMPORT-OR-ABSENCE of the exact tierc_40/43/45 + cslib receipts,
  with the reduced open leg and `hAbs` booked and NEVER inhabited.

  NO unproven constants, NO native computation oracles, NO unconditional
  P=NP or P≠NP claim, NO edit to any existing file.
-/
import FrontierTierC45

namespace FrontierTierC

namespace Conjunction112

open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): inherited verbatim from
    tierc_45; declared as a formal condition per room, universe outside
    unclosed. -/
def ClosureGamma112 : Prop :=
  TierC45.ClosureGamma45

/-- WITNESS OF `ClosureGamma112`: no new hypothesis, no new primitive. -/
theorem closureGamma112 : ClosureGamma112 :=
  TierC45.closureGamma45

/-- SHORTCUT BOOKING: the requested target `¬(hAbs ∧ hPP)` is equivalent
    to `PEqNP40`, and `hAbs ∧ hPP` is equivalent to `¬ PEqNP40`. Neither
    side is inhabited; named here only to book the exact equivalence,
    NEVER used as a hypothesis of an unconditional theorem. -/
def ShortcutTarget112 : Prop :=
  ¬ (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43))

end ClosureDeclaration

section ExactEquivalence

/-- DISCHARGED (E1): `¬ ValiantReceiptAbsence36 ↔ PP = P`. Chain:
    `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40`
    (`FrontierTierC40.lean:149`), classical double-negation elimination,
    `SharpPEqFP43 = SharpPSubsetFP40` (`FrontierTierC43.lean:120`), and
    Arora-Barak Lemma 17.7 `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`
    (`FrontierTierC45.lean:122`). -/
theorem not_hAbs_iff_PPEqP43 : ¬ ValiantReceiptAbsence36 ↔ PPEqP43 := by
  classical
  simpa only [valiantReceiptAbsence36_iff_not_sharpPSubsetFP40, SharpPEqFP43] using
    (not_not.trans lemma17_7_pp_eq_p_iff_sharpP_eq_FP45.symm :
      ¬ ¬ SharpPEqFP43 ↔ PPEqP43)

/-- DISCHARGED: `¬ hAbs` forces `hPP` (excludes the `(F,F)` world). -/
theorem not_hAbs_imp_hPP :
    ¬ ValiantReceiptAbsence36 → (PEqNP40 → PPEqP43) :=
  fun hn _ => not_hAbs_iff_PPEqP43.1 hn

/-- DISCHARGED (forward half of the conjunction equivalence): assume
    `PEqNP40`, apply `hPP` to get `PPEqP43`, convert to `SharpPSubsetFP40`
    via Lemma 17.7 and `SharpPEqFP43 = SharpPSubsetFP40`, contradict `hAbs`. -/
theorem hAbs_and_hPP_imp_not_PEqNP40 (hAbs : ValiantReceiptAbsence36)
    (hPP : PEqNP40 → PPEqP43) : ¬ PEqNP40 := by
  intro hN
  have hS : SharpPEqFP43 := lemma17_7_pp_eq_p_iff_sharpP_eq_FP45.1 (hPP hN)
  exact (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.1 hAbs) hS

/-- DISCHARGED (reverse half): uniform `¬ PEqNP40` gives `hAbs` by the
    contrapositive of `sharpPSubsetFP40_imp_pEqNP40`
    (`FrontierTierC40.lean:180`) and
    `valiantReceiptAbsence36_iff_not_sharpPSubsetFP40`; `hPP` is vacuous. -/
theorem not_PEqNP40_imp_hAbs_and_hPP (hNot : ¬ PEqNP40) :
    ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43) := by
  constructor
  · exact valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.2
      (fun hS => hNot (sharpPSubsetFP40_imp_pEqNP40 hS))
  · intro hN
    exact False.elim (hNot hN)

/-- **THE EXACT EQUIVALENCE (kernel theorem, no hypothesis):** the
    user's conjunction `hAbs ∧ hPP` is uniformly `P ≠ NP`. -/
theorem hAbs_and_hPP_iff_not_PEqNP40 :
    (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ ¬ PEqNP40 :=
  ⟨fun h => hAbs_and_hPP_imp_not_PEqNP40 h.1 h.2, not_PEqNP40_imp_hAbs_and_hPP⟩

/-- **CLASSICAL NEGATION OF THE EQUIVALENCE:** proving `¬(hAbs ∧ hPP)`
    IS proving uniform `P = NP`. -/
theorem not_hAbs_and_hPP_iff_PEqNP40 :
    ¬ (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔ PEqNP40 := by
  classical
  simpa only [hAbs_and_hPP_iff_not_PEqNP40] using
    (not_not : ¬ ¬ PEqNP40 ↔ PEqNP40)

/-- DISCHARGED: uniform `¬ PEqNP40` is exactly `p_vs_NP_conditional45`'s
    stated conclusion `P encCNF ≠ NP encCNF`, by Cook-Levin globalization
    `cookLevin_PEqNP40_iff_encCNF` (`FrontierTierC40.lean:192`). -/
theorem not_PEqNP40_iff_P_ne_NP_encCNF112 :
    ¬ PEqNP40 ↔ P encCNF ≠ NP encCNF := by
  simp only [cookLevin_PEqNP40_iff_encCNF]

end ExactEquivalence

section Conditional45Audit

/-- DISCHARGED: uniform `¬ PEqNP40` implies the `p_vs_NP_conditional45`
    conclusion at `encCNF`. -/
theorem not_PEqNP40_imp_P_ne_NP_encCNF112 (hNot : ¬ PEqNP40) :
    P encCNF ≠ NP encCNF :=
  not_PEqNP40_iff_P_ne_NP_encCNF112.1 hNot

/-- **THE SHORTCUT CLOSED HONESTLY:** `p_vs_NP_conditional45`'s two
    hypotheses are equivalent to uniform `¬ PEqNP40`, which is equivalent
    to (and hence implies) its own stated conclusion `P encCNF ≠ NP encCNF`.
    The conjunction is a REPACKAGING of `P ≠ NP`, not a weakening. -/
theorem conditional45_hypotheses_equivalent_to_conclusion_uniform :
    (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔
      ¬ PEqNP40 ∧ P encCNF ≠ NP encCNF := by
  constructor
  · intro h
    have hNot : ¬ PEqNP40 := hAbs_and_hPP_imp_not_PEqNP40 h.1 h.2
    exact ⟨hNot, p_vs_NP_conditional45 h.1 h.2⟩
  · rintro ⟨hNot, _⟩
    exact not_PEqNP40_imp_hAbs_and_hPP hNot

/-- DISCHARGED: exact composition of the equivalence with the Cook-Levin
    form; `p_vs_NP_conditional45` carries no third hypothesis. -/
theorem conditional45_hypotheses_iff_conclusion_only :
    (ValiantReceiptAbsence36 ∧ (PEqNP40 → PPEqP43)) ↔
      (P encCNF ≠ NP encCNF) :=
  hAbs_and_hPP_iff_not_PEqNP40.trans not_PEqNP40_iff_P_ne_NP_encCNF112

end Conditional45Audit

section Calibration

#print axioms closureGamma112
#print axioms not_hAbs_iff_PPEqP43
#print axioms not_hAbs_imp_hPP
#print axioms hAbs_and_hPP_imp_not_PEqNP40
#print axioms not_PEqNP40_imp_hAbs_and_hPP
#print axioms hAbs_and_hPP_iff_not_PEqNP40
#print axioms not_hAbs_and_hPP_iff_PEqNP40
#print axioms not_PEqNP40_iff_P_ne_NP_encCNF112
#print axioms not_PEqNP40_imp_P_ne_NP_encCNF112
#print axioms conditional45_hypotheses_equivalent_to_conclusion_uniform
#print axioms conditional45_hypotheses_iff_conclusion_only

end Calibration

end Conjunction112

end FrontierTierC
