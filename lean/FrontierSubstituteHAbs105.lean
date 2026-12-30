/-
  ROOM 105 / SUBSTITUTE hAbs CENSUS -- TIGHTENING THE 377 UNCONDITIONALLY-INHABITED ROWS.
  MODE: grounded. Sole import: FrontierKernelSweep101_b10 (in-repo; sole import
  FrontierTranslation95, pinned transitive cone, 0 sorryAx).

  BEFORE-ROOM CLOSURE CONDITION ([D]): `closure(Γ105)` = `ClosureGamma105`
  := `FrontierKernelSweep101_10.ClosureGamma10110` (b10:46), witnessed by
  `closureGamma105`. Every count, ranking and refusal here is formal on the
  closed ledger of 377 `UNCONDITIONALLY-INHABITED` rows of
  `papers/kernel_sweep_101_summary.json` and their ten witness files; the
  universe outside that ledger is unclosed and a compound of ∞.

  [A] SLIDERULE / HOW TOLERANCE, FIXED IN ADVANCE: 3 compile attempts x 180 s
      wall-clock under `lean-build-slot.ps1 -Owner substitute-habs-105`;
      tolerance = `ExactCertShape k` / `HalfCertShape k`, granularity 1,
      additive < 1 at 2^(n-1), fixed cost degree k; no re-widening; refusal
      `refusal_runtime_budget_105_habs` booked on overrun with exact errors
      and no 4th compile.
  [B] Monty-Hall fractional coverage is legit as search, not as a proof
      obligation; the 377-row distance ranking is a filter, never a witness.
  [C] Unbundle-vs-import are two independent moves: restricted domain S ≠
      Set.univ and missing fixed cost degree k are named separately; no
      field-native hAbs/hPP is imported from the batch JSONs.
  [D] Closure declared as a formal condition per room (above).

  ANTI-ALIAS RULE (papers/recheck_26_102.md): every tightened definition
  below is authored from its own field-native carrier, encoding, value name
  and C14 transform; NO def is an alias of ExactCertShape k,
  SharpPSubsetFP40, HalfCertShape k, ExactEqualityFromCode56,
  NonRelativizingSignPreservingUpperBond56, CountLevelNegation67 or
  thresholdComparisonEQ49. hAbs : ValiantReceiptAbsence36 and hPP are
  NEVER inhabited and NEVER used as hypotheses of a proved bridge.
  `ExactCalibratedWitness105` is an ORDINARY REFUSABLE TERM with slots,
  bonds, price and falsifier: NOT proved, NOT inhabited, no reverse
  direction claimed. No unconditional P = NP or P ≠ NP claim.

  VERDICT SUMMARY: rank 1 (SparseIncoherentRecovery101) is missing exactly
  the bond S = Set.univ; ranks 2..10 (BM5 own-currency record-length rows)
  are missing all five bonds B_S, B_k, B_C14, B_val, B_cal. Each tightened
  field-native statement is kernel-checked to imply SharpPSubsetFP40 and
  ∃ k', ExactCertShape k', and is refuted under hAbs by
  countMap101_refuted_by_hAbs. CROSSES = 0: no crossing is inhabited.
-/

import FrontierKernelSweep101_b10

namespace FrontierSubstituteHAbs105

open FrontierKernelSweep101_10
open FrontierTierC49
open FrontierTierC48
open FrontierTierC46
open FrontierTierC.TierC45
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open FrontierTranslation95
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]) for room 105. -/
def ClosureGamma105 : Prop :=
  FrontierKernelSweep101_10.ClosureGamma10110

/-- WITNESS OF ClosureGamma105: imported, no hypothesis, no added constant. -/
theorem closureGamma105 : ClosureGamma105 :=
  FrontierKernelSweep101_10.closureGamma10110

end ClosureDeclaration

section ManufacturedSubstitute

/-- ORDINARY REFUSABLE TERM (Fig 5 :65-66): the five ExactCalibratedWitness103
    slots [I, encI, S := Set.univ, k, enc, val] and bonds B_S, B_C14, B_val,
    B_cal at fixed cost degree k. Bound before any reduction; NOT inhabited,
    NOT an axiom, NOT a hypothesis hAbs/hPP. Price: [bits] and [actions]
    held apart at fixed k over the N = 2^n full-read floor (Theorem 58.2). -/
def ExactCalibratedWitness105 (I : Type) (encI : I ↪ List Bool)
    (S : Set (CNF ℕ)) (k : ℕ) (enc : CNF ℕ → I) (val : I → ℕ) : Prop :=
  S = Set.univ ∧
  ComputableInPolyDeg k enc encCNF encI ∧
  ComputableInPolyDeg k val encI encNat ∧
  ∀ C ∈ S, val (enc C) = SharpSAT C

/-- KERNEL-CHECKED FORWARD REDUCTION ONLY: any inhabitant lands on
    SharpPSubsetFP40. The reverse direction is NOT claimed. -/
theorem exactCalibratedWitness105_imp_sharpPSubsetFP40 {I : Type}
    (encI : I ↪ List Bool) (S : Set (CNF ℕ)) (k : ℕ)
    (enc : CNF ℕ → I) (val : I → ℕ)
    (h : ExactCalibratedWitness105 I encI S k enc val) : SharpPSubsetFP40 := by
  rcases h with ⟨hS, henc, hval, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 encI enc val henc hval
    (fun C => hcorr C (by rw [hS]; trivial))

/-- CONDITIONAL FALSIFIER: under hAbs every inhabitant is refuted by
    countMap101_refuted_by_hAbs (b01_repaired:97, b10:96). -/
theorem exactCalibratedWitness105_refuted_by_hAbs (hAbs : ValiantReceiptAbsence36)
    {I : Type} (encI : I ↪ List Bool) (S : Set (CNF ℕ)) (k : ℕ)
    (enc : CNF ℕ → I) (val : I → ℕ)
    (h : ExactCalibratedWitness105 I encI S k enc val) : False :=
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (exactCalibratedWitness105_imp_sharpPSubsetFP40 encI S k enc val h)

/-- [C] UNBUNDLE: ∅ ≠ Set.univ is proved from the full-read floor, so the
    empty-domain inhabitant SparseIncoherentRecovery101_empty_inhabited
    (b01_repaired:554) does NOT inhabit the uniform domain. -/
theorem empty_domain_not_univ105 : (∅ : Set (CNF ℕ)) ≠ Set.univ := by
  intro hEq
  obtain ⟨C, _hC⟩ := unboundedSharpSAT101 0
  have hmem : C ∈ (∅ : Set (CNF ℕ)) := by rw [hEq]; trivial
  simp at hmem

end ManufacturedSubstitute

section FalsifierConsistency

/-- EXACT FAILING TERM for every BM5 own-currency record-length witness:
    if val L = L.length on the field's own ledger AND val (enc C) = SharpSAT C
    on Set.univ, then unboundedSharpSAT101 (b10:74) / exists_cnfOfCount49
    (C49:117) forces the C14 transform enc to emit lists of unbounded length
    at fixed cost degree k, against the N = 2^n full-read floor (Thm 58.2). -/
theorem ownCurrencyLength101_failing_term {α : Type} (enc : CNF ℕ → List α)
    (val : List α → ℕ)
    (hown : ∀ L : List α, val L = L.length)
    (hcorr : ∀ C : CNF ℕ, val (enc C) = SharpSAT C)
    (w : ℕ) : ∃ C : CNF ℕ, w < (enc C).length := by
  obtain ⟨C, hC⟩ := unboundedSharpSAT101 w
  refine ⟨C, ?_⟩
  rw [← hown (enc C), hcorr C]
  exact hC

/-- A PRESENCE-ONLY OR RATIONAL CLOSED FORM CANNOT BE THE EXACT-COUNT LEG:
    its own-currency codomain is Bool or ℚ, not ℕ at granularity 1. -/
theorem unboundedSharpSAT101_from_cnfOfCount49 (w : ℕ) :
    ∃ C : CNF ℕ, w < SharpSAT C :=
  unboundedSharpSAT101 w

end FalsifierConsistency

section Rank01

/-- RANK 1 (distance 1): SparseIncoherentRecovery101 (b01_repaired:548,
    witness :554). The ONLY missing bond is B_S: S := Set.univ instead of
    S = ∅. Field-native carrier List ℚ, encI = encList encRat101,
    priced legs at fixed k, exact calibration on Set.univ are kept verbatim. -/
def SparseIncoherentRecoveryTight105 (k : ℕ) : Prop :=
  ∃ (rep : CNF ℕ → List ℚ) (inv : List ℚ → ℕ),
    ComputableInPolyDeg k rep encCNF (encList encRat101) ∧
    ComputableInPolyDeg k inv (encList encRat101) encNat ∧
    ∀ C : CNF ℕ, inv (rep C) = SharpSAT C

theorem SparseIncoherentRecoveryTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : SparseIncoherentRecoveryTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨rep, inv, hrep, hinv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encRat101) rep inv hrep hinv hcorr

theorem SparseIncoherentRecoveryTight105_exists_exactCertShape {k : ℕ}
    (h : SparseIncoherentRecoveryTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (SparseIncoherentRecoveryTight105_imp_sharpPSubsetFP40 h)

theorem SparseIncoherentRecoveryTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ SparseIncoherentRecoveryTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (SparseIncoherentRecoveryTight105_imp_sharpPSubsetFP40 h)

/-- ExactCalibratedWitness105 at carrier List ℚ is literally the tightened
    rank-1 statement: the substitute's own bond, still unpaid. -/
theorem SparseIncoherentRecoveryTight105_iff_exactCalibratedWitness105 (k : ℕ) :
    SparseIncoherentRecoveryTight105 k ↔
      ∃ (rep : CNF ℕ → List ℚ) (inv : List ℚ → ℕ),
        ExactCalibratedWitness105 (List ℚ) (encList encRat101) Set.univ k rep inv := by
  constructor
  · rintro ⟨rep, inv, hrep, hinv, hcorr⟩
    exact ⟨rep, inv, rfl, hrep, hinv, fun C _ => hcorr C⟩
  · rintro ⟨rep, inv, _hS, hrep, hinv, hcorr⟩
    exact ⟨rep, inv, hrep, hinv, fun C => hcorr C trivial⟩

end Rank01

section Rank02

/-- RANK 2 (distance 5): Geometrical_optics101 (b09:425, witness :428),
    carrier List ℕ, field value geometrical_opticsValue, witness fun L => L.length.
    Missing bonds B_S, B_k, B_C14, B_val, B_cal; only those are added on the
    field's own carrier, with encI := encList encNat. -/
def Geometrical_opticsTight105 (k : ℕ) : Prop :=
  ∃ (geometrical_opticsValue : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k geometrical_opticsValue (encList encNat) encNat ∧
    ∀ C : CNF ℕ, geometrical_opticsValue (enc C) = SharpSAT C

theorem Geometrical_opticsTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : Geometrical_opticsTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem Geometrical_opticsTight105_exists_exactCertShape {k : ℕ}
    (h : Geometrical_opticsTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (Geometrical_opticsTight105_imp_sharpPSubsetFP40 h)

theorem Geometrical_opticsTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ Geometrical_opticsTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (Geometrical_opticsTight105_imp_sharpPSubsetFP40 h)

end Rank02

section Rank03

/-- RANK 3 (distance 5): LexicalSenseTaxonomy101 (b01_repaired:589, witness :592),
    carrier List ℕ, field value senseIndex, witness fun L => L.length. -/
def LexicalSenseTaxonomyTight105 (k : ℕ) : Prop :=
  ∃ (senseIndex : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k senseIndex (encList encNat) encNat ∧
    ∀ C : CNF ℕ, senseIndex (enc C) = SharpSAT C

theorem LexicalSenseTaxonomyTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : LexicalSenseTaxonomyTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem LexicalSenseTaxonomyTight105_exists_exactCertShape {k : ℕ}
    (h : LexicalSenseTaxonomyTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (LexicalSenseTaxonomyTight105_imp_sharpPSubsetFP40 h)

theorem LexicalSenseTaxonomyTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ LexicalSenseTaxonomyTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (LexicalSenseTaxonomyTight105_imp_sharpPSubsetFP40 h)

end Rank03

section Rank04

/-- RANK 4 (distance 5): HaplotypeLineageSample101 (b01_repaired:617, witness :620),
    carrier List ℕ, field value coalescentDepth, witness fun L => L.length. -/
def HaplotypeLineageSampleTight105 (k : ℕ) : Prop :=
  ∃ (coalescentDepth : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k coalescentDepth (encList encNat) encNat ∧
    ∀ C : CNF ℕ, coalescentDepth (enc C) = SharpSAT C

theorem HaplotypeLineageSampleTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : HaplotypeLineageSampleTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem HaplotypeLineageSampleTight105_exists_exactCertShape {k : ℕ}
    (h : HaplotypeLineageSampleTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (HaplotypeLineageSampleTight105_imp_sharpPSubsetFP40 h)

theorem HaplotypeLineageSampleTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ HaplotypeLineageSampleTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (HaplotypeLineageSampleTight105_imp_sharpPSubsetFP40 h)

end Rank04

section Rank05

/-- RANK 5 (distance 5): MentoringRelationGraph101 (b01_repaired:682, witness :685),
    carrier List (ℕ × ℕ), field value edgeCount, witness fun E => E.length. -/
def MentoringRelationGraphTight105 (k : ℕ) : Prop :=
  ∃ (edgeCount : List (ℕ × ℕ) → ℕ) (enc : CNF ℕ → List (ℕ × ℕ)),
    ComputableInPolyDeg k enc encCNF (encList (encProd encNat encNat)) ∧
    ComputableInPolyDeg k edgeCount (encList (encProd encNat encNat)) encNat ∧
    ∀ C : CNF ℕ, edgeCount (enc C) = SharpSAT C

theorem MentoringRelationGraphTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : MentoringRelationGraphTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList (encProd encNat encNat))
    enc v henc hv hcorr

theorem MentoringRelationGraphTight105_exists_exactCertShape {k : ℕ}
    (h : MentoringRelationGraphTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (MentoringRelationGraphTight105_imp_sharpPSubsetFP40 h)

theorem MentoringRelationGraphTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ MentoringRelationGraphTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (MentoringRelationGraphTight105_imp_sharpPSubsetFP40 h)

end Rank05

section Rank06

/-- RANK 6 (distance 5): CulturalNarrativeIndex101 (b01_repaired:869, witness :872),
    carrier List ℕ, field value narrativeLength, witness fun L => L.length. -/
def CulturalNarrativeIndexTight105 (k : ℕ) : Prop :=
  ∃ (narrativeLength : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k narrativeLength (encList encNat) encNat ∧
    ∀ C : CNF ℕ, narrativeLength (enc C) = SharpSAT C

theorem CulturalNarrativeIndexTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : CulturalNarrativeIndexTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem CulturalNarrativeIndexTight105_exists_exactCertShape {k : ℕ}
    (h : CulturalNarrativeIndexTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (CulturalNarrativeIndexTight105_imp_sharpPSubsetFP40 h)

theorem CulturalNarrativeIndexTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ CulturalNarrativeIndexTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (CulturalNarrativeIndexTight105_imp_sharpPSubsetFP40 h)

end Rank06

section Rank07

/-- RANK 7 (distance 5): FunctionalDesignChecklist101 (b01_repaired:897, witness :900),
    carrier List Bool, field value checklistSize, witness fun L => L.length. -/
def FunctionalDesignChecklistTight105 (k : ℕ) : Prop :=
  ∃ (checklistSize : List Bool → ℕ) (enc : CNF ℕ → List Bool),
    ComputableInPolyDeg k enc encCNF (encList encBool) ∧
    ComputableInPolyDeg k checklistSize (encList encBool) encNat ∧
    ∀ C : CNF ℕ, checklistSize (enc C) = SharpSAT C

theorem FunctionalDesignChecklistTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : FunctionalDesignChecklistTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encBool) enc v henc hv hcorr

theorem FunctionalDesignChecklistTight105_exists_exactCertShape {k : ℕ}
    (h : FunctionalDesignChecklistTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (FunctionalDesignChecklistTight105_imp_sharpPSubsetFP40 h)

theorem FunctionalDesignChecklistTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ FunctionalDesignChecklistTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (FunctionalDesignChecklistTight105_imp_sharpPSubsetFP40 h)

end Rank07

section Rank08

/-- RANK 8 (distance 5): DisciplinaryGenealogyRecord101 (b01_repaired:939, witness :942),
    carrier List ℕ, field value lineageDepth, witness fun L => L.length. -/
def DisciplinaryGenealogyRecordTight105 (k : ℕ) : Prop :=
  ∃ (lineageDepth : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k lineageDepth (encList encNat) encNat ∧
    ∀ C : CNF ℕ, lineageDepth (enc C) = SharpSAT C

theorem DisciplinaryGenealogyRecordTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : DisciplinaryGenealogyRecordTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem DisciplinaryGenealogyRecordTight105_exists_exactCertShape {k : ℕ}
    (h : DisciplinaryGenealogyRecordTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (DisciplinaryGenealogyRecordTight105_imp_sharpPSubsetFP40 h)

theorem DisciplinaryGenealogyRecordTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ DisciplinaryGenealogyRecordTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (DisciplinaryGenealogyRecordTight105_imp_sharpPSubsetFP40 h)

end Rank08

section Rank09

/-- RANK 9 (distance 5): CriticalDefinitionRecord101 (b01_repaired:951, witness :954),
    carrier List ℕ, field value termCount, witness fun L => L.length. -/
def CriticalDefinitionRecordTight105 (k : ℕ) : Prop :=
  ∃ (termCount : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k termCount (encList encNat) encNat ∧
    ∀ C : CNF ℕ, termCount (enc C) = SharpSAT C

theorem CriticalDefinitionRecordTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : CriticalDefinitionRecordTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem CriticalDefinitionRecordTight105_exists_exactCertShape {k : ℕ}
    (h : CriticalDefinitionRecordTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (CriticalDefinitionRecordTight105_imp_sharpPSubsetFP40 h)

theorem CriticalDefinitionRecordTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ CriticalDefinitionRecordTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (CriticalDefinitionRecordTight105_imp_sharpPSubsetFP40 h)

end Rank09

section Rank10

/-- RANK 10 (distance 5): SeaPowerThesisIndex101 (b02:262, witness :265),
    carrier List ℕ, field value thesisCount, witness fun L => L.length. -/
def SeaPowerThesisIndexTight105 (k : ℕ) : Prop :=
  ∃ (thesisCount : List ℕ → ℕ) (enc : CNF ℕ → List ℕ),
    ComputableInPolyDeg k enc encCNF (encList encNat) ∧
    ComputableInPolyDeg k thesisCount (encList encNat) encNat ∧
    ∀ C : CNF ℕ, thesisCount (enc C) = SharpSAT C

theorem SeaPowerThesisIndexTight105_imp_sharpPSubsetFP40 {k : ℕ}
    (h : SeaPowerThesisIndexTight105 k) : SharpPSubsetFP40 := by
  rcases h with ⟨v, enc, henc, hv, hcorr⟩
  exact countMap101_imp_sharpPSubsetFP40 (encList encNat) enc v henc hv hcorr

theorem SeaPowerThesisIndexTight105_exists_exactCertShape {k : ℕ}
    (h : SeaPowerThesisIndexTight105 k) : ∃ k' : ℕ, ExactCertShape k' :=
  exactCertShape_iff_sharpPSubsetFP40.mpr
    (SeaPowerThesisIndexTight105_imp_sharpPSubsetFP40 h)

theorem SeaPowerThesisIndexTight105_refuted_by_hAbs
    (hAbs : ValiantReceiptAbsence36) (k : ℕ) :
    ¬ SeaPowerThesisIndexTight105 k := fun h =>
  (valiantReceiptAbsence36_iff_not_sharpPSubsetFP40.mp hAbs)
    (SeaPowerThesisIndexTight105_imp_sharpPSubsetFP40 h)

end Rank10

section Calibration

#print axioms closureGamma105
#print axioms exactCalibratedWitness105_imp_sharpPSubsetFP40
#print axioms exactCalibratedWitness105_refuted_by_hAbs
#print axioms empty_domain_not_univ105
#print axioms ownCurrencyLength101_failing_term
#print axioms unboundedSharpSAT101_from_cnfOfCount49
#print axioms SparseIncoherentRecoveryTight105_imp_sharpPSubsetFP40
#print axioms SparseIncoherentRecoveryTight105_exists_exactCertShape
#print axioms SparseIncoherentRecoveryTight105_refuted_by_hAbs
#print axioms SparseIncoherentRecoveryTight105_iff_exactCalibratedWitness105
#print axioms Geometrical_opticsTight105_imp_sharpPSubsetFP40
#print axioms Geometrical_opticsTight105_exists_exactCertShape
#print axioms Geometrical_opticsTight105_refuted_by_hAbs
#print axioms LexicalSenseTaxonomyTight105_imp_sharpPSubsetFP40
#print axioms LexicalSenseTaxonomyTight105_exists_exactCertShape
#print axioms LexicalSenseTaxonomyTight105_refuted_by_hAbs
#print axioms HaplotypeLineageSampleTight105_imp_sharpPSubsetFP40
#print axioms HaplotypeLineageSampleTight105_exists_exactCertShape
#print axioms HaplotypeLineageSampleTight105_refuted_by_hAbs
#print axioms MentoringRelationGraphTight105_imp_sharpPSubsetFP40
#print axioms MentoringRelationGraphTight105_exists_exactCertShape
#print axioms MentoringRelationGraphTight105_refuted_by_hAbs
#print axioms CulturalNarrativeIndexTight105_imp_sharpPSubsetFP40
#print axioms CulturalNarrativeIndexTight105_exists_exactCertShape
#print axioms CulturalNarrativeIndexTight105_refuted_by_hAbs
#print axioms FunctionalDesignChecklistTight105_imp_sharpPSubsetFP40
#print axioms FunctionalDesignChecklistTight105_exists_exactCertShape
#print axioms FunctionalDesignChecklistTight105_refuted_by_hAbs
#print axioms DisciplinaryGenealogyRecordTight105_imp_sharpPSubsetFP40
#print axioms DisciplinaryGenealogyRecordTight105_exists_exactCertShape
#print axioms DisciplinaryGenealogyRecordTight105_refuted_by_hAbs
#print axioms CriticalDefinitionRecordTight105_imp_sharpPSubsetFP40
#print axioms CriticalDefinitionRecordTight105_exists_exactCertShape
#print axioms CriticalDefinitionRecordTight105_refuted_by_hAbs
#print axioms SeaPowerThesisIndexTight105_imp_sharpPSubsetFP40
#print axioms SeaPowerThesisIndexTight105_exists_exactCertShape
#print axioms SeaPowerThesisIndexTight105_refuted_by_hAbs

end Calibration

end FrontierSubstituteHAbs105
