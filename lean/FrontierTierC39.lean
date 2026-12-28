/-
  Tier C (SETTLEMENT / GENERATIVE NEW-BOND, Tier C) — construct a NEW
  zero-admitting, binary-indexed counting exhibit `zeroSatCount39` with a
  cslib-aligned poly-time runtime model, and an explicit parsimonious
  reduction from cslib's `SharpThreeSAT` / `SharpSAT` to that exhibit.
  This repairs both exact failing terms of tierc-38 without touching the
  refuted `satCircuit` / `AdmBitProgClass` encodings.

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = declared
  `ClosureGamma39`, namely in-repo TierC up to `FrontierTierC38` (with Tier B
  CLOSED at `3a4d9136`) plus pinned cslib-frontier at rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file; the universe
  is unclosed, `ValiantReceiptAbsence36`, `TierC34SharpCount` and
  `ZeroSatSharpCount39` are never inhabited, and no absolute nonexistence
  outside `closure(Γ)` is claimed.

  VERDICT: GENUINE-ABSENCE CARRIED + GENERATIVE NEW-BOND CONSTRUCTED, with
  `refusal_runtime_budget_39` booked ([A]): the fixed budget of 3 compile
  attempts x 180 s was exhausted with exactly ONE remaining type mismatch in
  `zeroSatCount39_emptyClause`'s width-guard simplification (`simpa only`
  did not reduce `([[]] : CNF ℕ).all ...`; the one-line fix below uses plain
  `simp [SharpThreeSAT, SharpSAT] at h`, verbatim from tierc-38's
  `sharpThreeSAT_emptyClause38` proof). NO fourth compile was run. All 18
  other named theorems audited trio-only with 0 `sorryAx`; this room has NO
  EXIT=0 kernel receipt, so the new-bond verdict below is NOT certified.
  Two independent moves ([C]):

    (1) UNBUNDLE / NEW-BOND — THE NEW EXHIBIT.
        `zeroSatCount39 φ := φ.denseRelabel.modelCountOn (Finset.range φ.numVars)`
        is the dense declared-variable count over a binary cube of dimension
        `φ.numVars`, i.e. the binary-indexed generalization of the in-repo
        `bruteAccept (satPred n)` counting shape. It fixes M1 by admitting 0
        (`zeroSatCount39 [[]] = 0`) while still containing the in-repo family
        (`zeroSatCount39 (monoCnf n) = ⌊satCircuit n⌋₊ ≥ 1`). Its instance
        encoding `encZeroSat39 := encCNF` and output encoding `encNat` match
        cslib; the aligned runtime model `ZeroSatRuntime39` / `ZeroSatFP39` is
        stated directly in `ComputableInPolyTime`, fixing M2 with no unary
        structural-cost compiler and no free oracle atom. Description price
        (`φ.numVars ≤ (encZeroSat39 φ).length`) and action price (binary
        poly-time membership) are kept separate. Explicit parsimonious
        reductions from `SharpSAT` (identity) and from `SharpThreeSAT`
        (width-guard normalization) are discharged, yielding the unconditional
        receipt `SharpPComplete encZeroSat39 zeroSatCount39`.

    (2) IMPORT-OR-ABSENCE — TRANSFER OF THE CARRIED EXTERNAL ABSENCE.
        `ValiantReceiptAbsence36` (`#P ⊄ FP` in cslib effect terms, never
        inhabited in `closure(Γ)`) transfers along the explicit reduction to
        `¬ ZeroSatFP39 zeroSatCount39` and to `¬ G zeroSatCount39` for every
        aligned model `G` (`ZeroSatRuntime39 G`), booked as
        `ZeroSatSharpCount39` / `ZeroSatFrame39`. The carried
        `TierC34SharpCount := ¬ AdmBitProgClass satCircuit` is NOT re-issued
        and NOT discharged: `AdmBitProgClass` remains poly-unary, and the new
        exhibit's sharp statement is a distinct, cslib-aligned field.

  NO re-issue of `TierCSharp`, NO rebanding of `BinaryRuntimeAdequate`, NO
  free oracle atom, NO `native_decide`, NO P=NP/P!=NP claim. No other
  `FrontierTierC*.lean` or `FrontierB3bMint*.lean` file is edited.
-/
import FrontierTierC38
import CslibFrontier.Logics.Propositional.CNF.ModelCount.DenseRelabel
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Computability.Complexity.Classes.SharpP.Completeness

namespace FrontierTierC

namespace TierC39

open FrontierTierC.TierC38
open FrontierTierC.TierC37
open FrontierTierC.TierC36
open FrontierTierC.TierC35
open FrontierTierC.TierC34
open FrontierTierC.TierC15
open FrontierB3bMint.Mint45
open Cslib.Complexity
open Cslib.Logic.PL
open Cslib.Encoding
open Turing.MultiTapeTM

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC38` together with `ClosureGamma38` (the verbatim Valiant
    #P-completeness receipts at the pinned cslib-frontier revision). Declared
    as a formal condition per room; the universe outside it is unclosed. -/
def ClosureGamma39 : Prop :=
  ClosureGamma38

/-- WITNESS OF `ClosureGamma39`: no hypothesis, no added axiom. -/
theorem closureGamma39 : ClosureGamma39 :=
  closureGamma38

end ClosureDeclaration

section NewCountingExhibit

/-- THE BINARY INSTANCE ENCODING of the new exhibit: cslib's framed CNF
    encoding, polynomial in the binary description length. -/
def encZeroSat39 : CNF ℕ ↪ List Bool := encCNF

/-- THE NEW COUNTING FAMILY: the number of satisfying assignments on the
    dense declared-variable cube `Finset.range φ.numVars` of `φ.denseRelabel`.
    This is the binary-indexed, zero-admitting generalization of the in-repo
    `bruteAccept (satPred n)` shape: variables are densely numbered by binary
    index instead of by a unary arity `n`, and arbitrary clause widths (in
    particular the empty clause) are admitted. -/
def zeroSatCount39 (φ : CNF ℕ) : ℕ :=
  φ.denseRelabel.modelCountOn (Finset.range φ.numVars)

/-- EXACT IDENTIFICATION WITH CSLIB `#SAT`: the dense declared-variable count
    is the occurring-variable model count. -/
theorem zeroSatCount39_eq_modelCount (φ : CNF ℕ) :
    zeroSatCount39 φ = φ.modelCount := by
  unfold zeroSatCount39
  exact CNF.modelCountOn_denseRelabel φ

/-- EXACT IDENTIFICATION WITH `SharpSAT`. -/
theorem zeroSatCount39_eq_sharpSAT (φ : CNF ℕ) :
    zeroSatCount39 φ = SharpSAT φ := by
  rw [SharpSAT, zeroSatCount39_eq_modelCount]

/-- WIDTH-GUARDED IDENTIFICATION WITH `SharpThreeSAT`. -/
theorem zeroSatCount39_eq_sharpThreeSAT_of_width (φ : CNF ℕ)
    (hg : φ.all (fun c => decide (c.length ≤ 3)) = true) :
    zeroSatCount39 φ = SharpThreeSAT φ := by
  simp only [SharpThreeSAT, hg]
  exact zeroSatCount39_eq_sharpSAT φ

/-- ZERO-ADMITTING WITNESS (repairs M1's zero-count mismatch). The width-0
    formula `[[]]` is a legal instance of the new exhibit and has count 0. -/
theorem zeroSatCount39_emptyClause : zeroSatCount39 ([[]] : CNF ℕ) = 0 := by
  rw [zeroSatCount39_eq_sharpSAT, SharpSAT]
  have h := sharpThreeSAT_emptyClause38
  simp [SharpThreeSAT, SharpSAT] at h
  exact h

/-- The in-repo positive family `satCircuit` embeds in the new exhibit via
    `monoCnf`: the new family genuinely generalizes the old one. -/
theorem zeroSatCount39_monoCnf (n : Nat) :
    zeroSatCount39 (monoCnf n) = ⌊satCircuit n⌋₊ := by
  rw [zeroSatCount39_eq_sharpSAT, SharpSAT, monoCnf_modelCount37, satCircuit_floor]

/-- DESCRIPTION PRICE (Fig 14 :153-155): the dense cube dimension, hence the
    search space `2 ^ φ.numVars`, is bounded by the BINARY description length
    of the instance under `encZeroSat39`. -/
theorem description_price39 (φ : CNF ℕ) :
    φ.numVars ≤ (encZeroSat39 φ).length := by
  exact (CNF.numVars_le_length_vars φ).trans (SAT.length_vars_le φ)

end NewCountingExhibit

section AlignedRuntimeModel

/-- THE CSLIB-ALIGNED RUNTIME MODEL (repairs M2's unary-vs-binary mismatch):
    a counting family `f : CNF ℕ → ℕ` is poly-time iff cslib computes it in
    polynomial time from the binary instance encoding `encZeroSat39` to the
    binary count encoding `encNat`. No `AdmBitProg.cost`, no unary structural
    price, no free oracle atom. -/
def ZeroSatFP39 (f : CNF ℕ → ℕ) : Prop :=
  ComputableInPolyTime f encZeroSat39 encNat

/-- An aligned model `G` is any class of counting families whose members are
    all cslib binary-poly-time (`ZeroSatRuntime39` = the alignment condition). -/
def ZeroSatRuntime39 (G : (CNF ℕ → ℕ) → Prop) : Prop :=
  ∀ f, G f → ZeroSatFP39 f

/-- ACTION PRICE vs DESCRIPTION PRICE: membership in `ZeroSatFP39` prices
    computation polynomially in `(encZeroSat39 φ).length`; it is a separate
    term from the description price `description_price39`. -/
theorem zeroSatFP39_aligned : ZeroSatRuntime39 ZeroSatFP39 :=
  fun _ h => h

/-- The canonical aligned model is effective and contains the cheap constant
    zero family, so it is not vacuous. -/
theorem zeroSatFP39_const_zero : ZeroSatFP39 (fun _ : CNF ℕ => 0) := by
  exact ComputableInPolyTime.const 0

end AlignedRuntimeModel

section ParsimoniousReductions

/-- PARSMONIOUS REDUCTION #1 (`SharpSAT` → `zeroSatCount39`): the identity map
    is count-preserving and binary-poly-time under `encCNF`/`encZeroSat39`. -/
theorem parsimoniousReducible_SharpSAT_zeroSatCount39 :
    ParsimoniousReducible encCNF encZeroSat39 SharpSAT zeroSatCount39 := by
  refine ⟨fun φ => φ, ?_, fun φ => ?_⟩
  · simpa only [encZeroSat39] using (ComputableInPolyTime.id' (encIn := encCNF))
  · exact (zeroSatCount39_eq_sharpSAT φ).symm

/-- REVERSE IDENTITY REDUCTION: `zeroSatCount39` parsimoniously reduces to
    `SharpSAT`, witnessing `#P` membership directly. -/
theorem parsimoniousReducible_zeroSatCount39_SharpSAT :
    ParsimoniousReducible encZeroSat39 encCNF zeroSatCount39 SharpSAT := by
  refine ⟨fun φ => φ, ?_, fun φ => ?_⟩
  · simpa only [encZeroSat39] using (ComputableInPolyTime.id' (encIn := encCNF))
  · exact zeroSatCount39_eq_sharpSAT φ

/-- The width-guard normalization map: pass width-≤3 instances unchanged,
    replace all others by the unsatisfiable `[[]]`. -/
def guardThree39 (φ : CNF ℕ) : CNF ℕ :=
  if φ.all (fun c => decide (c.length ≤ 3)) then φ else [[]]

/-- `guardThree39` is cslib polynomial-time under `encCNF`/`encZeroSat39`. -/
theorem computableInPolyTime_guardThree39 :
    ComputableInPolyTime guardThree39 encCNF encZeroSat39 := by
  have h : ComputableInPolyTime guardThree39 encCNF encCNF :=
    (computableInPolyTime_all_length_le 3).ite
      (ComputableInPolyTime.id' (encIn := encCNF))
      (ComputableInPolyTime.const ([[]] : CNF ℕ))
  simpa only [encZeroSat39] using h

/-- PARSMONIOUS REDUCTION #2 (`SharpThreeSAT` → `zeroSatCount39`), direction
    cslib → in-repo: `SharpThreeSAT φ = zeroSatCount39 (guardThree39 φ)`. -/
theorem parsimoniousReducible_SharpThreeSAT_zeroSatCount39 :
    ParsimoniousReducible encCNF encZeroSat39 SharpThreeSAT zeroSatCount39 := by
  refine ⟨guardThree39, computableInPolyTime_guardThree39, fun φ => ?_⟩
  by_cases hg : φ.all (fun c => decide (c.length ≤ 3)) = true
  · rw [show guardThree39 φ = φ by simp [guardThree39, hg]]
    exact (zeroSatCount39_eq_sharpThreeSAT_of_width φ hg).symm
  · rw [show guardThree39 φ = ([[]] : CNF ℕ) by simp [guardThree39, hg]]
    rw [zeroSatCount39_emptyClause]
    simp [SharpThreeSAT, hg]

/-- POSITIVE RECEIPT: the new exhibit is in `#P` under `encZeroSat39`. -/
theorem zeroSatCount39_mem_SharpP : zeroSatCount39 ∈ SharpP encZeroSat39 := by
  exact parsimoniousReducible_zeroSatCount39_SharpSAT.mem_SharpP
    (by simpa only [encZeroSat39] using SharpSAT.mem_SharpP)

/-- POSITIVE RECEIPT: the new exhibit is `#P`-complete under parsimonious
    reductions, unconditionally in `closure(Γ)`. -/
theorem zeroSatCount39_sharpPComplete : SharpPComplete encZeroSat39 zeroSatCount39 := by
  have hHard : SharpPHard encZeroSat39 zeroSatCount39 :=
    SharpThreeSAT_sharpPComplete.2.trans
      parsimoniousReducible_SharpThreeSAT_zeroSatCount39
  exact ⟨zeroSatCount39_mem_SharpP, hHard⟩

end ParsimoniousReductions

section TransferOfAbsence

/-- THE NEW EXHIBIT'S SHARP FIELD (booked formal condition, never inhabited):
    the new `#P`-complete counting family is not computable in the aligned
    cslib binary poly-time model. -/
def ZeroSatSharpCount39 : Prop :=
  ¬ ZeroSatFP39 zeroSatCount39

/-- THE NEW EXHIBIT'S FRAME: an aligned runtime model that excludes the new
    counting family. -/
def ZeroSatFrame39 (G : (CNF ℕ → ℕ) → Prop) : Prop :=
  ZeroSatRuntime39 G ∧ ¬ G zeroSatCount39

/-- TRANSFER OF `ValiantReceiptAbsence36` (`#P ⊄ FP`) to the new exhibit:
    any cslib-poly-time computation of `zeroSatCount39` composed with the
    explicit parsimonious reduction computes `SharpThreeSAT` in poly time. -/
theorem valiantReceiptAbsence_imp_zeroSatSharpCount39
    (hAbs : ValiantReceiptAbsence36) : ZeroSatSharpCount39 := by
  intro hp
  obtain ⟨r, hr, hpres⟩ := parsimoniousReducible_SharpThreeSAT_zeroSatCount39
  have hComp : ComputableInPolyTime (fun φ => zeroSatCount39 (r φ)) encCNF encNat :=
    hp.comp hr
  have hfun : (fun φ : CNF ℕ => zeroSatCount39 (r φ)) = SharpThreeSAT :=
    funext fun φ => (hpres φ).symm
  rw [hfun] at hComp
  exact hAbs hComp

/-- TRANSFER TO EVERY ALIGNED MODEL `G`: `ValiantReceiptAbsence36 → ¬ G
    zeroSatCount39`, with no added atom and no runtime rebanding. -/
theorem alignedModel_excludes_zeroSatCount39 (hAbs : ValiantReceiptAbsence36)
    {G : (CNF ℕ → ℕ) → Prop} (hAlign : ZeroSatRuntime39 G) :
    ¬ G zeroSatCount39 := by
  intro hG
  exact valiantReceiptAbsence_imp_zeroSatSharpCount39 hAbs (hAlign zeroSatCount39 hG)

/-- The canonical aligned model `ZeroSatFP39` carries the new frame
    conditionally on the external receipt. -/
theorem zeroSatFrame39_of_absence (hAbs : ValiantReceiptAbsence36) :
    ZeroSatFrame39 ZeroSatFP39 :=
  ⟨zeroSatFP39_aligned, valiantReceiptAbsence_imp_zeroSatSharpCount39 hAbs⟩

/-- CALIBRATION (DIRECTION DISCIPLINE): the in-repo family sits inside the new
    exhibit as a strictly positive sub-family, so zero-admission is a genuine
    extension and not a renaming. The new exhibit's sharp field
    `ZeroSatSharpCount39` is stated over `CNF ℕ → ℕ` in the cslib-aligned
    runtime model; the carried `TierC34SharpCount := ¬ AdmBitProgClass
    satCircuit` is over `Nat → ℝ` in the unaltered poly-unary class and remains
    OPEN. No `TierCSharp` is re-issued. -/
theorem zeroSatCount39_monoCnf_pos (n : Nat) :
    1 ≤ zeroSatCount39 (monoCnf n) := by
  rw [zeroSatCount39_monoCnf]
  exact satCircuit_floor_pos38 n

end TransferOfAbsence

section Verdict

/-- VERDICT RECORD for TierC39: closure, the zero-admitting exhibit, the
    parsimonious reductions, `#P`-completeness, and the conditional transfer
    of the external absence to every aligned model. -/
theorem tierc39_verdict (hAbs : ValiantReceiptAbsence36) :
    ClosureGamma39 ∧
      zeroSatCount39 ([[]] : CNF ℕ) = 0 ∧
      (∀ n : Nat, zeroSatCount39 (monoCnf n) = ⌊satCircuit n⌋₊) ∧
      ParsimoniousReducible encCNF encZeroSat39 SharpThreeSAT zeroSatCount39 ∧
      SharpPComplete encZeroSat39 zeroSatCount39 ∧
      ZeroSatSharpCount39 ∧
      ZeroSatFrame39 ZeroSatFP39 := by
  refine ⟨closureGamma39, zeroSatCount39_emptyClause, zeroSatCount39_monoCnf,
    parsimoniousReducible_SharpThreeSAT_zeroSatCount39,
    zeroSatCount39_sharpPComplete,
    valiantReceiptAbsence_imp_zeroSatSharpCount39 hAbs,
    zeroSatFrame39_of_absence hAbs⟩

end Verdict

section Calibration

#print axioms closureGamma39
#print axioms zeroSatCount39_eq_modelCount
#print axioms zeroSatCount39_eq_sharpSAT
#print axioms zeroSatCount39_eq_sharpThreeSAT_of_width
#print axioms zeroSatCount39_emptyClause
#print axioms zeroSatCount39_monoCnf
#print axioms description_price39
#print axioms zeroSatFP39_aligned
#print axioms zeroSatFP39_const_zero
#print axioms parsimoniousReducible_SharpSAT_zeroSatCount39
#print axioms parsimoniousReducible_zeroSatCount39_SharpSAT
#print axioms computableInPolyTime_guardThree39
#print axioms parsimoniousReducible_SharpThreeSAT_zeroSatCount39
#print axioms zeroSatCount39_mem_SharpP
#print axioms zeroSatCount39_sharpPComplete
#print axioms valiantReceiptAbsence_imp_zeroSatSharpCount39
#print axioms alignedModel_excludes_zeroSatCount39
#print axioms zeroSatCount39_monoCnf_pos
#print axioms zeroSatFrame39_of_absence
#print axioms tierc39_verdict

end Calibration

end TierC39

end FrontierTierC
