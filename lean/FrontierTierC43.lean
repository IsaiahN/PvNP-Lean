/-
  Tier C (PARALLEL ROOM 2/3, Arora–Barak Lemma 17.7 easy direction and the PP hub, Tier C43).
  MODE: grounded. User word: "proceed and use as many rooms as needed to multithread
  or parallelize."

  SINGLE ROOM QUESTION: Over cslib's `PP`, `SharpP`, `P`, `FP` definitions, prove
  `#P = FP → PP = P` (Arora–Barak Lemma 17.7, easy direction, PDF p.371) and wire
  the `PP` hub into `tierc_40`'s chain: state the exact relationship between
  `MissingSharpCountToPNeNP40 ≡ (P = NP ⇒ #P = FP)`, `P = NP ⇒ PP = P`,
  `sharpPSubsetFP40_imp_pEqNP40`, and cslib's Toda `PH_subset_PWithSharpPOracle` /
  `PWithPPOracle_eq_PWithSharpPOracle` (`P^PP = P^#P`).

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ)` = in-repo TierC up to
  `FrontierTierC41` + TierB CLOSED (`3a4d9136`) + cslib-frontier at pinned rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared in-file as
  `ClosureGamma43` (definitionally `TierC40.ClosureGamma40`, which is exactly
  `TierC41.ClosureGamma41`; `FrontierTierC41` is not imported because sibling
  rooms run in parallel). `hAbs : ValiantReceiptAbsence36`,
  `MissingSharpCountToPNeNP40`, `P = NP ⇒ PP = P` and `PPHubConverse43`
  (tierc-42's converse) are NEVER inhabited. No unconditional P=NP/P!=NP claim,
  no absolute nonexistence outside `closure(Γ)`.

  VERDICT: EASY DIRECTION DISCHARGED (kernel-checked) + SINGLE OPEN LEG NAMED.

    (1) DISCHARGED: `#P = FP → PP = P` uniformly over encodings
        (`sharpPSubsetFP40_imp_pPEqP43`), where `#P = FP` is tierc-40's
        `SharpPSubsetFP40` (cslib `SharpP enc` vs
        `ComputableInPolyTime _ enc encNat`, including `FP ⊆ #P` by
        `mem_SharpP_of_polyTime`) and `PP = P` is `PPEqP43`.
        Two independent kernel derivations agree:
          - DIRECT (Arora–Barak Lemma 17.7 p.371): `exists_SharpP_testBit_of_mem_PP`
            gives a `#P` function `f` and a polynomial `q` with
            `a ∈ A ↔ (f a).testBit (q.eval (enc a).length) = true`;
            `#P ⊆ FP` makes `f` binary-poly-time and `binary_testBit_binary`
            makes the bit a `P` decider (`pp_mem_of_sharpPSubsetFP40`).
          - HUB: `PP ⊆ P^#P` (`PP_subset_PWithSharpPOracle`) and
            `#P ⊆ FP ⇒ P^#P ⊆ P` (`PWithSharpPOracle_subset_P_of_SharpP_subset`),
            with `P ⊆ PP` (`P_subset_BPP.trans BPP_subset_PP`)
            (`pp_subset_P_of_sharpPSubsetFP40_hub`).
        Combined with tierc-40's `sharpPSubsetFP40_imp_pEqNP40`, the single
        hypothesis `#P = FP` collapses `NP`, `PP`, `PH`, `P^#P` and `P^PP`
        all to `P` (`tierc40_pp_hub_wiring43`).

    (2) DISCHARGED (Toda/PP hub wiring): cslib's `PWithPPOracle_eq_PWithSharpPOracle`
        (`P^PP = P^#P`) and `PH_subset_PWithPPOracle` (`PH ⊆ P^PP`, Toda)
        put `PP` at the hub: `PP = P ⇒ PH = P` (`pPEqP43_imp_PH_eq_P43`, via
        `exists_PP_extension` + `PWithOracle_eq_P`), and `PP = P ⇒ P = NP`
        (`pPEqP43_imp_pEqNP40`, via `NP_subset_PP`). Consequently
        `MissingSharpCountToPNeNP40 ≡ (P = NP ⇒ #P = FP)` implies
        `P = NP ⇒ PP = P` (`missingSharpCount43_imp_pEqNP_imp_pPEqP43`).
        The reverse implication is NOT discharged here: it requires tierc-42's
        converse `PP = P ⇒ #P = FP`, named as `PPHubConverse43`, never inhabited.
        Modulo that named condition,
        `(P = NP → PP = P) ↔ (P = NP ↔ PP = P) ↔ MissingSharpCountToPNeNP40`.

    (3) THE SINGLE OPEN LEG is `P = NP ⇒ PP = P`. Nothing in `closure(Γ)` proves
        or refutes it; no unconditional collapse is claimed.

  SLIDERULE REFUSAL ([A]): fixed budget 3 compile attempts x 180 s wall-clock
  under `lean-build-slot.ps1` with verified child-`lean` kill on timeout and
  `Get-Process lean` confirmed empty after each attempt. Drift books a named
  refusal; tolerance is never re-widened. Monty-Hall fractional coverage ([B])
  is search only, not a proof obligation. Two independent moves ([C]):
  UNBUNDLE (direct count-bit proof vs oracle-hub proof; easy leg vs open leg)
  and IMPORT-OR-ABSENCE (import cslib's exact PP/#P/oracle theorems; book the
  missing converse `PPHubConverse43` and the open `P = NP ⇒ PP = P`).

  NO `native_decide`, NO `sorry`/`admit`/`axiom`, NO `hAbs` or
  `MissingSharpCountToPNeNP40` hypothesis introduced, NO unconditional
  P=NP/P!=NP claim. No other `FrontierTierC*.lean` file is edited.
-/
import FrontierTierC40
import CslibFrontier.Computability.Complexity.Classes.PP.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.CountingEquivalence
import CslibFrontier.Computability.Complexity.Classes.Oracle.PP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Tactic.PolyTime

namespace FrontierTierC

namespace TierC43

open FrontierTierC.TierC40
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

-- Implicit ε, γ in imported frontier-link lambdas appear only in the
-- expected proposition type, not in the lambda body.
set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC41`, Tier B CLOSED at `3a4d9136`, and cslib-frontier at
    pinned rev `4e3058677529fddd9cbef66184387b976c00e4b0`. Since
    `TierC41.ClosureGamma41 := TierC40.ClosureGamma40`, this is exactly that
    closure; declared as a formal condition per room, universe outside unclosed. -/
def ClosureGamma43 : Prop :=
  TierC40.ClosureGamma40

/-- WITNESS OF `ClosureGamma43`: no hypothesis, no added axiom. -/
theorem closureGamma43 : ClosureGamma43 :=
  TierC40.closureGamma40

/-- `#P = FP` in cslib's effect terms: tierc-40's uniform
    `SharpPSubsetFP40` (`∀ enc f, f ∈ SharpP enc ↔ ComputableInPolyTime f enc encNat`),
    which contains `FP ⊆ #P` by `mem_SharpP_of_polyTime`. Named here for the
    Arora–Barak statement, never inhabited. -/
def SharpPEqFP43 : Prop :=
  TierC40.SharpPSubsetFP40

/-- `PP = P` uniformly over encodings, in cslib's decision-class terms. Named
    here as the target of Lemma 17.7's easy direction, never inhabited. -/
def PPEqP43 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), PP enc = P enc

/-- TIERC-42'S CONVERSE as a formal condition per room ([D]): `PP = P ⇒ #P = FP`.
    It belongs to sibling room tierc_42 and is NOT proved or inhabited here. -/
def PPHubConverse43 : Prop :=
  PPEqP43 → SharpPEqFP43

/-- THE SINGLE OPEN LEG: `P = NP ⇒ PP = P`. Named as a formal condition per
    room ([D]), NEVER inhabited in `closure(Γ)`. -/
def PEqNP_imp_PPEqP43 : Prop :=
  TierC40.PEqNP40 → PPEqP43

end ClosureDeclaration

section EasyDirection

/-- DISCHARGED (helper): `#P ⊆ FP` at every encoding, extracted from
    tierc-40's equality-form hypothesis. -/
theorem sharpP_subset_FP43 (h : SharpPEqFP43) {α : Type} (enc : α ↪ List Bool) :
    SharpP enc ⊆ {f : α → ℕ | ComputableInPolyTime f enc encNat} := by
  intro f hf
  exact (h enc f).1 hf

/-- **ARORA–BARAK LEMMA 17.7, EASY DIRECTION (direct count-bit form, PDF p.371).**
    If `#P = FP`, every `PP` problem is decided by a polynomial-time bit query
    to a `#P` count, hence is in `P`. The `#P` test-bit certificate is cslib's
    `exists_SharpP_testBit_of_mem_PP`; the bit of a binary-poly-time natural
    function at a polynomial position is computed by `binary_testBit_binary`. -/
theorem pp_mem_of_sharpPEqFP43 {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (h : SharpPEqFP43) (hA : A ∈ PP enc) : A ∈ P enc := by
  classical
  obtain ⟨f, hf, q, hq⟩ := exists_SharpP_testBit_of_mem_PP hA
  have hfFP : ComputableInPolyTime f enc encNat := sharpP_subset_FP43 h enc hf
  let bit : α → Bool := fun a => (f a).testBit (q.eval (enc a).length)
  have hbit : ComputableInPolyTime bit enc encBool := by
    dsimp only [bit]
    exact ComputableInPolyTime.binary_testBit_binary hfFP (by polytime)
  refine ⟨bit, hbit, fun a => ?_⟩
  simpa only [bit] using hq a

/-- DISCHARGED (oracle-hub derivation of the same inclusion, [C] unbundled):
    `PP ⊆ P^#P ⊆ P` from `PP_subset_PWithSharpPOracle` and
    `PWithSharpPOracle_subset_P_of_SharpP_subset`, with `P ⊆ PP` from
    `P_subset_BPP.trans BPP_subset_PP`. -/
theorem pp_subset_P_of_sharpPEqFP43_hub (h : SharpPEqFP43) {α : Type}
    (enc : α ↪ List Bool) : PP enc ⊆ P enc :=
  (PP_subset_PWithSharpPOracle (enc := enc)).trans
    (PWithSharpPOracle_subset_P_of_SharpP_subset (sharpP_subset_FP43 h encBits))

/-- **ARORA–BARAK LEMMA 17.7, EASY DIRECTION: `#P = FP → PP = P`**
    uniformly over cslib encodings. Kernel-checked modulo `h : SharpPEqFP43`;
    `h` is never inhabited in `closure(Γ)`, so no unconditional theorem. -/
theorem sharpPEqFP43_imp_pPEqP43 (h : SharpPEqFP43) : PPEqP43 := by
  intro α enc
  exact Set.Subset.antisymm
    (fun A hA => pp_mem_of_sharpPEqFP43 h hA)
    (P_subset_BPP.trans BPP_subset_PP)

/-- DISCHARGED: the direct and hub derivations of `PP ⊆ P` agree, and both
    are realized by the uniform equality `PPEqP43`. -/
theorem sharpPEqFP43_imp_pPEqP43_hub_agrees (h : SharpPEqFP43) {α : Type}
    (enc : α ↪ List Bool) :
    (sharpPEqFP43_imp_pPEqP43 h enc).subset =
      pp_subset_P_of_sharpPEqFP43_hub h enc :=
  rfl

/-- DISCHARGED: the single hypothesis `#P = FP` gives tierc-40's `P = NP` and
    this room's `PP = P` together. -/
theorem sharpPEqFP43_imp_pEqNP_and_pPEqP43 (h : SharpPEqFP43) :
    TierC40.PEqNP40 ∧ PPEqP43 :=
  ⟨TierC40.sharpPSubsetFP40_imp_pEqNP40 h, sharpPEqFP43_imp_pPEqP43 h⟩

end EasyDirection

section TodaPPHub

/-- DISCHARGED (cslib Toda, PP form): `PH ⊆ P^PP`. -/
theorem toda_PH_subset_PWithPPOracle43 {α : Type} (enc : α ↪ List Bool) :
    PH enc ⊆ PWithPPOracle enc :=
  PH_subset_PWithPPOracle (enc := enc)

/-- DISCHARGED (cslib Toda, #P form): `PH ⊆ P^#P`, already wired into
    tierc-40's `sharpPSubsetFP40_imp_pEqNP40`. -/
theorem toda_PH_subset_PWithSharpPOracle43 {α : Type} (enc : α ↪ List Bool) :
    PH enc ⊆ PWithSharpPOracle enc :=
  PH_subset_PWithSharpPOracle (enc := enc)

/-- DISCHARGED (cslib `P^PP = P^#P`): the two counting oracles are the same
    polynomial-time power. -/
theorem ppOracle_eq_sharpPOracle43 {α : Type} (enc : α ↪ List Bool) :
    PWithPPOracle enc = PWithSharpPOracle enc :=
  PWithPPOracle_eq_PWithSharpPOracle enc

/-- DISCHARGED: `#P = FP` collapses BOTH counting oracles to `P`. -/
theorem sharpPEqFP43_imp_ppOracle_eq_P43 (h : SharpPEqFP43) {α : Type}
    (enc : α ↪ List Bool) :
    PWithPPOracle enc = P enc ∧ PWithSharpPOracle enc = P enc := by
  have hSharp : PWithSharpPOracle enc = P enc :=
    (PWithSharpPOracle_subset_P_of_SharpP_subset (sharpP_subset_FP43 h encBits)).antisymm
      P_subset_PWithSharpPOracle
  have hPP : PWithPPOracle enc = P enc := by
    rw [ppOracle_eq_sharpPOracle43 enc]
    exact hSharp
  exact ⟨hPP, hSharp⟩

/-- DISCHARGED: `P^PP ⊆ P` from `PP = P`, via cslib's total `PP` word extension
    `exists_PP_extension` and `PWithOracle_eq_P`. -/
theorem pWithPPOracle_subset_P_of_pPEqP43 (hQ : PPEqP43) {α : Type}
    (enc : α ↪ List Bool) : PWithPPOracle enc ⊆ P enc := by
  intro L hL
  obtain ⟨β, encβ, B, hB, hprog⟩ := hL
  obtain ⟨C, hC, hCB⟩ := exists_PP_extension hB
  have hCP : C ∈ P encBits := (hQ encBits) ▸ hC
  exact (PWithOracle_eq_P hCP enc).subset
    (hprog.exists_computableInPolyTimeWithOracle hCB)

/-- DISCHARGED (Toda/PP hub collapse): `PP = P ⇒ PH = P` uniformly. Since
    `PH ⊆ P^PP = P^#P` (Toda) and `PP = P` makes `P^PP ⊆ P`, the entire
    polynomial hierarchy collapses to `P`. -/
theorem pPEqP43_imp_PH_eq_P43 (hQ : PPEqP43) {α : Type}
    (enc : α ↪ List Bool) : PH enc = P enc :=
  Set.Subset.antisymm
    ((toda_PH_subset_PWithPPOracle43 enc).trans
      (pWithPPOracle_subset_P_of_pPEqP43 hQ enc))
    P_subset_PH

/-- DISCHARGED: `PP = P ⇒ P = NP` uniformly, by `NP ⊆ PP` (`NP_subset_PP`).
    This is the direction that makes `P = NP ⇒ PP = P` strictly stronger than
    `P = NP` and identifies it as the single open leg. -/
theorem pPEqP43_imp_pEqNP40 (hQ : PPEqP43) : TierC40.PEqNP40 := by
  intro α enc
  exact (Set.Subset.antisymm (NP_subset_PP.trans (hQ enc).subset) P_subset_NP).symm

end TodaPPHub

section ExactRelationship

/-- DISCHARGED: `MissingSharpCountToPNeNP40 ≡ (P = NP ⇒ #P = FP)` implies the
    open leg `P = NP ⇒ PP = P`, by composing tierc-40's equivalence with this
    room's easy direction `sharpPEqFP43_imp_pPEqP43`. -/
theorem missingSharpCount43_imp_pEqNP_imp_pPEqP43
    (hM : TierC40.MissingSharpCountToPNeNP40) : PEqNP_imp_PPEqP43 := by
  intro hN
  exact sharpPEqFP43_imp_pPEqP43
    (TierC40.missing_iff_PEqNP_imp_sharpPSubset40.1 hM hN)

/-- DISCHARGED (conditional on tierc-42's named converse, never inhabited here):
    `P = NP ⇒ PP = P` is EQUIVALENT to `MissingSharpCountToPNeNP40`, hence to
    `P = NP ⇒ #P = FP`. Reverse direction uses `PPHubConverse43`; forward
    direction is unconditional (above). -/
theorem pEqNP_imp_pPEqP43_iff_missingSharpCount43 (h42 : PPHubConverse43) :
    PEqNP_imp_PPEqP43 ↔ TierC40.MissingSharpCountToPNeNP40 := by
  constructor
  · intro hNQ
    exact TierC40.missing_iff_PEqNP_imp_sharpPSubset40.2
      (fun hN => h42 (hNQ hN))
  · exact missingSharpCount43_imp_pEqNP_imp_pPEqP43

/-- DISCHARGED (conditional on `PPHubConverse43`): because `PP = P ⇒ P = NP`
    is unconditional, the open leg `P = NP ⇒ PP = P` is equivalent to the
    biconditional `P = NP ↔ PP = P`, which in turn is equivalent to
    `MissingSharpCountToPNeNP40`. -/
theorem pEqNP_iff_pPEqP43_iff_missingSharpCount43 (h42 : PPHubConverse43) :
    (TierC40.PEqNP40 ↔ PPEqP43) ↔ TierC40.MissingSharpCountToPNeNP40 := by
  constructor
  · intro h
    exact TierC40.missing_iff_PEqNP_imp_sharpPSubset40.2
      (fun (hN' : TierC40.PEqNP40) => h42 (h.1 hN'))
  · intro hM
    exact ⟨fun (hN' : TierC40.PEqNP40) =>
        missingSharpCount43_imp_pEqNP_imp_pPEqP43 hM hN',
      fun (hQ' : PPEqP43) => pPEqP43_imp_pEqNP40 hQ'⟩

/-- DISCHARGED: the open leg, once inhabited, is equivalent to `PP = P` and
    collapses `PH` to `P` (by Toda through the `PP` hub). -/
theorem pEqNP_imp_pPEqP43_collapses43 (hNQ : PEqNP_imp_PPEqP43)
    (hN : TierC40.PEqNP40) {α : Type} (enc : α ↪ List Bool) :
    PPEqP43 ∧ PH enc = P enc ∧ TierC40.PEqNP40 := by
  have hQ : PPEqP43 := hNQ (hN : TierC40.PEqNP40)
  exact ⟨hQ, pPEqP43_imp_PH_eq_P43 hQ enc, pPEqP43_imp_pEqNP40 hQ⟩

/-- THE TIERC-40 ↔ PP-HUB WIRING (kernel term, hypothesis `h : SharpPEqFP43`
    only, never inhabited in `closure(Γ)`): everything the easy direction
    yields when `#P = FP` is supplied, with `MissingSharpCountToPNeNP40`,
    `PEqNP_imp_PPEqP43` and `PPHubConverse43` left OUT of the conclusion. -/
theorem tierc40_pp_hub_wiring43 (h : SharpPEqFP43) :
    ClosureGamma43 ∧
      TierC40.PEqNP40 ∧ PPEqP43 ∧
      (∀ {α : Type} (enc : α ↪ List Bool),
        PH enc = P enc ∧ PWithSharpPOracle enc = P enc ∧
          PWithPPOracle enc = P enc) ∧
      (TierC40.MissingSharpCountToPNeNP40 → PEqNP_imp_PPEqP43) ∧
      (PPEqP43 → TierC40.PEqNP40) ∧
      (PPHubConverse43 →
        (PEqNP_imp_PPEqP43 ↔ TierC40.MissingSharpCountToPNeNP40)) := by
  refine ⟨closureGamma43,
    TierC40.sharpPSubsetFP40_imp_pEqNP40 h,
    sharpPEqFP43_imp_pPEqP43 h,
    fun {α} enc => ?_,
    missingSharpCount43_imp_pEqNP_imp_pPEqP43,
    pPEqP43_imp_pEqNP40,
    pEqNP_imp_pPEqP43_iff_missingSharpCount43⟩
  obtain ⟨hPP, hSharp⟩ := sharpPEqFP43_imp_ppOracle_eq_P43 h enc
  exact ⟨Set.Subset.antisymm
      ((toda_PH_subset_PWithPPOracle43 enc).trans hPP.subset)
      P_subset_PH,
    hSharp, hPP⟩

end ExactRelationship

section Calibration

#print axioms closureGamma43
#print axioms sharpP_subset_FP43
#print axioms pp_mem_of_sharpPEqFP43
#print axioms pp_subset_P_of_sharpPEqFP43_hub
#print axioms sharpPEqFP43_imp_pPEqP43
#print axioms sharpPEqFP43_imp_pPEqP43_hub_agrees
#print axioms sharpPEqFP43_imp_pEqNP_and_pPEqP43
#print axioms toda_PH_subset_PWithPPOracle43
#print axioms toda_PH_subset_PWithSharpPOracle43
#print axioms ppOracle_eq_sharpPOracle43
#print axioms sharpPEqFP43_imp_ppOracle_eq_P43
#print axioms pWithPPOracle_subset_P_of_pPEqP43
#print axioms pPEqP43_imp_PH_eq_P43
#print axioms pPEqP43_imp_pEqNP40
#print axioms missingSharpCount43_imp_pEqNP_imp_pPEqP43
#print axioms pEqNP_imp_pPEqP43_iff_missingSharpCount43
#print axioms pEqNP_iff_pPEqP43_iff_missingSharpCount43
#print axioms pEqNP_imp_pPEqP43_collapses43
#print axioms tierc40_pp_hub_wiring43

end Calibration

end TierC43

end FrontierTierC
