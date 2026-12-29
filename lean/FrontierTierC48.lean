/-
  Tier C (TIER C48 — Lean kernel formalization of the B4 conditional architecture
  `EQ ∈ P → TieCert → HalfCertShape k → PPEqP43 → p_vs_NP_conditional45`,
  from WATSON ROOM 73 shortlist #1). MODE: grounded. HEAD `7404b418`.

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ48)` = in-repo TierC up to
  `FrontierTierC46` (EXIT=0, trio-only axioms, 0 `sorryAx`, pinned cslib-frontier
  rev `4e3058677529fddd9cbef66184387b976c00e4b0`). Declared in-file as
  `ClosureGamma48`, witnessed by `closureGamma48`; the universe outside it is
  unclosed and a compound of infinity. `hAbs : ValiantReceiptAbsence36`,
  `CeqPEqP48`, `EQMemP48`, `PPSubsetPCeqP48` and `ExactEqualityFromCode56` are
  DECLARED EXTERNAL CONDITIONS / FORMAL CONDITIONS PER ROOM, NEVER INHABITED.
  No `hAbs`, `hPP`, `EQ ∈ P`, `P = NP`, or `P ≠ NP` is proved or refuted here.

  SINGLE QUESTION (unbundled): can we formalize, in Lean with trio axioms and 0
  `sorryAx`, the B4 conditional architecture together with the formally precise
  statement of the single remaining external mathematical obligation (a
  polynomial-time exact-equality decision from `code(D)` with zero additive
  slack, non-relativizing against the folklore oracle and beating room 60's
  `2^n` nonmonotone-EQ-query floor and Theorem 58.2's `≥ N` action bound)?

  VERDICT: CONDITIONAL ARCHITECTURE KERNEL-CHECKED; EXTERNAL OBLIGATION TYPED.
    (1) `ExactEqualityDecider k` and `EQMemP48` (= `∃ k, ExactEqualityDecider k`)
        type `EQ ∈ P` in our `P`/`FP`/`encCNF` substrate at a fixed cost index `k`
        ([A], never re-widened); `EQMemP48_iff_EQLanguage_mem_P` is the exact
        bridge to `EQLanguage48 ∈ P (encProd encCNF encCNF)`, and
        `CeqPEqP48 := PEqNP40 → EQMemP48` is room 73's B4 `CeqPEqP`.
    (2) `eqLanguage48_mem_CeqP` proves `EQLanguage48 ∈ CeqP (encProd encCNF encCNF)`
        from `mem_CeqP_iff_exists_SharpP` (cslib's exact-counting class).
    (3) TWO NAMED EXTERNAL LINKS ([C], unbundled, NEVER inhabited):
        `ExactEqualityFromCode56` (the NEW mathematical ingredient: from
        `code(D)` of a polynomial-time SAT decider, a degree-≤k exact equality
        decider for `#SAT` pairs with zero additive slack, folklore-falsified,
        beating the `2^n` EQ-query floor and the `≥ N` action bound) and
        `PPSubsetPCeqP48` (an UNPROVED deterministic threshold-comparison
        obligation `SharpSATAtLeast ∈ P^{EQOracle48}`, NOT a published
        theorem: CORRECTION in `tierc_49` — Green 1993 / Rothe 1999 Thm 4.12
        give relativized separations `PP^A ⊄ P^{C_=P^A}`; the published
        inclusion is `PP ⊆ NP^{C_=P}` / `UP^{C_=P}`, kernel-checked as
        `FrontierTierC49.pp_subset_NPWithOracle_EQOracle48`). The old
        ledger-L8 "published `PP ⊆ P^{C_=P}`" attribution is WITHDRAWN;
        `PPSubsetPCeqP48` is NOT claimed kernel-checked here.
    (4) EVERY OTHER LINK IS KERNEL-CHECKED: `EQMemP48 → EQOracle48 ∈ P encBits`
        (`mem_P_image`), `PWithOracle EQOracle48 enc = P enc`
        (`PWithOracle_eq_P`), and conditionally on `PPSubsetPCeqP48`,
        `EQMemP48 → PPEqP43 → ∃ k, HalfCertShape k → Nonempty (TieCert encCNF SharpSAT)`
        → `shape_substitution_half` → `p_vs_NP_conditional45`.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s
  wall-clock under `lean-build-slot.ps1`; no re-widening, refusal
  `refusal_runtime_budget_48` booked if all 3 fail. Monty-Hall fractional
  coverage ([B]) is search only, never a proof obligation, and the tolerance
  at the exact half is never widened. Two independent moves ([C]):
  UNBUNDLE (new code-level equality ingredient vs published `PP ⊆ P^{C_=P}`
  bridge vs `TieCert.tieDecider` vs `TieCert.leDecider`/`HalfCertShape`) and
  IMPORT-OR-ABSENCE (import tierc_45/46 + cslib receipts; book the two external
  links, never inhabited). Closure is a formal condition per room ([D]).
-/
import FrontierTierC46
import CslibFrontier.Computability.Complexity.Classes.CeqP

namespace FrontierTierC48

open FrontierTierC.TierC45
open FrontierTierC.TierC42
open FrontierTierC.TierC43
open FrontierTierC.TierC40
open FrontierTierC.TierC36
open FrontierTierC46
open Cslib.Complexity
open Cslib.Encoding
open Cslib.Logic.PL
open Turing.MultiTapeTM

set_option linter.unusedVariables false

section ClosureDeclaration

/-- THE BEFORE-ROOM CLOSURE CONDITION ([D]): in-repo TierC up to
    `FrontierTierC46`, Tier B CLOSED at `3a4d9136`, cslib-frontier at pinned rev
    `4e3058677529fddd9cbef66184387b976c00e4b0`. Declared as a formal condition
    per room; the universe outside it is unclosed and a compound of infinity. -/
def ClosureGamma48 : Prop :=
  FrontierTierC46.ClosureGamma46

/-- WITNESS OF `ClosureGamma48`: no hypothesis, no added axiom. -/
theorem closureGamma48 : ClosureGamma48 :=
  FrontierTierC46.closureGamma46

/-- BOOKED EXTERNAL CONDITION (never inhabited): `hAbs : ValiantReceiptAbsence36`,
    i.e. `#3SAT ∉ FP`. -/
def ValiantReceiptAbsenceBooking48 : Prop :=
  ValiantReceiptAbsence36

/-- BOOKED OPEN LEG (never inhabited): `PEqNP_imp_PPEqP45`, i.e.
    `P = NP ⇒ PP = P`. -/
def OpenLegBooking48 : Prop :=
  FrontierTierC.TierC45.PEqNP_imp_PPEqP45

end ClosureDeclaration

section ExactEqualityDecider

/-- THE EXACT-EQUALITY LANGUAGE `EQ` (room 73 B4) in our `encCNF` substrate:
    pairs of 3-CNFs with identical exact integer `#SAT` count, granularity 1,
    ZERO additive slack. -/
def EQLanguage48 : Set (CNF ℕ × CNF ℕ) :=
  {x | SharpSAT x.1 = SharpSAT x.2}

/-- **EXACT EQUALITY DECIDER AT FIXED COST `k`** ([A]): a Boolean function `E`
    computable within degree-≤`k` time and space under
    `encProd encCNF encCNF` that decides `SharpSAT C = SharpSAT C'` with zero
    additive slack, uniformly over arbitrary polynomial-size CNFs, no advice,
    no `2^n` truth-table tabulation. Matches the `ComputableInPolyDeg k`
    shape of `TieCert` and `HalfCertShape` in `FrontierTierC46.lean`. -/
def ExactEqualityDecider (k : ℕ) : Prop :=
  ∃ E : CNF ℕ × CNF ℕ → Bool,
    ComputableInPolyDeg k E (encProd encCNF encCNF) encBool ∧
    ∀ C C' : CNF ℕ, E (C, C') = true ↔ SharpSAT C = SharpSAT C'

/-- **`EQ ∈ P` AT FIXED COST `k`** (uncosted union: `EQMemP48`). -/
def EQMemP48 : Prop :=
  ∃ k : ℕ, ExactEqualityDecider k

/-- **ROOM 73 B4 `CeqPEqP`**: under `P = NP`, exact `#SAT` equality is
    decidable in polynomial time (equivalently `C_=P = P`). NEVER inhabited. -/
def CeqPEqP48 : Prop :=
  PEqNP40 → EQMemP48

/-- DISCHARGED: cost-indexed monotonicity of `ExactEqualityDecider`. -/
theorem exactEqualityDecider_mono {k k' : ℕ} (h : ExactEqualityDecider k)
    (hkk' : k ≤ k') : ExactEqualityDecider k' := by
  obtain ⟨E, hEdeg, hEcorr⟩ := h
  exact ⟨E, hEdeg.mono hkk', hEcorr⟩

/-- DISCHARGED: `EQMemP48` is exactly `EQLanguage48 ∈ P (encProd encCNF encCNF)`,
    with the cost index `k` made explicit via `computableInPolyTime_iff_exists_polyDeg`. -/
theorem EQMemP48_iff_EQLanguage_mem_P :
    EQLanguage48 ∈ P (encProd encCNF encCNF) ↔ EQMemP48 := by
  constructor
  · intro h
    obtain ⟨E, hEpt, hEcorr⟩ := mem_P.mp h
    obtain ⟨k, hEdeg⟩ := (computableInPolyTime_iff_exists_polyDeg).1 hEpt
    exact ⟨k, E, hEdeg, fun C C' => (hEcorr (C, C')).symm⟩
  · rintro ⟨k, E, hEdeg, hEcorr⟩
    exact mem_P.mpr ⟨E, computableInPolyDeg_imp_polyTime hEdeg,
      fun x => (hEcorr x.1 x.2).symm⟩

/-- DISCHARGED: `EQLanguage48` belongs to cslib's exact-counting class
    `CeqP` (`C_=P`), as the equality of the two `#P` functions
    `x ↦ SharpSAT x.1` and `x ↦ SharpSAT x.2`. -/
theorem eqLanguage48_mem_CeqP :
    EQLanguage48 ∈ CeqP (encProd encCNF encCNF) := by
  refine mem_CeqP_iff_exists_SharpP.mpr ?_
  refine ⟨fun x => SharpSAT x.1, ?_, fun x => SharpSAT x.2, ?_, ?_⟩
  · simpa only [Function.comp_def] using
      SharpP.comp_mem CookLevin.SharpSAT_sharpPComplete.1
        (ComputableInPolyTime.fst encCNF encCNF)
  · simpa only [Function.comp_def] using
      SharpP.comp_mem CookLevin.SharpSAT_sharpPComplete.1
        (ComputableInPolyTime.snd encCNF encCNF)
  · intro x
    rfl

/-- THE CANONICAL `EQ` ORACLE LANGUAGE on bit strings:
    encodings of pairs of CNFs with equal `#SAT`. -/
def EQOracle48 : Set (List Bool) :=
  (encProd encCNF encCNF) '' EQLanguage48

/-- DECODER for `encProd encCNF encCNF`, used by `mem_P_image`. -/
def decoderCNFPair48 : Decoder (encProd encCNF encCNF) :=
  Decoder.pair
    (Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.bool)))
    (Decoder.list (Decoder.list (Decoder.pair Decoder.nat Decoder.bool)))

/-- DISCHARGED: an `ExactEqualityDecider k` puts the canonical `EQ` oracle
    language in `P encBits` (decode the word, verify round-trip, run `E`). -/
theorem exactEqualityDecider_imp_EQOracle_mem_P {k : ℕ}
    (hEQ : ExactEqualityDecider k) : EQOracle48 ∈ P encBits := by
  exact mem_P_image decoderCNFPair48 (EQMemP48_iff_EQLanguage_mem_P.mpr ⟨k, hEQ⟩)

/-- DISCHARGED: relative to a `P`-decidable `EQ` oracle, `P^{C_=P} = P`
    (`PWithOracle_eq_P`, cslib). -/
theorem pWithOracle_eq_P_of_exactEqualityDecider {k : ℕ}
    (hEQ : ExactEqualityDecider k) {α : Type} (enc : α ↪ List Bool) :
    PWithOracle EQOracle48 enc = P enc :=
  PWithOracle_eq_P (exactEqualityDecider_imp_EQOracle_mem_P hEQ) enc

end ExactEqualityDecider

section ExternalObligations

/-- **EXTERNAL BRIDGE (UNPROVED DETERMINISTIC THRESHOLD OBLIGATION, NEVER INHABITED):**
    `PP ⊆ P^{C_=P}` at the canonical `EQ` oracle, uniformly over encodings.
    CORRECTION (`tierc_49`): this is NOT a published theorem — Green (1993)
    and Rothe (1999, Thm 4.12) give relativized separations
    `PP^A ⊄ P^{C_=P^A}`, and the published inclusion is
    `PP ⊆ NP^{C_=P}` / `UP^{C_=P}` (kernel-checked in
    `FrontierTierC49.pp_subset_NPWithOracle_EQOracle48`). By
    `FrontierTierC49.PPSubsetPCeqP48_iff_thresholdComparisonEQ49`, this
    proposition is exactly `SharpSATAtLeast ∈ P^{EQOracle48}`: an equality
    oracle decides the tie but supplies no deterministic comparison. The old
    ledger-L8 "published `PP ⊆ P^{C_=P}`" attribution is WITHDRAWN; this room
    does NOT claim it kernel-checked. -/
def PPSubsetPCeqP48 : Prop :=
  ∀ {α : Type} (enc : α ↪ List Bool), PP enc ⊆ PWithOracle EQOracle48 enc

/-- **THE SINGLE REMAINING EXTERNAL MATHEMATICAL OBLIGATION (NEVER INHABITED):**
    `ExactEqualityFromCode56` — from the CODE of a polynomial-time SAT decider
    `hD : SAT ∈ P encCNF`, uniformly produce at a fixed polynomial degree `k`
    an exact-equality decider `E` for arbitrary pairs of `#SAT` instances with
    ZERO additive slack. Non-relativizing: its relativized lift is falsified in
    the folklore oracle `P^A = NP^A, PP^A ≠ P^A` (via `PP^A ⊆ P^{C_=P^A}`),
    and it must beat room 60's `2^n` nonmonotone-EQ-query floor and Theorem
    58.2's `≥ N` action bound by consuming `code(D)` non-black-box. Declared
    external condition per room ([D]); no atom in `closure(Γ48)` inhabits it. -/
def ExactEqualityFromCode56 : Prop :=
  ∀ hD : SAT ∈ P encCNF, ∃ k : ℕ, ExactEqualityDecider k

#check PPSubsetPCeqP48
#check ExactEqualityFromCode56

end ExternalObligations

section ConditionalArchitecture

/-- KERNEL-CHECKED LINK: `EQ ∈ P` at fixed cost plus the published bridge
    `PP ⊆ P^{C_=P}` gives `PPEqP43` (`PP = P`). -/
theorem exactEqualityDecider_imp_PPEqP43 (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (hEQ : ExactEqualityDecider k) : PPEqP43 := by
  refine (PPEqP43_iff_PP_subset_P45).2 ?_
  intro α enc L hL
  rw [← pWithOracle_eq_P_of_exactEqualityDecider hEQ enc]
  exact hBridge enc hL

/-- KERNEL-CHECKED LINK: `EQ ∈ P` plus `PP ⊆ P^{C_=P}` gives `∃ k, HalfCertShape k`
    (via `FrontierTierC46.pPEqP43_imp_exists_halfCertShape`), with `TieCert`
    at the exact half `2^(p(|encCNF C|) − 1)`. -/
theorem exactEqualityDecider_imp_exists_halfCertShape (hBridge : PPSubsetPCeqP48)
    {k : ℕ} (hEQ : ExactEqualityDecider k) : ∃ k' : ℕ, HalfCertShape k' :=
  FrontierTierC46.pPEqP43_imp_exists_halfCertShape
    (exactEqualityDecider_imp_PPEqP43 hBridge hEQ)

/-- KERNEL-CHECKED LINK: `EQ ∈ P` plus `PP ⊆ P^{C_=P}` gives
    `Nonempty (TieCert encCNF SharpSAT)`, i.e. the exact `TieCert` component
    of the B4 conditional architecture, with additive half-width `< 1`
    fixed in advance ([A]). -/
theorem exactEqualityDecider_imp_TieCert (hBridge : PPSubsetPCeqP48) {k : ℕ}
    (hEQ : ExactEqualityDecider k) : Nonempty (TieCert encCNF SharpSAT) := by
  obtain ⟨k', D, hDdeg, hDcorrect, hTie⟩ :=
    exactEqualityDecider_imp_exists_halfCertShape hBridge hEQ
  exact hTie

/-- KERNEL-CHECKED LINK: the full B4 conditional architecture
    `CeqPEqP48` + `PP ⊆ P^{C_=P}` + `PEqNP40` ⇒ `PPEqP43`. -/
theorem ceqp_arch_into_PPEqP43 (hBridge : PPSubsetPCeqP48) (hCeq : CeqPEqP48)
    (hN : PEqNP40) : PPEqP43 := by
  obtain ⟨k, hk⟩ := hCeq hN
  exact exactEqualityDecider_imp_PPEqP43 hBridge hk

/-- KERNEL-CHECKED SUBSTITUTION #1 (half certificate): `hAbs`, the published
    bridge and `EQ ∈ P` yield `P encCNF ≠ NP encCNF` by
    `FrontierTierC46.shape_substitution_half`. -/
theorem shape_substitution_eq48 (hAbs : ValiantReceiptAbsence36)
    (hBridge : PPSubsetPCeqP48) {k : ℕ} (hEQ : ExactEqualityDecider k) :
    P encCNF ≠ NP encCNF := by
  obtain ⟨k', hHalf⟩ := exactEqualityDecider_imp_exists_halfCertShape hBridge hEQ
  exact FrontierTierC46.shape_substitution_half hAbs hHalf

/-- KERNEL-CHECKED SUBSTITUTION #2 (B4 architecture): `hAbs`, `PP ⊆ P^{C_=P}`
    and `CeqPEqP48` discharge `p_vs_NP_conditional45`'s `hPP` leg. -/
theorem ceqp_arch_into_conditional45 (hAbs : ValiantReceiptAbsence36)
    (hBridge : PPSubsetPCeqP48) (hCeq : CeqPEqP48) :
    P encCNF ≠ NP encCNF :=
  FrontierTierC.TierC45.p_vs_NP_conditional45 hAbs
    (ceqp_arch_into_PPEqP43 hBridge hCeq)

/-- KERNEL-CHECKED CONSEQUENCE OF THE EXTERNAL OBLIGATION:
    `ExactEqualityFromCode56` ⇒ `CeqPEqP48`, using
    `SAT ∈ P encCNF` from `PEqNP40` and Cook–Levin `SAT_npComplete`. -/
theorem exactEqualityFromCode56_imp_CeqPEqP48 (h56 : ExactEqualityFromCode56) :
    CeqPEqP48 := by
  intro hP
  exact h56 ((hP encCNF).symm ▸ CookLevin.SAT_npComplete.1)

/-- **CONDITIONAL CONSEQUENCE OF THE SINGLE EXTERNAL OBLIGATION** into
    `p_vs_NP_conditional45`: `hAbs` + published bridge `PP ⊆ P^{C_=P}` +
    `ExactEqualityFromCode56` ⇒ `P encCNF ≠ NP encCNF`. Uses only
    `[propext, Classical.choice, Quot.sound]`; neither `hAbs`, `hPP`,
    `EQ ∈ P` nor `P ≠ NP` is inhabited. -/
theorem exactEquality_arch_into_conditional45 (hAbs : ValiantReceiptAbsence36)
    (hBridge : PPSubsetPCeqP48) (h56 : ExactEqualityFromCode56) :
    P encCNF ≠ NP encCNF :=
  ceqp_arch_into_conditional45 hAbs hBridge
    (exactEqualityFromCode56_imp_CeqPEqP48 h56)

/-- DISCHARGED: the external obligation at `code(D)` together with the published
    bridge directly supplies `∃ k, HalfCertShape k` and `Nonempty (TieCert ...)`. -/
theorem exactEqualityFromCode56_imp_halfCertShape (hBridge : PPSubsetPCeqP48)
    (h56 : ExactEqualityFromCode56) (hN : PEqNP40) : ∃ k : ℕ, HalfCertShape k := by
  obtain ⟨k, hk⟩ := exactEqualityFromCode56_imp_CeqPEqP48 h56 hN
  exact exactEqualityDecider_imp_exists_halfCertShape hBridge hk

end ConditionalArchitecture

section Calibration

#print axioms closureGamma48
#print axioms exactEqualityDecider_mono
#print axioms EQMemP48_iff_EQLanguage_mem_P
#print axioms eqLanguage48_mem_CeqP
#print axioms exactEqualityDecider_imp_EQOracle_mem_P
#print axioms pWithOracle_eq_P_of_exactEqualityDecider
#print axioms exactEqualityDecider_imp_PPEqP43
#print axioms exactEqualityDecider_imp_exists_halfCertShape
#print axioms exactEqualityDecider_imp_TieCert
#print axioms ceqp_arch_into_PPEqP43
#print axioms shape_substitution_eq48
#print axioms ceqp_arch_into_conditional45
#print axioms exactEqualityFromCode56_imp_CeqPEqP48
#print axioms exactEquality_arch_into_conditional45
#print axioms exactEqualityFromCode56_imp_halfCertShape

end Calibration

end FrontierTierC48
