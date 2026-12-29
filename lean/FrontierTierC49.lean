/-
  Tier C (TIER C49 — Lean kernel proof attempt for the published counting-class
  inclusion `PP ⊆ P^{C_=P}` corresponding to `FrontierTierC48.PPSubsetPCeqP48`,
  discharging one of the two external links of the certified B4 bridge).
  MODE: grounded. HEAD `45ffdd11`.

  BEFORE-ROOM CLOSURE DECLARATION ([D]): `closure(Γ49)` = in-repo TierC up to
  `FrontierTierC48` (EXIT=0, trio-only axioms, 0 `sorryAx`, pinned cslib rev
  `4e3058677529fddd9cbef66184387b976c00e4b0`). Declared in-file as
  `ClosureGamma49`, witnessed by `closureGamma49`; the universe outside it is
  unclosed and a compound of infinity. `FrontierTierC48.PPSubsetPCeqP48`,
  `ExactEqualityFromCode56`, `EQMemP48`, `CeqPEqP48`, `hAbs`, `hPP` and
  `P ≠ NP` are DECLARED EXTERNAL CONDITIONS PER ROOM, NEVER INHABITED.

  SINGLE QUESTION (unbundled): can we prove in Lean, from in-repo cslib
  definitions only (no `cslib-frontier-latest`, no new axioms), the published
  theorem `PP ⊆ P^{C_=P}` corresponding to `FrontierTierC48.PPSubsetPCeqP48`?

  VERDICT: PARTIAL BRIDGE KERNEL-CHECKED; DETERMINISTIC THRESHOLD STEP BOOKED AS
  `refusal_partial_bridge_49`. Two independent moves ([C]) split the compound
  residue into TWO NAMED ERRORS, never smuggled:
    (1) The in-repo `PP` convention is strict majority
        `2 ^ p.eval (enc a).length < 2 * acceptCount V a (p.eval ...)`
        (`Cslib.Complexity.DecidesByMajority`, `PP.lean`:63-71), and the
        `C_=P` oracle `EQOracle48` is EXACT EQUALITY of two `#P` counts
        (`SharpSAT φ = SharpSAT ψ`). The published inclusion with an equality
        oracle is `PP ⊆ NP^{C_=P}` / `PP ⊆ UP^{C_=P}` (cslib's
        `PP_subset_NPWithOracle_image_SharpSATExact`, Fenner–Fortnow–Kurtz /
        Jeřábek), NOT `PP ⊆ P^{C_=P}`. An equality oracle decides the TIE
        `SharpSAT φ = K` in one query (`sharpSATExact_mem_PWithOracle_EQOracle48`
        below), but it does NOT implement the binary-search comparison
        `K ≤ SharpSAT φ`: `P^{C_=P}` has relativized separations from `PP`
        (Green 1993; Rothe 1999, Theorem 4.12: some oracle `A` has `PP^A`
        containing a `P^{C_=P^A}`-immune set), so no relativizing
        equality-query binary search proves `PP ⊆ P^{C_=P}`.
    (2) Nondeterminism vs determinism: `pp_subset_NPWithOracle_EQOracle48`
        kernel-checks `PP ⊆ NP^{EQOracle48}` uniformly over encodings; the
        deterministic `PPSubsetPCeqP48` is exactly equivalent to the single
        unbundled threshold obligation
        `SharpSATAtLeast ∈ PWithOracle EQOracle48 encSharpSATTarget`
        (`PPSubsetPCeqP48_iff_thresholdComparisonEQ49`).

  KERNEL-CHECKED SUB-BRIDGE (no axiom, no `sorry`):
    * `exists_cnfOfCount49`: via `mem_SharpP_of_polyTime` and the parsimonious
      Cook–Levin theorem `CookLevin.SharpSAT_sharpPHard`, there is a
      polynomial-time `r : ℕ → CNF ℕ` with `SharpSAT (r K) = K`.
    * `eqLanguage48_mem_PWithOracle_EQOracle48`: the canonical `EQ` language
      `EQLanguage48` belongs to `PWithOracle EQOracle48 (encProd encCNF encCNF)`.
    * `sharpSATExact_mem_PWithOracle_EQOracle48` and
      `image_sharpSATExact_mem_PWithOracle_EQOracle48`: exact `#SAT` counting
      (the tie case) is decidable in deterministic polynomial time with
      `EQOracle48` access.
    * `pp_subset_NPWithOracle_EQOracle48`: `PP enc ⊆ NPWithOracle EQOracle48 enc`
      — the actual published `PP ⊆ NP^{C_=P}` inclusion at our `EQ` oracle,
      uniformly over encodings.
    * `PPSubsetPCeqP48_iff_thresholdComparisonEQ49`: exact equivalence of the
      room's target with the single threshold-comparison obligation; the
      missing step is `K ≤ SharpSAT φ` (equivalently `#accepts ≥ 2^(m−1)`),
      not tie equality.

  SLIDERULE / HOW TOLERANCE ([A]), FIXED IN ADVANCE: 3 compile attempts x 180 s
  wall-clock under `lean-build-slot.ps1`; no re-widening, refusal
  `refusal_runtime_budget_49` booked if all 3 fail. Monty-Hall fractional
  coverage ([B]) is search only, never a proof obligation, and the tolerance
  at the exact half is never widened. Closure is a formal condition per room
  ([D]). No `hAbs`, `hPP`, `EQ ∈ P`, `P = NP`, or `P ≠ NP` is proved/refuted.
-/
import FrontierTierC48
import CslibFrontier.Computability.Complexity.Classes.CeqP.QuantumCollapse

namespace FrontierTierC49

open FrontierTierC48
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
    `FrontierTierC48`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`.
    Declared as a formal condition per room; the universe outside it is
    unclosed and a compound of infinity. -/
def ClosureGamma49 : Prop :=
  FrontierTierC48.ClosureGamma48

/-- WITNESS OF `ClosureGamma49`: no hypothesis, no added axiom. -/
theorem closureGamma49 : ClosureGamma49 :=
  FrontierTierC48.closureGamma48

/-- BOOKED UNBUNDLED EXTERNAL CONDITION ([C], NEVER INHABITED): the
    deterministic threshold-comparison step
    `SharpSATAtLeast ∈ PWithOracle EQOracle48 encSharpSATTarget`, equivalently
    `FrontierTierC48.PPSubsetPCeqP48` by
    `PPSubsetPCeqP48_iff_thresholdComparisonEQ49`. Refusal tag
    `refusal_partial_bridge_49`. -/
def refusal_partial_bridge_49 : Prop :=
  SharpSATAtLeast ∈ PWithOracle EQOracle48 encSharpSATTarget

end ClosureDeclaration

section ParsimoniousConstantCNF

/-- A polynomial-time parsimonious CNF producer for arbitrary binary-encoded
    targets: `SharpSAT (r K) = K`. The identity `K ↦ K` is in `#P` by
    `mem_SharpP_of_polyTime`, and `#SAT` is `#P`-hard under parsimonious
    polynomial-time reductions by `CookLevin.SharpSAT_sharpPHard`. -/
theorem exists_cnfOfCount49 :
    ∃ r : ℕ → CNF ℕ, ComputableInPolyTime r encNat encCNF ∧
      ∀ K : ℕ, SharpSAT (r K) = K := by
  have hid : (fun K : ℕ => K) ∈ SharpP encNat :=
    mem_SharpP_of_polyTime (by fun_prop : ComputableInPolyTime (fun K : ℕ => K) encNat encNat)
  obtain ⟨r, hr, hfr⟩ := CookLevin.SharpSAT_sharpPHard encNat (fun K : ℕ => K) hid
  exact ⟨r, hr, fun K => (hfr K).symm⟩

end ParsimoniousConstantCNF

section ExactEqualitySubBridge

/-- KERNEL-CHECKED: the canonical exact-equality language `EQLanguage48`
    is decidable in deterministic polynomial time with `EQOracle48` access. -/
theorem eqLanguage48_mem_PWithOracle_EQOracle48 :
    EQLanguage48 ∈ PWithOracle EQOracle48 (encProd encCNF encCNF) := by
  classical
  refine mem_PWithOracle.mpr
    ⟨fun p => decide (encProd encCNF encCNF p ∈ EQOracle48), ?_, fun p => ?_⟩
  · exact (computableInPolyTimeWithOracle_mem EQOracle48).preprocess
      (ComputableInPolyTime.of_eq fun _ => rfl)
  · rw [decide_eq_true_eq, EQOracle48]
    constructor
    · intro h
      exact ⟨p, h, rfl⟩
    · rintro ⟨q, hq, heq⟩
      exact (encProd encCNF encCNF).injective heq ▸ hq

/-- KERNEL-CHECKED (`mem_PWithOracle_image`): the encodings of a problem in
    `PWithOracle A encB` form a problem in `PWithOracle A encBits` when `encB`
    has a decoder. -/
theorem mem_PWithOracle_image {A : Set (List Bool)} {β : Type} {encB : β ↪ List Bool}
    (D : Decoder encB) {B : Set β} (hB : B ∈ PWithOracle A encB) :
    encB '' B ∈ PWithOracle A encBits := by
  classical
  obtain ⟨f, hf, hBf⟩ := mem_PWithOracle.mp hB
  have henc : ComputableInPolyTime (fun b => encB b) encB encBits := .of_eq fun _ => rfl
  have hdec := D.computableInPolyTime
  have hchk : ComputableInPolyTime
      (fun w : List Bool => decide (encB (D.decode w) = w)) encBits encBool := by
    fun_prop
  refine mem_PWithOracle.mpr
    ⟨fun w => decide (encB (D.decode w) = w) && f (D.decode w),
      ((hchk.computableInPolyTimeWithOracle A).prod (hf.preprocess hdec)).map
        ComputableInPolyTime.bool_and, fun w => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨by rw [D.decode_enc], by rw [D.decode_enc]; exact (hBf b).1 hb⟩
  · rintro ⟨hw, hfw⟩
    exact ⟨D.decode w, (hBf _).2 hfw, hw⟩

/-- DECODER for `encSharpSATTarget`, mirroring `SharpSATExact_mem_PPolyOn_iff_PP_subset_PPolyOn`
    in cslib's `CeqP.QuantumCollapse`. -/
def decoderSharpSATTarget49 : Decoder encSharpSATTarget :=
  Decoder.map (cnfDecoder.pair Decoder.nat)
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.formula, x.target))
    (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)

/-- **EXACT TIE DETECTION (kernel-checked sub-bridge)**: `SharpSAT φ = K`, the
    `C_=P`-complete exact-counting language, is decidable in deterministic
    polynomial time with our exact-equality `EQOracle48` oracle, by the single
    query `(φ, r K)` where `SharpSAT (r K) = K`. -/
theorem sharpSATExact_mem_PWithOracle_EQOracle48 :
    SharpSATExact ∈ PWithOracle EQOracle48 encSharpSATTarget := by
  obtain ⟨r, hrpt, hrcnt⟩ := exists_cnfOfCount49
  let g : SharpSATTarget → CNF ℕ × CNF ℕ := fun x => (x.formula, r x.target)
  have hg_formula : ComputableInPolyTime (fun x : SharpSATTarget => x.formula)
      encSharpSATTarget encCNF := by fun_prop
  have hg_target : ComputableInPolyTime (fun x : SharpSATTarget => x.target)
      encSharpSATTarget encNat := by fun_prop
  have hg : ComputableInPolyTime g encSharpSATTarget (encProd encCNF encCNF) :=
    hg_formula.prod (hrpt.comp hg_target)
  have hred : PolyTimeReducible encSharpSATTarget (encProd encCNF encCNF)
      SharpSATExact EQLanguage48 :=
    ⟨g, hg, fun x => by
      change SharpSAT x.formula = x.target ↔ SharpSAT (g x).1 = SharpSAT (g x).2
      simp only [g, hrcnt x.target]⟩
  exact hred.mem_PWithOracle eqLanguage48_mem_PWithOracle_EQOracle48

/-- KERNEL-CHECKED: the word-encoded `C_=P`-complete exact-counting language
    `encSharpSATTarget '' SharpSATExact` lies in `PWithOracle EQOracle48 encBits`. -/
theorem image_sharpSATExact_mem_PWithOracle_EQOracle48 :
    encSharpSATTarget '' SharpSATExact ∈ PWithOracle EQOracle48 encBits :=
  mem_PWithOracle_image decoderSharpSATTarget49 sharpSATExact_mem_PWithOracle_EQOracle48

/-- **PUBLISHED BRIDGE AT THE NONDETERMINISTIC LEVEL (kernel-checked)**:
    `PP ⊆ NP^{C_=P}` at the canonical `EQOracle48`, uniformly over encodings.
    This is cslib's `PP_subset_NPWithOracle_image_SharpSATExact` transported
    along `image_sharpSATExact_mem_PWithOracle_EQOracle48` by oracle
    substitution `NPWithOracle_subset_of_mem_PWithOracle`. -/
theorem pp_subset_NPWithOracle_EQOracle48 {α : Type} (enc : α ↪ List Bool) :
    PP enc ⊆ NPWithOracle EQOracle48 enc :=
  (PP_subset_NPWithOracle_image_SharpSATExact enc).trans
    (NPWithOracle_subset_of_mem_PWithOracle image_sharpSATExact_mem_PWithOracle_EQOracle48 enc)

end ExactEqualitySubBridge

section ThresholdObligation

/-- THE EXACT UNBUNDLED THRESHOLD OBLIGATION (NEVER INHABITED): decide
    `SharpSATAtLeast = {(φ, K) | K ≤ SharpSAT φ}` in deterministic polynomial
    time with `EQOracle48` access. On a `PP` verifier with `m = p(|x|)` random
    bits, this is precisely the missing comparison
    `#accepts ≥ 2^(m−1)` (`2 ^ p < 2 * acceptCount`). An equality oracle gives
    the tie case `SharpSAT φ = K` (`sharpSATExact_mem_PWithOracle_EQOracle48`)
    but no binary-search comparison; the deterministic inclusion is not a
    published theorem and does not relativize (Green 1993; Rothe 1999). -/
def thresholdComparisonEQ49 : Prop :=
  SharpSATAtLeast ∈ PWithOracle EQOracle48 encSharpSATTarget

/-- **EXACT CHARACTERIZATION OF THE REMAINING GAP (kernel-checked)**:
    `FrontierTierC48.PPSubsetPCeqP48` holds iff the single threshold-comparison
    obligation `thresholdComparisonEQ49` holds, via cslib's
    `SharpSATAtLeast_ppComplete` (`PP`-completeness of `#SAT ≥ K`). -/
theorem PPSubsetPCeqP48_iff_thresholdComparisonEQ49 :
    FrontierTierC48.PPSubsetPCeqP48 ↔ thresholdComparisonEQ49 := by
  constructor
  · intro h
    exact h encSharpSATTarget SharpSATAtLeast_ppComplete.1
  · intro h
    change ∀ {α : Type} (enc : α ↪ List Bool), PP enc ⊆ PWithOracle EQOracle48 enc
    intro α enc L hL
    exact (SharpSATAtLeast_ppComplete.2 enc L hL).mem_PWithOracle h

/-- KERNEL-CHECKED: `refusal_partial_bridge_49` is definitionally the same
    unbundled obligation as `thresholdComparisonEQ49`. -/
theorem refusal_partial_bridge_49_iff_thresholdComparisonEQ49 :
    refusal_partial_bridge_49 ↔ thresholdComparisonEQ49 := Iff.rfl

/-- BOOKED EXTERNAL CONDITION (never inhabited): `ExactEqualityFromCode56`
    from `FrontierTierC48` — the OTHER external link of the B4 bridge,
    strictly independent of `PPSubsetPCeqP48`. -/
def ExactEqualityFromCode56Booking49 : Prop :=
  FrontierTierC48.ExactEqualityFromCode56

#check FrontierTierC48.PPSubsetPCeqP48
#check ExactEqualityFromCode56Booking49

end ThresholdObligation

section Calibration

#print axioms closureGamma49
#print axioms exists_cnfOfCount49
#print axioms eqLanguage48_mem_PWithOracle_EQOracle48
#print axioms mem_PWithOracle_image
#print axioms sharpSATExact_mem_PWithOracle_EQOracle48
#print axioms image_sharpSATExact_mem_PWithOracle_EQOracle48
#print axioms pp_subset_NPWithOracle_EQOracle48
#print axioms PPSubsetPCeqP48_iff_thresholdComparisonEQ49
#print axioms refusal_partial_bridge_49_iff_thresholdComparisonEQ49

end Calibration

end FrontierTierC49
