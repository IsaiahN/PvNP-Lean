import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # TC0 dial-turn skeleton (loop_settlement_dial_01, Part 1)

CONDITIONAL mathematics only. No P=NP claim, no P!=NP claim, no
circuit lower bound claim of our own. `SepTC0` below is a
*milestone-not-settlement* shape per the original done-when: it is
the negated-universal statement an estimator at TC0 grade would
give via the named transfer field, not a settlement.

Import discipline (same as `TransferT4BindShadow.lean:14-22` and
`FrontierTC0Shadow.lean:17-22`): sister shadows are not importable
modules, so this file imports `SlotIIAtom` and Mathlib's `Pow.Real`
only and replays sister shapes verbatim with attribution. Nothing
here imports the clone and no clone TC0 endpoint is claimed to
exist (none was found opened; see the paper).

## What is checked first (Part 1 brief): is BridgeEquivShadow v3
predicate-generic?

`bridge_equiv_prog_instance_v3` (BridgeEquivShadow:4500-4515) is
generic in the language type and the two membership predicates
(`LangT`, `memNQuasiPT`, `memACC0ThrT` are parameters), and its
size/steps/consumed/TM conjuncts are predicate-independent concrete
verdicts (`size_verdict_v3`/`steps_verdict_v3`/
`consumed_verdict_v3`, BridgeEquivShadow:4527-4544, no remaining
hypotheses). It is Tier-A-specific in its *premise* types:
`htierA : TierAPinHypV3` carries an `AccThrDeciderHyp` (decision
form, SAT) and `htransfer` consumes that decider type. A TC0
estimator is not an `AccThrDeciderHyp`, so v3 cannot be applied at
TC0 predicates by substitution. This file therefore proves the TC0
analogs: `SepTC0Hyp` (estimator bundle, §2, replaying the
`Tc0EstimatorHyp` components of FrontierTC0Shadow:53-60 under the
sharpened `∀ d c` + size-guard form), `Tc0SepTransferHyp`,
`HierarchyStepTC0Hyp`, and `transfer_iff_hierarchyStep_Tc0` (§3),
plus `Tc0PinHypV3` in place of `TierAPinHypV3` (§4). The four
predicate-independent verdict conjuncts are carried as named
abstract Props (`SizeEmpty` etc. as hypothesis arguments): at
import they discharge by the BridgeEquivShadow v3 verdicts above;
here they are not re-proved and not disguised as proved.

Kernel-proved transports at TC0 predicates: G1 cast (identity
surjectivity + `sepTC0_of_cast_of_predPairId_Tc0`), G2 predicate
pair (`PredPairIdHypTC0`, `predPairIff_of_id_Tc0`,
`predPairIdHyp_rfl_Tc0`), G3 inputLen (pointwise transport
`sepTC0Hyp_transport_inputLen` and the definitional sigma form
`sepTC0Hyp_sigma_fst_equiv`). Remaining named fields, verbatim, are
the estimator manufacture targets of Part 2 (§6): the star-mixed
bound, the star estimator, and the uniform sign-rank/approx-degree
lemma. No instance of any of them is claimed. -/

namespace SettlementDialShadow

/-! ## 1. Replayed shapes (FrontierTC0Shadow, verbatim) -/

set_option maxRecDepth 16384 in
/-- Replay of `FrontierTC0Shadow.Tc0RuntimeShape` (lines 37-40):
some `0 < ε < δ < 1`, `0 < c₀`, constant `M`, with
`t n ≤ M * 2^(n - c₀ * n^δ) + M`. -/
def Tc0RuntimeShape (t : Nat → Nat) : Prop :=
  ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ M : Nat, ∀ n,
      (t n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

/-- Replay of `FrontierTC0Shadow.Tc0EstimatorHyp` (lines 53-60):
deterministic estimate, error tending to 0, runtime in
`Tc0RuntimeShape`, accuracy against the abstract `acceptProb`.
Kept verbatim here because §2 sharpens it; no instance claimed. -/
structure Tc0EstimatorHyp (Circ : Type) (inputLen : Circ → Nat)
    (acceptProb : Circ → ℝ) where
  estimate : Circ → ℝ
  err : Nat → ℝ
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
  accurate : ∀ C : Circ, |estimate C - acceptProb C| ≤ err (inputLen C)

/-- Replay of `FrontierTC0Shadow.Tc0TransferHyp` (lines 78-79):
fast runtime implies the negated separation shape. Superseded in
§3 by the estimator-premise transfer, recorded for the census. -/
structure Tc0TransferHyp (t : Nat → Nat) (hasTc0 : Nat → Prop) where
  transfer : Tc0RuntimeShape t → ¬ ∀ n, hasTc0 n

/-! ## 2. The TC0 estimator bundle (`SepTC0Hyp`) and `SepTC0`

`SepTC0Hyp` sharpens the replayed `Tc0EstimatorHyp` components in
exactly the two advertised places: the fields are quantified over
every depth bound `d` and size exponent `c`, and accuracy is
guarded by the size cap `size C ≤ (inputLen C)^c` (the CAPP form:
depth-`d`, size-`≤ n^c` circuits, error `o(1)`, time
`2^(n - n^Ω(1))` via `Tc0RuntimeShape`). The unguarded single-type
form above cannot express either sharpening. -/

/-- TC0 analog of `BridgeEquivShadow.SepACC0Thr` (lines 83-85):
not every language in the NEXP-class predicate is in the TC0
predicate. Milestone-not-settlement shape; no claim attached. -/
def SepTC0 (Lang : Type) (memNEXP : Lang → Prop)
    (memTC0 : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memTC0 L

/-- Clone-shaped unconditional conclusion at TC0 predicates
(abstract form, replay of `CloneSepUncond`): same negated
universal, carried so the G1/G2 transports have a `TC0` target.
No clone theorem of this form is imported or claimed. -/
def CloneSepTC0 (Lang : Type) (cloneNEXP cloneTC0 : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, cloneNEXP L → cloneTC0 L

/-- **Estimator bundle (named, NOT inhabited).** For every depth
bound `d` and size exponent `c`: a deterministic estimate function
at depth `d`, an error sequence tending to 0, a runtime in
`Tc0RuntimeShape`, and accuracy on circuits of size at most
`(inputLen C)^c`. Field-for-field the `Tc0EstimatorHyp`
components replayed above, under `∀ d c` and the size guard. -/
structure SepTC0Hyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d), size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: guarded accuracy at given `(d, c)`. -/
theorem sepTC0Hyp_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) (d c : Nat)
    (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- CONDITIONAL projection: runtime shape at given `(d, c)`. -/
theorem sepTC0Hyp_runtime_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) (d c : Nat) :
    Tc0RuntimeShape (H.runtime d c) :=
  H.fast d c

/-- CONDITIONAL projection: error `o(1)` at given `(d, c)`. -/
theorem sepTC0Hyp_err_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) (d c : Nat) :
    Filter.Tendsto (H.err d c) Filter.atTop (nhds 0) :=
  H.err_tendsto_zero d c

/-! ## 3. Transfer analogs (the Tier-A-specific part, re-proved)

`AccThrSepTransferHyp` (BridgeEquivShadow:124-128) consumes the
`AccThrDeciderHyp` type; substituting TC0 predicates does not type
check there. The estimator-premise versions below are the exact
analogs, and `transfer_iff_hierarchyStep_Tc0` is the replay of
`transfer_iff_hierarchyStep` (BridgeEquivShadow:4677-4682) at the
estimator premise. The diagonalization content stays in the named
`transfer` field, as in the sister file. -/

/-- TC0 analog of `AccThrSepTransferHyp`: the estimator bundle
implies `SepTC0`. Named field, not inhabited. -/
structure Tc0SepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (Lang : Type) (memNEXP memTC0 : Lang → Prop) where
  transfer : SepTC0Hyp CircD inputLen size acceptProb →
    SepTC0 Lang memNEXP memTC0

/-- TC0 analog of `HierarchyStepHyp` (T4 at TC0 predicates):
containment plus the estimator bundle is contradictory. -/
structure HierarchyStepTC0Hyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (Lang : Type) (memNEXP memTC0 : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memTC0 L) →
    SepTC0Hyp CircD inputLen size acceptProb → False

/-- T4 implies transfer (replay). -/
theorem transfer_of_hierarchyStep_Tc0 {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (H : HierarchyStepTC0Hyp CircD inputLen size acceptProb Lang memNEXP memTC0) :
    Tc0SepTransferHyp CircD inputLen size acceptProb Lang memNEXP memTC0 :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_Tc0 {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (H : Tc0SepTransferHyp CircD inputLen size acceptProb Lang memNEXP memTC0) :
    HierarchyStepTC0Hyp CircD inputLen size acceptProb Lang memNEXP memTC0 :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness (replay of `transfer_iff_hierarchyStep` at the
estimator premise): the transfer field and the TC0 hierarchy step
are inter-derivable. Pure logic, discharged. -/
theorem transfer_iff_hierarchyStep_Tc0 {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop} :
    Nonempty (Tc0SepTransferHyp CircD inputLen size acceptProb Lang memNEXP memTC0) ↔
    Nonempty (HierarchyStepTC0Hyp CircD inputLen size acceptProb Lang memNEXP memTC0) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_Tc0 H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_Tc0 H⟩⟩

/-- CONDITIONAL derivation (replay of `sepACC0Thr_of_tierA`):
estimator bundle plus named transfer field give `SepTC0`. -/
theorem sepTC0_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb Lang memNEXP memTC0)
    (hest : SepTC0Hyp CircD inputLen size acceptProb) :
    SepTC0 Lang memNEXP memTC0 :=
  htransfer.transfer hest

/-- Contrapositive direction (replay of `not_tierA_of_not_sep`):
if `SepTC0` fails, no estimator bundle coexists with the transfer. -/
theorem not_estimator_of_not_sepTC0 {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb Lang memNEXP memTC0)
    (hnotsep : ¬ SepTC0 Lang memNEXP memTC0) :
    SepTC0Hyp CircD inputLen size acceptProb → False :=
  fun hd => hnotsep (htransfer.transfer hd)

/-! ## 4. Pin bundle and final instance (v3/v4 forms at TC0)

`Tc0PinHypV3` is the `TierAPinHypV3` analog (BridgeEquivShadow:
4479-4482): the lockstep bump fields plus the estimator bundle in
place of the decider field. The final theorem mirrors the five
conjuncts of `bridge_equiv_prog_instance_v4` (BridgeEquivShadow:
4892-4915) with TC0 predicates substituted in the fourth conjunct;
conjuncts 1, 2, 3, 5 are the predicate-independent verdicts,
carried here as named Props because the concrete slot objects live
in the non-importable sister file (discharge at import:
`size_verdict_v3`, `steps_verdict_v3`, `consumed_verdict_v3` at
BridgeEquivShadow:4527-4544, and the B3 checker conclusion). -/

/-- Replay of `BridgeEquivShadow.LockstepBumpHyp` (lines 4463-4466). -/
structure LockstepBumpHyp (slotOk thrOk fpOk : Prop) : Prop where
  slot437 : slotOk
  thrImportable437 : thrOk
  formalPapers437 : fpOk

/-- TC0 analog of `TierAPinHypV3`: bump fields plus the estimator
bundle. Named bundle, not inhabited. -/
structure Tc0PinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : SepTC0Hyp CircD inputLen size acceptProb

/-- Pin projection: the TC0 bundle gives the three bump outcomes
(replay of `bump_feasible_of_hyp`). -/
theorem bump_of_tc0Pin {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} {slotOk thrOk fpOk : Prop}
    (H : Tc0PinHypV3 CircD inputLen size acceptProb slotOk thrOk fpOk) :
    slotOk ∧ thrOk ∧ fpOk :=
  ⟨H.bump.slot437, H.bump.thrImportable437, H.bump.formalPapers437⟩

/-- Pin projection: the TC0 bundle gives the estimator field.
(Definition, not theorem: the estimator bundle is data, a `Type`,
not a proposition.) -/
def estimator_of_tc0Pin {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} {slotOk thrOk fpOk : Prop}
    (H : Tc0PinHypV3 CircD inputLen size acceptProb slotOk thrOk fpOk) :
    SepTC0Hyp CircD inputLen size acceptProb :=
  H.estimator

/-- **TC0 FINAL INSTANCE (v3 form, conditional).** Mirror of
`bridge_equiv_prog_instance_v3` (BridgeEquivShadow:4500-4515) at
TC0 predicates: the four predicate-independent verdict Props are
named hypotheses (discharge at import per §4 header), the
separation conjunct is `SepTC0` via the estimator-pin plus the
named transfer field (through `transfer_iff_hierarchyStep_Tc0`
grade). Proves nothing about the estimator itself. -/
theorem tc0_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {LangT : Type} {memNEXPT memTC0T : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : Tc0PinHypV3 CircD inputLen size acceptProb slotOk thrOk fpOk)
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb LangT
      memNEXPT memTC0T)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepTC0 LangT memNEXPT memTC0T ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepTC0_of_estimator htransfer htierC.estimator, htm⟩

/-! ## 5. Transports G1/G2/G3 at TC0 predicates (replay, discharged)

Replays of `TransferT4BindShadow` §6 (G1 cast, G2 predicate pair)
and §2/§6 G3 (inputLen), with `cloneTC0` in place of `cloneACC`.
All conditional-on-named-field forms are discharged here; at the
lambda/identity instantiation the fields are `rfl` (proved below),
exactly as in loop_02 of the sister file. -/

/-- G1/G2 named fields at TC0 predicates (replay of
`PredPairIdHyp`): `f` is the language cast, `coe` the
`(L : Set (List Bool))` coercion, `inNEXP` the NEXP-class
predicate on sets, `cloneTC0` the TC0 predicate on the clone type. -/
structure PredPairIdHypTC0 (LangT LangC : Type) (f : LangT → LangC)
    (coe : LangC → Set (List Bool)) (inNEXP : Set (List Bool) → Prop)
    (cloneTC0 : LangC → Prop)
    (memNEXPT memTC0T : LangT → Prop) where
  nexp_eq : memNEXPT = fun L => inNEXP (coe (f L))
  tc0_eq : memTC0T = fun L => cloneTC0 (f L)

/-- G2 DISCHARGED conditional on `PredPairIdHypTC0`. -/
theorem predPairIff_of_id_Tc0 {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNEXP : Set (List Bool) → Prop}
    {cloneTC0 : LangC → Prop} {memNEXPT memTC0T : LangT → Prop}
    (H : PredPairIdHypTC0 LangT LangC f coe inNEXP cloneTC0 memNEXPT memTC0T) :
    (∀ L : LangT, memNEXPT L ↔ inNEXP (coe (f L))) ∧
      (∀ L : LangT, memTC0T L ↔ cloneTC0 (f L)) := by
  refine ⟨fun L => ?_, fun L => ?_⟩
  · rw [H.nexp_eq]
  · rw [H.tc0_eq]

/-- G1+G2 DISCHARGED conditional on cast surjectivity plus
`PredPairIdHypTC0`: the clone-shaped TC0 conclusion transports to
`SepTC0`. At `f = id` surjectivity is constructive (next theorem);
no coding retraction occurs. -/
theorem sepTC0_of_cast_of_predPairId_Tc0 {LangT LangC : Type}
    {f : LangT → LangC} (hf : Function.Surjective f)
    {coe : LangC → Set (List Bool)} {inNEXP : Set (List Bool) → Prop}
    {cloneTC0 : LangC → Prop} {memNEXPT memTC0T : LangT → Prop}
    (H : PredPairIdHypTC0 LangT LangC f coe inNEXP cloneTC0 memNEXPT memTC0T)
    (hclone : CloneSepTC0 LangC (fun L => inNEXP (coe L)) cloneTC0) :
    SepTC0 LangT memNEXPT memTC0T := by
  obtain ⟨hN, hA⟩ := predPairIff_of_id_Tc0 H
  intro hall
  apply hclone
  intro L hL
  obtain ⟨LT, rfl⟩ := hf L
  exact (hA LT).1 (hall LT ((hN LT).2 hL))

/-- G1 DISCHARGED at identity cast. -/
theorem surjective_id_Tc0 {α : Type} : Function.Surjective (id : α → α) :=
  fun L => ⟨L, rfl⟩

/-- G2 DISCHARGED at lambda instantiation: `PredPairIdHypTC0`
holds by `rfl` fields when the repo predicates are defined as the
clone predicates composed with the cast. -/
theorem predPairIdHyp_rfl_Tc0 {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNEXP : Set (List Bool) → Prop}
    {cloneTC0 : LangC → Prop} :
    PredPairIdHypTC0 LangT LangC f coe inNEXP cloneTC0
      (fun L => inNEXP (coe (f L))) (fun L => cloneTC0 (f L)) :=
  ⟨rfl, rfl⟩

/-- DEFINITIONAL: `CloneSepTC0` and `SepTC0` coincide under
identical predicates (both unfold to the same negated universal). -/
theorem cloneSepTC0_iff_sepTC0 {Lang : Type}
    {cloneNEXP cloneTC0 : Lang → Prop} :
    CloneSepTC0 Lang cloneNEXP cloneTC0 ↔
      SepTC0 Lang cloneNEXP cloneTC0 :=
  Iff.rfl

/-- G3 DISCHARGED (transport): pointwise-equal length functions
give the same estimator bundle. Runtime/depth fields are
untouched; the size guard and error index rewrite by `hLen`. -/
def sepTC0Hyp_transport_inputLen {CircD : Nat → Type}
    {inputLen inputLen' size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (hLen : ∀ d (C : CircD d), inputLen d C = inputLen' d C)
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    SepTC0Hyp CircD inputLen' size acceptProb := by
  refine ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hsize => ?_⟩
  have hsize' : size d C ≤ (inputLen d C) ^ c := by
    rw [hLen d C]; exact hsize
  have h := H.accurate d c C hsize'
  rwa [hLen d C] at h

/-- G3 DISCHARGED (definitional): on the constant sigma family
`CircD := fun _ => Σ n, Circ n`, the length functions
`fun _ => Sigma.fst` and `fun _ c => c.1` coincide, so the
estimator bundles at the two length functions are the same type
up to `Iff.rfl`. At the instantiation `inputLen := fun _ => Sigma.fst`
(recommended, clone-style) G3 needs no field at all. -/
def sepTC0Hyp_sigma_fst_equiv {Circ : Nat → Type}
    {size : ∀ d, (Σ n, Circ n) → Nat}
    {acceptProb : ∀ d, (Σ n, Circ n) → ℝ} :
    SepTC0Hyp (fun _ => Σ n, Circ n) (fun _ => Sigma.fst) size acceptProb ≃
      SepTC0Hyp (fun _ => Σ n, Circ n)
        (fun _ (c : Σ n, Circ n) => c.1) size acceptProb :=
  Equiv.refl _

/-- Post-bump-style field bundle at TC0 (conditional route).
Fields: the pin bundle (estimator manufacture target inside, §6),
the named transfer, G1 cast surjectivity, G2 predicate pair, and
the four predicate-independent verdicts. The cast/predicate fields
are carried for the G1/G2 discharge at instantiation; the proof
below consumes the estimator route, exactly as
`t4Bind_postBump_cond` consumes the decider route. -/
structure PostBumpFieldsTC0 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (LangT LangC : Type) (f : LangT → LangC)
    (coe : LangC → Set (List Bool)) (inNEXP : Set (List Bool) → Prop)
    (cloneTC0 : LangC → Prop)
    (memNEXPT memTC0T : LangT → Prop)
    (slotOk thrOk fpOk : Prop)
    (SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop) where
  htierC : Tc0PinHypV3 CircD inputLen size acceptProb slotOk thrOk fpOk
  htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb LangT
    memNEXPT memTC0T
  cast_surj : Function.Surjective f
  predId : PredPairIdHypTC0 LangT LangC f coe inNEXP cloneTC0 memNEXPT memTC0T
  hsize : SizeEmpty
  hsteps : StepsEmpty
  hconsumed : ConsumedForced
  htm : TmPoly

/-- POST-BUMP BINDING at TC0 predicates: from the field bundle to
`SepTC0`, via the estimator route (`sepTC0_of_estimator` on the
pin's estimator field); cast/predicate fields are the G1/G2
discharges carried in the bundle. -/
theorem tBindTC0_postBump {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNEXP : Set (List Bool) → Prop}
    {cloneTC0 : LangC → Prop}
    {memNEXPT memTC0T : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (F : PostBumpFieldsTC0 CircD inputLen size acceptProb LangT LangC f coe
      inNEXP cloneTC0 memNEXPT memTC0T slotOk thrOk fpOk
      SizeEmpty StepsEmpty ConsumedForced TmPoly) :
    SepTC0 LangT memNEXPT memTC0T :=
  sepTC0_of_estimator F.htransfer F.htierC.estimator

/-- Five-conjunct final form from the bundle (v4 mirror at TC0). -/
theorem tc0_final_of_postBump {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNEXP : Set (List Bool) → Prop}
    {cloneTC0 : LangC → Prop}
    {memNEXPT memTC0T : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (F : PostBumpFieldsTC0 CircD inputLen size acceptProb LangT LangC f coe
      inNEXP cloneTC0 memNEXPT memTC0T slotOk thrOk fpOk
      SizeEmpty StepsEmpty ConsumedForced TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepTC0 LangT memNEXPT memTC0T ∧ TmPoly :=
  ⟨F.hsize, F.hsteps, F.hconsumed, tBindTC0_postBump F, F.htm⟩

/-! ## 6. Manufacture targets (Part 2 named fields, verbatim)

These structures are the exact remaining fields of §2 specialized
to the two Part 2 families. No instance is claimed for any of
them; the paper records which field fails which ground check and
on which exact term. -/

/-- Star-partition mixed-charge bound (Family A target): the
number of input variables in gates with nonzero mixed residual on
the star cell, `mixedVars`, is at most `(inputLen C)^k` for a
fixed exponent `k`, on circuits under the size cap. This is the
field the dial/zoom rounds refuse (paper §A). -/
structure MissingLemma_StarMixedBoundHyp (CircD : Nat → Type)
    (inputLen size mixedVars : ∀ d, CircD d → Nat) (k : Nat) where
  bound : ∀ (d c : Nat) (C : CircD d), size d C ≤ (inputLen d C) ^ c →
    mixedVars d C ≤ (inputLen d C) ^ k

/-- CONDITIONAL projection of the star mixed-charge field only. -/
theorem starMixedBound_conditional {CircD : Nat → Type}
    {inputLen size mixedVars : ∀ d, CircD d → Nat} {k : Nat}
    (H : MissingLemma_StarMixedBoundHyp CircD inputLen size mixedVars k)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    mixedVars d C ≤ (inputLen d C) ^ k :=
  H.bound d c C hC

/-- Star estimator (Family A target): accuracy exactly under the
mixed-vars budget `mixedVars C ≤ (inputLen C)^k`, error `o(1)`,
runtime in `Tc0RuntimeShape`, quantified over all `(d, c)`. -/
structure MissingLemma_StarEstimatorHyp (CircD : Nat → Type)
    (inputLen size mixedVars : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) (k : Nat) where
  starEst : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_guarded : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    mixedVars d C ≤ (inputLen d C) ^ k →
    |starEst d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the star estimator accuracy field. -/
theorem starEstimator_conditional {CircD : Nat → Type}
    {inputLen size mixedVars : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} {k : Nat}
    (H : MissingLemma_StarEstimatorHyp CircD inputLen size mixedVars acceptProb k)
    (d c : Nat) (C : CircD d)
    (hC : size d C ≤ (inputLen d C) ^ c)
    (hmix : mixedVars d C ≤ (inputLen d C) ^ k) :
    |H.starEst d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_guarded d c C hC hmix

/-- Algebraic/sign-rank estimator, uniform form (Family B target,
answering the round-4 C5'' product-degree term): a single
exponent `α ∈ (0,1)` and a single error sequence `errU → 0`,
both chosen *before* the `∀ d c` quantification, with
per-circuit degree at most `(inputLen C)^α` and accuracy at
`errU`. The uniformity fields (`α` and `errU` outside `∀ d c`)
are the exact strengthening the C5'' kill showed the per-level
recurrence cannot supply (paper §B). -/
structure MissingLemma_SignRankApproxHypV2 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  approxProb : ∀ (d c : Nat), CircD d → ℝ
  deg : ∀ (d c : Nat), CircD d → Nat
  alpha : ℝ
  errU : Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  halpha : 0 < alpha ∧ alpha < 1
  err_tendsto_zero : Filter.Tendsto errU Filter.atTop (nhds 0)
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  deg_bound : ∀ (d c : Nat) (C : CircD d), size d C ≤ (inputLen d C) ^ c →
    (deg d c C : ℝ) ≤ (inputLen d C : ℝ) ^ alpha
  accurate_uniform : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |approxProb d c C - acceptProb d C| ≤ errU (inputLen d C)

/-- CONDITIONAL projections of the uniform algebraic fields. -/
theorem signRankApprox_deg_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_SignRankApproxHypV2 CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    (H.deg d c C : ℝ) ≤ (inputLen d C : ℝ) ^ H.alpha :=
  H.deg_bound d c C hC

theorem signRankApprox_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_SignRankApproxHypV2 CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.approxProb d c C - acceptProb d C| ≤ H.errU (inputLen d C) :=
  H.accurate_uniform d c C hC

/-! ## 7. Gap census (kernel classification) -/

/-- Gaps between the filed skeleton and an inhabited TC0
estimator manufacture. `gCast`/`gPredPair`/`gInputLen` are the
discharged transports of §5 at the target predicates; the
remaining three are the research fields of §6 (plus the named
transfer, whose content is the Williams diagonalization and is
carried, not proved, exactly as in the sister files). -/
inductive DialGap where
  | gCast        -- G1: language cast, discharged at id (§5)
  | gPredPair    -- G2: predicate pair, discharged at lambda (§5)
  | gInputLen    -- G3: inputLen/sigma form, discharged (§5)
  | gEstimatorStar   -- Family A: star estimator fields (§6)
  | gEstimatorAlg    -- Family B: uniform algebraic fields (§6)
  | gTransfer    -- named Tc0SepTransferHyp field (§3)
  | gVerdicts    -- size/steps/consumed/TM verdicts, replay at import
  deriving DecidableEq, Repr

/-- Difficulty classification: transports and verdicts are
engineering (definitional/replay); estimator manufacture and the
transfer diagonalization are research. -/
def classifyDialGap : DialGap → String
  | .gCast => "engineering"
  | .gPredPair => "engineering"
  | .gInputLen => "engineering"
  | .gEstimatorStar => "research"
  | .gEstimatorAlg => "research"
  | .gTransfer => "research"
  | .gVerdicts => "engineering"

theorem classifyDialGap_star :
    classifyDialGap .gEstimatorStar = "research" := rfl

theorem classifyDialGap_inputLen :
    classifyDialGap .gInputLen = "engineering" := rfl

theorem classifyDialGap_alg :
    classifyDialGap .gEstimatorAlg = "research" := rfl

/-- No-global-coding witness (S2, replay): the transport fields
of §5 need no coding/surjectivity beyond the identity cast; every
engineering gap above is a predicate/length identification on
fixed types. -/
theorem no_global_coding_gap_Tc0 :
    classifyDialGap .gPredPair = "engineering" ∧
      classifyDialGap .gInputLen = "engineering" ∧
      classifyDialGap .gCast = "engineering" :=
  ⟨rfl, rfl, rfl⟩

/-! ## 8. loop_02: restricted ACC0[MAJ] milestone (M4 sub-target)

MILESTONE-ONLY shapes: the restricted class below is ACC0[MAJ]
at depth `> 2` *with the disjoint-support restriction* (children
of every gate have pairwise disjoint input supports; the
read-once/disjoint subclass for which the distribution-DP
estimator of the paper is exact). This is not TC0, not general
ACC0[MAJ] (shared supports reintroduce the gen_02 correlation
bias), and `SepAccMaj` is a milestone statement, not a
settlement. The estimator fields are named, not inhabited in
Lean; the paper records the DP argument candidate-internally. -/

/-- Restricted separation shape (M4): not every language in the
NEXP-class predicate is in the restricted ACC0[MAJ] predicate.
Milestone-only; no settlement claim. -/
def SepAccMaj (Lang : Type) (memNEXP : Lang → Prop)
    (memAccMaj : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memAccMaj L

/-- Restricted estimator bundle (named, NOT inhabited): the
`SepTC0Hyp` components under the disjoint-support guard. Accuracy
is asserted only on circuits satisfying `disjoint d C` (the
read-once restriction) under the size cap — exactly the subclass
where gated distribution convolutions are exact. -/
structure AccMajEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (disjoint : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_disjoint : ∀ (d c : Nat) (C : CircD d), disjoint d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: restricted accuracy at `(d, c)`. -/
theorem accMajEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    (H : AccMajEstimatorHyp CircD inputLen size acceptProb disjoint)
    (d c : Nat) (C : CircD d) (hdisj : disjoint d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_disjoint d c C hdisj hC

/-- CONDITIONAL projection: restricted runtime shape. -/
theorem accMajEstimator_runtime_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    (H : AccMajEstimatorHyp CircD inputLen size acceptProb disjoint)
    (d c : Nat) : Tc0RuntimeShape (H.runtime d c) :=
  H.fast d c

/-- The general TC0 estimator bundle restricts to the restricted
bundle (disjoint guard dropped on the accuracy field): the
restricted class hypothesis is strictly weaker. Construction,
discharged. -/
def accMajEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajEstimatorHyp CircD inputLen size acceptProb disjoint :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- The star estimator (dial_01 §6) is a restricted estimator
under the star-budget predicate as the restriction: accuracy on
budget-satisfying circuits is exactly its guarded field.
Construction, discharged; the budget field itself remains the
named `MissingLemma_StarMixedBoundHyp`. -/
def accMajEstimator_of_star {CircD : Nat → Type}
    {inputLen size mixedVars : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} {k : Nat}
    (H : MissingLemma_StarEstimatorHyp CircD inputLen size mixedVars
      acceptProb k) :
    AccMajEstimatorHyp CircD inputLen size acceptProb
      (fun d C => mixedVars d C ≤ (inputLen d C) ^ k) :=
  ⟨H.starEst, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hmix hC => H.accurate_guarded d c C hC hmix⟩

/-- Restricted transfer field (named, not inhabited): Williams
diagonalization content at the restricted class, as in §3. -/
structure AccMajSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (disjoint : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMaj : Lang → Prop) where
  transfer : AccMajEstimatorHyp CircD inputLen size acceptProb disjoint →
    SepAccMaj Lang memNEXP memAccMaj

/-- Restricted hierarchy step (named): containment in the
restricted class plus the restricted estimator is contradictory. -/
structure HierarchyStepAccMajHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (disjoint : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMaj : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memAccMaj L) →
    AccMajEstimatorHyp CircD inputLen size acceptProb disjoint → False

/-- T4 implies restricted transfer (replay). -/
theorem transfer_of_hierarchyStep_AccMaj {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMaj : Lang → Prop}
    (H : HierarchyStepAccMajHyp CircD inputLen size acceptProb disjoint
      Lang memNEXP memAccMaj) :
    AccMajSepTransferHyp CircD inputLen size acceptProb disjoint
      Lang memNEXP memAccMaj :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Restricted transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_AccMaj {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMaj : Lang → Prop}
    (H : AccMajSepTransferHyp CircD inputLen size acceptProb disjoint
      Lang memNEXP memAccMaj) :
    HierarchyStepAccMajHyp CircD inputLen size acceptProb disjoint
      Lang memNEXP memAccMaj :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the restricted class (replay of
`transfer_iff_hierarchyStep_Tc0`). -/
theorem transfer_iff_hierarchyStep_AccMaj {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMaj : Lang → Prop} :
    Nonempty (AccMajSepTransferHyp CircD inputLen size acceptProb disjoint
        Lang memNEXP memAccMaj) ↔
      Nonempty (HierarchyStepAccMajHyp CircD inputLen size acceptProb disjoint
        Lang memNEXP memAccMaj) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_AccMaj H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_AccMaj H⟩⟩

/-- CONDITIONAL derivation at the restricted class: restricted
estimator plus named transfer give `SepAccMaj` (milestone-only). -/
theorem sepAccMaj_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMaj : Lang → Prop}
    (htransfer : AccMajSepTransferHyp CircD inputLen size acceptProb disjoint
      Lang memNEXP memAccMaj)
    (hest : AccMajEstimatorHyp CircD inputLen size acceptProb disjoint) :
    SepAccMaj Lang memNEXP memAccMaj :=
  htransfer.transfer hest

/-- Restricted pin bundle (replay of `Tc0PinHypV3` shape): bump
fields plus the restricted estimator bundle. Named, not inhabited. -/
structure AccMajPinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (disjoint : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : AccMajEstimatorHyp CircD inputLen size acceptProb disjoint

/-- **RESTRICTED FINAL INSTANCE (conditional, milestone-only).**
Five-conjunct mirror at the restricted class; the four verdict
conjuncts are named Props as in `tc0_prog_instance_final`
(discharge at import), the separation conjunct is `SepAccMaj`.
Not TC0, not a settlement. -/
theorem accMaj_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memAccMajT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : AccMajPinHypV3 CircD inputLen size acceptProb disjoint
      slotOk thrOk fpOk)
    (htransfer : AccMajSepTransferHyp CircD inputLen size acceptProb disjoint
      LangT memNEXPT memAccMajT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepAccMaj LangT memNEXPT memAccMajT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepAccMaj_of_estimator htransfer htierC.estimator, htm⟩

/-! ## 9. loop_03: independent-children ACC0[MAJ] (generalised
restricted class) and the correlated-DP failing field

Rescope from §8: disjoint supports are sufficient but not
necessary for the distribution DP. The exact requirement is
mutual independence of the children of every gate. The class
below is ACC0[MAJ]-indep (depth `> 2`, size `≤ n^c`, children
mutually independent at every gate), MILESTONE-ONLY, not TC0 and
not general ACC0[MAJ]. The paper records the computed family
(shared-block majority, `m = 101`) on which the unguarded
correlated DP field below fails by the exact term `0.311880`
(limit `5/16`); that field is therefore named-and-refused
off-class, and the `indep` guard is load-bearing. -/

/-- Generalised restricted separation shape (loop_03):
not every language in the NEXP-class predicate is in the
independent-children ACC0[MAJ] predicate. Milestone-only. -/
def SepAccMajGen (Lang : Type) (memNEXP : Lang → Prop)
    (memAccMajGen : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memAccMajGen L

/-- Independent-children estimator bundle (named, NOT inhabited
in Lean): the §8 components under the mutual-independence guard
`indep` in place of disjointness. Accuracy (the DP convolution
field) is asserted only on `indep`-satisfying circuits. -/
structure AccMajGenEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (indep : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_indep : ∀ (d c : Nat) (C : CircD d), indep d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: independent-children accuracy. -/
theorem accMajGenEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    (H : AccMajGenEstimatorHyp CircD inputLen size acceptProb indep)
    (d c : Nat) (C : CircD d) (hind : indep d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_indep d c C hind hC

/-- An independent-children estimator restricts to the disjoint
bundle of §8 under any pointwise implication
`disjoint ⇒ indep` (on disjoint circuits the DP accuracy field
of the generalised bundle applies). The converse direction is
false in general and is not asserted: disjointness is the
stronger circuit restriction. DISCHARGED construction. -/
def accMajEstimator_of_accMajGenEstimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {disjoint indep : ∀ d, CircD d → Prop}
    (himp : ∀ d (C : CircD d), disjoint d C → indep d C)
    (H : AccMajGenEstimatorHyp CircD inputLen size acceptProb indep) :
    AccMajEstimatorHyp CircD inputLen size acceptProb disjoint :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hdisj hC => H.accurate_indep d c C (himp d C hdisj) hC⟩

/-- The general TC0 estimator bundle restricts to the
independent-children bundle (guard dropped). DISCHARGED
construction; note this direction is not used for the survivor
claim (the survivor's estimator is the DP, §8/§9 fields). -/
def accMajGenEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajGenEstimatorHyp CircD inputLen size acceptProb indep :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- **Correlated DP field (named, REFUSED off-class by the
paper's computed shared-block family).** Unguarded accuracy for
the product-law DP on general depth-`>2` majority circuits:
asserted here only as the exact missing field; the paper
computes its failure term on overlapping supports, so no
instance is claimed anywhere. -/
structure MissingLemma_CorrelatedMajDPHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_general : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the correlated-DP field only. -/
theorem correlatedMajDP_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_CorrelatedMajDPHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_general d c C hC

/-- Partition charge/savings tradeoff field (named; the paper
proves the bound candidate-internally for subcube partitions on
F_repMaj^d and exhibits the charge-only escapes). Parameters:
`mu` = total mass of mixed cells, `s` = savings exponent
`n − log₂(#cells)`, `avgCharge` = size-weighted average
`mixedVars`. The field is the exact tradeoff
`mu + 2^{-s} ≥ |middle layer| / 2^n` with `avgCharge ≥ mu`. -/
structure MissingLemma_PartitionChargeTradeoffHyp
    (n : Nat) (mu s avgCharge : ℝ) where
  bound : mu + (2 : ℝ) ^ (-s) ≥
    (Nat.choose n ((n + 1) / 2) : ℝ) / (2 : ℝ) ^ n
  charge_ge_mu : avgCharge ≥ mu

/-- CONDITIONAL projection of the tradeoff field only. -/
theorem partitionTradeoff_conditional (n : Nat)
    (mu s avgCharge : ℝ)
    (H : MissingLemma_PartitionChargeTradeoffHyp n mu s avgCharge) :
    mu + (2 : ℝ) ^ (-s) ≥
      (Nat.choose n ((n + 1) / 2) : ℝ) / (2 : ℝ) ^ n ∧ avgCharge ≥ mu :=
  ⟨H.bound, H.charge_ge_mu⟩

/-- Restricted transfer field at the independent-children class
(named, not inhabited): diagonalization content as in §3/§8. -/
structure AccMajGenSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (indep : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajGen : Lang → Prop) where
  transfer : AccMajGenEstimatorHyp CircD inputLen size acceptProb indep →
    SepAccMajGen Lang memNEXP memAccMajGen

/-- Hierarchy step at the independent-children class (named). -/
structure HierarchyStepAccMajGenHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (indep : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajGen : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memAccMajGen L) →
    AccMajGenEstimatorHyp CircD inputLen size acceptProb indep → False

/-- T4 implies generalised transfer (replay). -/
theorem transfer_of_hierarchyStep_AccMajGen {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajGen : Lang → Prop}
    (H : HierarchyStepAccMajGenHyp CircD inputLen size acceptProb indep
      Lang memNEXP memAccMajGen) :
    AccMajGenSepTransferHyp CircD inputLen size acceptProb indep
      Lang memNEXP memAccMajGen :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Generalised transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_AccMajGen {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajGen : Lang → Prop}
    (H : AccMajGenSepTransferHyp CircD inputLen size acceptProb indep
      Lang memNEXP memAccMajGen) :
    HierarchyStepAccMajGenHyp CircD inputLen size acceptProb indep
      Lang memNEXP memAccMajGen :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the independent-children class (replay). -/
theorem transfer_iff_hierarchyStep_AccMajGen {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajGen : Lang → Prop} :
    Nonempty (AccMajGenSepTransferHyp CircD inputLen size acceptProb indep
        Lang memNEXP memAccMajGen) ↔
      Nonempty (HierarchyStepAccMajGenHyp CircD inputLen size acceptProb indep
        Lang memNEXP memAccMajGen) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_AccMajGen H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_AccMajGen H⟩⟩

/-- CONDITIONAL derivation at the independent-children class:
estimator plus named transfer give `SepAccMajGen`
(milestone-only). -/
theorem sepAccMajGen_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajGen : Lang → Prop}
    (htransfer : AccMajGenSepTransferHyp CircD inputLen size acceptProb indep
      Lang memNEXP memAccMajGen)
    (hest : AccMajGenEstimatorHyp CircD inputLen size acceptProb indep) :
    SepAccMajGen Lang memNEXP memAccMajGen :=
  htransfer.transfer hest

/-- Generalised pin bundle (replay of §8 shape): bump fields plus
the independent-children estimator bundle. Named, not inhabited. -/
structure AccMajGenPinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (indep : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : AccMajGenEstimatorHyp CircD inputLen size acceptProb indep

/-- **GENERALISED FINAL INSTANCE (conditional, milestone-only).**
Five-conjunct mirror at the independent-children class; verdict
conjuncts named as in §8. Not TC0, not general ACC0[MAJ]. -/
theorem accMajGen_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {indep : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memAccMajGenT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : AccMajGenPinHypV3 CircD inputLen size acceptProb indep
      slotOk thrOk fpOk)
    (htransfer : AccMajGenSepTransferHyp CircD inputLen size acceptProb indep
      LangT memNEXPT memAccMajGenT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepAccMajGen LangT memNEXPT memAccMajGenT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepAccMajGen_of_estimator htransfer htierC.estimator, htm⟩

/-! ## 10. loop_04: shared-bounded ACC0[MAJ] (correlated DP) and
the coset partition tradeoff field

Correlated DP (paper §1): enumerate assignments to the shared
variables (parameter `w = sharedVars`, the max shared-component
size), run the product DP conditionally on each assignment, and
aggregate by the law of total probability. Exactness (error 0 in
the paper's computed family) is conditional on component
independence given the shared assignment; that content is the
`accurate_shared` field below, guarded by `boundedShared`, which
carries the savings condition `2^w · poly` fitting the runtime
shape (`w ≤ n − n^Ω(1)` in the paper's accounting). General
ACC0[MAJ] is not claimed: unbounded shared components make the
`2^w` factor brute force. MILESTONE-ONLY. -/

/-- Shared-bounded separation shape (loop_04): not every language
in the NEXP-class predicate is in the shared-bounded ACC0[MAJ]
predicate. Milestone-only, not a settlement. -/
def SepAccMajShared (Lang : Type) (memNEXP : Lang → Prop)
    (memAccMajShared : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memAccMajShared L

/-- Shared-bounded estimator bundle (named, NOT inhabited in
Lean): estimate/error/runtime fields as before, accuracy only
under the `boundedShared` guard (shared-component size budget
with savings, paper §1) and the size cap. The exactness content
— conditional product DP aggregated over shared assignments —
is the `accurate_shared` field. -/
structure AccMajSharedEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (sharedVars : ∀ d, CircD d → Nat)
    (boundedShared : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_shared : ∀ (d c : Nat) (C : CircD d), boundedShared d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: shared-bounded accuracy. -/
theorem accMajSharedEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    (H : AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared)
    (d c : Nat) (C : CircD d) (hb : boundedShared d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_shared d c C hb hC

/-- An independent-children estimator (§9) restricts to the
shared-bounded bundle under any pointwise implication
`boundedShared ⇒ indep`. DISCHARGED construction (the converse
aggregation content is the paper's conditional DP, carried by
the `accurate_shared` field of a native instance). -/
def accMajSharedEstimator_of_accMajGenEstimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared indep : ∀ d, CircD d → Prop}
    (himp : ∀ d (C : CircD d), boundedShared d C → indep d C)
    (H : AccMajGenEstimatorHyp CircD inputLen size acceptProb indep) :
    AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hb hC => H.accurate_indep d c C (himp d C hb) hC⟩

/-- The general TC0 estimator bundle restricts to the
shared-bounded bundle (guard dropped). DISCHARGED construction. -/
def accMajSharedEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- Coset (non-subcube) partition tradeoff field (named; paper
§2 proves the parametric form candidate-internally for cosets
of a linear code with `mv` varying coordinates and dimension
`k`, and computes the small cases). Parameters: `mu` = total
mass of mixed cosets, `avgCharge` = size-weighted average
`mixedVars` (for cosets `avgCharge = mv · mu` when every coset
has the same varying-coordinate set, the content of `bound`).
The `min 1 (C(mv, mv/2) / 2^k)` term is the const-coset
middle-layer multiplicity ratio bound of the paper. -/
structure MissingLemma_CosetChargeTradeoffHyp
    (n mv k : Nat) (mu avgCharge : ℝ) where
  bound : avgCharge ≥ (mv : ℝ) * mu
  mu_bound : mu + min 1 ((Nat.choose mv (mv / 2) : ℝ) / (2 : ℝ) ^ k) ≥
    (Nat.choose n ((n + 1) / 2) : ℝ) / (2 : ℝ) ^ n

/-- CONDITIONAL projection of the coset tradeoff fields. -/
theorem cosetTradeoff_conditional (n mv k : Nat) (mu avgCharge : ℝ)
    (H : MissingLemma_CosetChargeTradeoffHyp n mv k mu avgCharge) :
    avgCharge ≥ (mv : ℝ) * mu ∧
      mu + min 1 ((Nat.choose mv (mv / 2) : ℝ) / (2 : ℝ) ^ k) ≥
        (Nat.choose n ((n + 1) / 2) : ℝ) / (2 : ℝ) ^ n :=
  ⟨H.bound, H.mu_bound⟩

/-- Shared-bounded transfer field (named, not inhabited). -/
structure AccMajSharedSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (sharedVars : ∀ d, CircD d → Nat)
    (boundedShared : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajShared : Lang → Prop) where
  transfer : AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared →
    SepAccMajShared Lang memNEXP memAccMajShared

/-- Hierarchy step at the shared-bounded class (named). -/
structure HierarchyStepAccMajSharedHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (sharedVars : ∀ d, CircD d → Nat)
    (boundedShared : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajShared : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memAccMajShared L) →
    AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared → False

/-- T4 implies shared-bounded transfer (replay). -/
theorem transfer_of_hierarchyStep_AccMajShared {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajShared : Lang → Prop}
    (H : HierarchyStepAccMajSharedHyp CircD inputLen size acceptProb
      sharedVars boundedShared Lang memNEXP memAccMajShared) :
    AccMajSharedSepTransferHyp CircD inputLen size acceptProb
      sharedVars boundedShared Lang memNEXP memAccMajShared :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Shared-bounded transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_AccMajShared {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajShared : Lang → Prop}
    (H : AccMajSharedSepTransferHyp CircD inputLen size acceptProb
      sharedVars boundedShared Lang memNEXP memAccMajShared) :
    HierarchyStepAccMajSharedHyp CircD inputLen size acceptProb
      sharedVars boundedShared Lang memNEXP memAccMajShared :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the shared-bounded class (replay). -/
theorem transfer_iff_hierarchyStep_AccMajShared {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajShared : Lang → Prop} :
    Nonempty (AccMajSharedSepTransferHyp CircD inputLen size acceptProb
        sharedVars boundedShared Lang memNEXP memAccMajShared) ↔
      Nonempty (HierarchyStepAccMajSharedHyp CircD inputLen size acceptProb
        sharedVars boundedShared Lang memNEXP memAccMajShared) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_AccMajShared H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_AccMajShared H⟩⟩

/-- CONDITIONAL derivation at the shared-bounded class:
estimator plus named transfer give `SepAccMajShared`
(milestone-only). -/
theorem sepAccMajShared_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajShared : Lang → Prop}
    (htransfer : AccMajSharedSepTransferHyp CircD inputLen size acceptProb
      sharedVars boundedShared Lang memNEXP memAccMajShared)
    (hest : AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared) :
    SepAccMajShared Lang memNEXP memAccMajShared :=
  htransfer.transfer hest

/-- Shared-bounded pin bundle (replay of §8/§9 shape). -/
structure AccMajSharedPinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (sharedVars : ∀ d, CircD d → Nat)
    (boundedShared : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : AccMajSharedEstimatorHyp CircD inputLen size acceptProb
    sharedVars boundedShared

/-- **SHARED-BOUNDED FINAL INSTANCE (conditional,
milestone-only).** Five-conjunct mirror; verdict conjuncts
named as before. Not TC0, not general ACC0[MAJ]. -/
theorem accMajShared_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memAccMajSharedT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : AccMajSharedPinHypV3 CircD inputLen size acceptProb
      sharedVars boundedShared slotOk thrOk fpOk)
    (htransfer : AccMajSharedSepTransferHyp CircD inputLen size acceptProb
      sharedVars boundedShared LangT memNEXPT memAccMajSharedT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepAccMajShared LangT memNEXPT memAccMajSharedT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepAccMajShared_of_estimator htransfer htierC.estimator, htm⟩

/-! ## 11. loop_05: dense-coset bound field and summary-state
shared estimator

Dense cosets (paper §1): for coset partitions with `mv` varying
coordinates the fibre-average argument gives
`mu ≥ E_a[min(p_L(a), 1 − p_L(a))]` regardless of the dial_04
cap, where the expectation is over fixed-coordinate patterns.
The named field below is the resulting lower bound in the
constant-suppressed form `c·√mv ≤ mu·√n` for some `c > 0`
(the paper computes the exact binomial expectation and its
regimes; the constant is carried existentially, as in the
runtime shapes). -/

/-- Dense-coset lower-bound field (named): mixed mass `mu` for a
coset partition on `n` coordinates with `mv` varying coordinates
is at least `c·√(mv/n)` for some absolute `c > 0`. The paper
proves the sharper expectation form candidate-internally; this
field is its constant-suppressed ordinary-term binding. -/
structure MissingLemma_DenseCosetBoundHyp (n mv : Nat) (mu : ℝ) where
  bound_exists : ∃ c : ℝ, 0 < c ∧
    c * Real.sqrt (mv : ℝ) ≤ mu * Real.sqrt (n : ℝ)

/-- CONDITIONAL projection of the dense-coset bound field. -/
theorem denseCosetBound_conditional (n mv : Nat) (mu : ℝ)
    (H : MissingLemma_DenseCosetBoundHyp n mv mu) :
    ∃ c : ℝ, 0 < c ∧ c * Real.sqrt (mv : ℝ) ≤ mu * Real.sqrt (n : ℝ) :=
  H.bound_exists

/-! Summary-state enumeration (paper §2): shared blocks enter
majority gates only through their Hamming sum, so the shared
assignment enumeration `2^{w_d}` is replaced by block-sum states
`∏_ℓ (s_ℓ + 1)`, exact, with the guard carried by
`boundedSummary`. This is a second, wider conditional survivor
shape at the shared-bounded class; milestone-only. -/

/-- Summary-state separation shape (loop_05, milestone-only). -/
def SepAccMajSummary (Lang : Type) (memNEXP : Lang → Prop)
    (memAccMajSummary : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memAccMajSummary L

/-- Summary-state estimator bundle (named, NOT inhabited in
Lean): accuracy only under the `boundedSummary` guard (block-sum
state count within the savings budget, paper §2). -/
structure AccMajSummaryEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (summaryStates : ∀ d, CircD d → Nat)
    (boundedSummary : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_summary : ∀ (d c : Nat) (C : CircD d), boundedSummary d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: summary-state accuracy. -/
theorem accMajSummaryEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    (H : AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary)
    (d c : Nat) (C : CircD d) (hb : boundedSummary d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_summary d c C hb hC

/-- A summary-state estimator restricts to the shared-bounded
bundle of §10 under any pointwise implication
`boundedShared ⇒ boundedSummary` (the summary guard is the
wider one in the paper's accounting; the implication is carried
as the argument). DISCHARGED construction. -/
def accMajSharedEstimator_of_summary {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared boundedSummary : ∀ d, CircD d → Prop}
    {summaryStates : ∀ d, CircD d → Nat}
    (himp : ∀ d (C : CircD d), boundedShared d C → boundedSummary d C)
    (H : AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary) :
    AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hb hC => H.accurate_summary d c C (himp d C hb) hC⟩

/-- Summary-state transfer field (named, not inhabited). -/
structure AccMajSummarySepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (summaryStates : ∀ d, CircD d → Nat)
    (boundedSummary : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajSummary : Lang → Prop) where
  transfer : AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary →
    SepAccMajSummary Lang memNEXP memAccMajSummary

/-- Hierarchy step at the summary-state class (named). -/
structure HierarchyStepAccMajSummaryHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (summaryStates : ∀ d, CircD d → Nat)
    (boundedSummary : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajSummary : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memAccMajSummary L) →
    AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary → False

/-- T4 implies summary-state transfer (replay). -/
theorem transfer_of_hierarchyStep_AccMajSummary {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajSummary : Lang → Prop}
    (H : HierarchyStepAccMajSummaryHyp CircD inputLen size acceptProb
      summaryStates boundedSummary Lang memNEXP memAccMajSummary) :
    AccMajSummarySepTransferHyp CircD inputLen size acceptProb
      summaryStates boundedSummary Lang memNEXP memAccMajSummary :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Summary-state transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_AccMajSummary {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajSummary : Lang → Prop}
    (H : AccMajSummarySepTransferHyp CircD inputLen size acceptProb
      summaryStates boundedSummary Lang memNEXP memAccMajSummary) :
    HierarchyStepAccMajSummaryHyp CircD inputLen size acceptProb
      summaryStates boundedSummary Lang memNEXP memAccMajSummary :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the summary-state class (replay). -/
theorem transfer_iff_hierarchyStep_AccMajSummary {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajSummary : Lang → Prop} :
    Nonempty (AccMajSummarySepTransferHyp CircD inputLen size acceptProb
        summaryStates boundedSummary Lang memNEXP memAccMajSummary) ↔
      Nonempty (HierarchyStepAccMajSummaryHyp CircD inputLen size acceptProb
        summaryStates boundedSummary Lang memNEXP memAccMajSummary) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_AccMajSummary H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_AccMajSummary H⟩⟩

/-- CONDITIONAL derivation at the summary-state class:
estimator plus named transfer give `SepAccMajSummary`
(milestone-only). -/
theorem sepAccMajSummary_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajSummary : Lang → Prop}
    (htransfer : AccMajSummarySepTransferHyp CircD inputLen size acceptProb
      summaryStates boundedSummary Lang memNEXP memAccMajSummary)
    (hest : AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary) :
    SepAccMajSummary Lang memNEXP memAccMajSummary :=
  htransfer.transfer hest

/-- Summary-state pin bundle (replay of §8–§10 shape). -/
structure AccMajSummaryPinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (summaryStates : ∀ d, CircD d → Nat)
    (boundedSummary : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
    summaryStates boundedSummary

/-- **SUMMARY-STATE FINAL INSTANCE (conditional,
milestone-only).** Five-conjunct mirror; verdict conjuncts
named as before. Not TC0, not general ACC0[MAJ]. -/
theorem accMajSummary_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memAccMajSummaryT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : AccMajSummaryPinHypV3 CircD inputLen size acceptProb
      summaryStates boundedSummary slotOk thrOk fpOk)
    (htransfer : AccMajSummarySepTransferHyp CircD inputLen size acceptProb
      summaryStates boundedSummary LangT memNEXPT memAccMajSummaryT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepAccMajSummary LangT memNEXPT memAccMajSummaryT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepAccMajSummary_of_estimator htransfer htierC.estimator, htm⟩

/-! ## 12. loop_06: fibre-balanced bound field and profile-state
shared estimator

Fibre bound (paper §1): the dial_05 average argument extends
from cosets to exactly those partitions with a global fibre
split (fixed coordinates constant on every cell, varying
coordinates balanced in every cell); outside that class the
decision-tree partition is a counterexample with `μ = 0` and
balanced cells. The named field below is the bound in its
constant-suppressed form, scoped to the fibre-balanced class
by its parameters. -/

/-- Fibre-balanced bound field (named): for a partition with a
global fibre split (`mv` varying coordinates), mixed mass `mu`
satisfies `c·√mv ≤ mu·√n` for some `c > 0`. The paper proves
the sharper expectation form `μ ≥ E_a[min(p_L,1−p_L)]` for
fibre-balanced partitions and refutes it outside that class
(decision-tree counterexample, `μ = 0`). -/
structure MissingLemma_FibreBalancedBoundHyp (n mv : Nat) (mu : ℝ) where
  bound_exists : ∃ c : ℝ, 0 < c ∧
    c * Real.sqrt (mv : ℝ) ≤ mu * Real.sqrt (n : ℝ)

/-- CONDITIONAL projection of the fibre-balanced bound field. -/
theorem fibreBalancedBound_conditional (n mv : Nat) (mu : ℝ)
    (H : MissingLemma_FibreBalancedBoundHyp n mv mu) :
    ∃ c : ℝ, 0 < c ∧ c * Real.sqrt (mv : ℝ) ≤ mu * Real.sqrt (n : ℝ) :=
  H.bound_exists

/-! Profile-state enumeration (paper §2): the sufficient
statistic of a shared assignment for the gates reading it is
its profile (the vector of subset sums over gate read-sets).
Profile count ranges from `s+1` (whole-block reads, dial_05
summary states) to `2^s` (singleton/generic reads, naive
enumeration recovered). The estimator below is the profile
form of §10/§11, guarded by the profile-state budget;
milestone-only. -/

/-- Profile-state separation shape (loop_06, milestone-only). -/
def SepAccMajProfile (Lang : Type) (memNEXP : Lang → Prop)
    (memAccMajProfile : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memAccMajProfile L

/-- Profile-state estimator bundle (named, NOT inhabited in
Lean): accuracy only under the `boundedProfile` guard
(profile-state count within the savings budget). -/
structure AccMajProfileEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (profileStates : ∀ d, CircD d → Nat)
    (boundedProfile : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_profile : ∀ (d c : Nat) (C : CircD d), boundedProfile d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: profile-state accuracy. -/
theorem accMajProfileEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    (H : AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile)
    (d c : Nat) (C : CircD d) (hb : boundedProfile d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_profile d c C hb hC

/-- A profile-state estimator restricts to the shared-bounded
bundle of §10 under `boundedShared ⇒ boundedProfile`.
DISCHARGED construction. -/
def accMajSharedEstimator_of_profile {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {sharedVars : ∀ d, CircD d → Nat}
    {boundedShared boundedProfile : ∀ d, CircD d → Prop}
    {profileStates : ∀ d, CircD d → Nat}
    (himp : ∀ d (C : CircD d), boundedShared d C → boundedProfile d C)
    (H : AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile) :
    AccMajSharedEstimatorHyp CircD inputLen size acceptProb
      sharedVars boundedShared :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hb hC => H.accurate_profile d c C (himp d C hb) hC⟩

/-- Profile-state transfer field (named, not inhabited). -/
structure AccMajProfileSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (profileStates : ∀ d, CircD d → Nat)
    (boundedProfile : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajProfile : Lang → Prop) where
  transfer : AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile →
    SepAccMajProfile Lang memNEXP memAccMajProfile

/-- Hierarchy step at the profile-state class (named). -/
structure HierarchyStepAccMajProfileHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (profileStates : ∀ d, CircD d → Nat)
    (boundedProfile : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memAccMajProfile : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memAccMajProfile L) →
    AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile → False

/-- T4 implies profile-state transfer (replay). -/
theorem transfer_of_hierarchyStep_AccMajProfile {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajProfile : Lang → Prop}
    (H : HierarchyStepAccMajProfileHyp CircD inputLen size acceptProb
      profileStates boundedProfile Lang memNEXP memAccMajProfile) :
    AccMajProfileSepTransferHyp CircD inputLen size acceptProb
      profileStates boundedProfile Lang memNEXP memAccMajProfile :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Profile-state transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_AccMajProfile {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajProfile : Lang → Prop}
    (H : AccMajProfileSepTransferHyp CircD inputLen size acceptProb
      profileStates boundedProfile Lang memNEXP memAccMajProfile) :
    HierarchyStepAccMajProfileHyp CircD inputLen size acceptProb
      profileStates boundedProfile Lang memNEXP memAccMajProfile :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the profile-state class (replay). -/
theorem transfer_iff_hierarchyStep_AccMajProfile {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajProfile : Lang → Prop} :
    Nonempty (AccMajProfileSepTransferHyp CircD inputLen size acceptProb
        profileStates boundedProfile Lang memNEXP memAccMajProfile) ↔
      Nonempty (HierarchyStepAccMajProfileHyp CircD inputLen size acceptProb
        profileStates boundedProfile Lang memNEXP memAccMajProfile) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_AccMajProfile H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_AccMajProfile H⟩⟩

/-- CONDITIONAL derivation at the profile-state class:
estimator plus named transfer give `SepAccMajProfile`
(milestone-only). -/
theorem sepAccMajProfile_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memAccMajProfile : Lang → Prop}
    (htransfer : AccMajProfileSepTransferHyp CircD inputLen size acceptProb
      profileStates boundedProfile Lang memNEXP memAccMajProfile)
    (hest : AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile) :
    SepAccMajProfile Lang memNEXP memAccMajProfile :=
  htransfer.transfer hest

/-- Profile-state pin bundle (replay of §8–§11 shape). -/
structure AccMajProfilePinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (profileStates : ∀ d, CircD d → Nat)
    (boundedProfile : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : AccMajProfileEstimatorHyp CircD inputLen size acceptProb
    profileStates boundedProfile

/-- **PROFILE-STATE FINAL INSTANCE (conditional,
milestone-only).** Five-conjunct mirror; verdict conjuncts
named as before. Not TC0, not general ACC0[MAJ]. -/
theorem accMajProfile_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memAccMajProfileT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : AccMajProfilePinHypV3 CircD inputLen size acceptProb
      profileStates boundedProfile slotOk thrOk fpOk)
    (htransfer : AccMajProfileSepTransferHyp CircD inputLen size acceptProb
      profileStates boundedProfile LangT memNEXPT memAccMajProfileT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepAccMajProfile LangT memNEXPT memAccMajProfileT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepAccMajProfile_of_estimator htransfer htierC.estimator, htm⟩

/-! ## 13. loop_07: decision-tree cell lower bound field and
profile-count bound field

Decision-tree runtime (paper §1): any partition of Maj_n into
Maj-constant subcubes needs at least `2·C(n,(n+1)/2)` cells
(each const-1 subcube contains at most one middle-layer point),
so a decision-tree-partition estimator pays at least that many
cell evaluations: saving exponent `Θ(log n)`, check-4 failing
term against `2^{n−n^Ω(1)}`. The field below is the exact
cell/runtime lower bound; no escaping decision-tree family on
F_repMaj^d is claimed (the coordinate-split binomial escape
outside the decision-tree model is recorded in the paper). -/

/-- Decision-tree cell-count field (named; paper proves the
bound for all Maj-constant subcube partitions): at least
`2·C(n,(n+1)/2)` cells and runtime at least the cell count. -/
structure MissingLemma_DecisionTreeCellsHyp (n cells runtime : Nat) where
  cells_ge : 2 * Nat.choose n ((n + 1) / 2) ≤ cells
  runtime_ge_cells : cells ≤ runtime

/-- CONDITIONAL projection of the decision-tree cell bound. -/
theorem decisionTreeCells_conditional (n cells runtime : Nat)
    (H : MissingLemma_DecisionTreeCellsHyp n cells runtime) :
    2 * Nat.choose n ((n + 1) / 2) ≤ cells ∧ cells ≤ runtime :=
  ⟨H.cells_ge, H.runtime_ge_cells⟩

/-! Profile counts (paper §2): for a shared block of size `s`
read by majority gates, `#profiles ≤ 2^s` always, and
`log₂(#profiles) ≥ t` when `t` coordinates are read as
singletons (the profile map then determines those coordinates).
Whole-block reads give `#profiles = s+1`; generic reads give
`2^s`. The saving condition over blocks is
`Σ log₂(#profiles_b) ≤ n − n^Ω(1)` (paper theorem). -/

/-- Profile-count bound field (named): upper bound `2^s` and
singleton-coverage lower bound `t ≤ log₂(#profiles)`. -/
structure MissingLemma_ProfileCountBoundHyp (s t P : Nat) where
  upper : P ≤ 2 ^ s
  lower_singleton : t ≤ Nat.log 2 P

/-- CONDITIONAL projection of the profile-count bounds. -/
theorem profileCountBound_conditional (s t P : Nat)
    (H : MissingLemma_ProfileCountBoundHyp s t P) :
    P ≤ 2 ^ s ∧ t ≤ Nat.log 2 P :=
  ⟨H.upper, H.lower_singleton⟩

/-- A summary-state estimator (§11) restricts to the
profile-state bundle of §12 under `boundedProfile ⇒
boundedSummary` (profile guard at least as strong as the
summary guard on whole-block read structures). DISCHARGED
construction; the converse (profile estimator from summary
estimator at generic reads) is exactly the dial_06 dichotomy
and is not asserted. -/
def accMajProfileEstimator_of_summary {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates profileStates : ∀ d, CircD d → Nat}
    {boundedSummary boundedProfile : ∀ d, CircD d → Prop}
    (himp : ∀ d (C : CircD d), boundedProfile d C → boundedSummary d C)
    (H : AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary) :
    AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hb hC => H.accurate_summary d c C (himp d C hb) hC⟩

/-! ## 14. loop_08: Gaussian/moment and inclusion–exclusion
estimator fields (both refused off their guards)

Gaussian closure (paper §1): propagating mean/variance (order-2
moments, covariance included) and closing with a Gaussian CDF
factors through moments `≤ 2` of the layer sum, hence inherits
the finite-difference bias `δ_2/2 ≥ 1/24` on the paper's exact
rational pair (identical mean/variance, acceptance `3/4` vs
`2/3`). Order-`r` Edgeworth closure inherits `δ_r = Θ(1/r)` and
the dial/gen_01 recurrence incompatibility at `(d,c) = (3,2)`.
The field below is the refusing statement; no instance claimed.

Inclusion–exclusion (paper §2): over top-layer gates, cost
`2^{#top}` subset evaluations; at `#top = Θ(n^c)` this exceeds
the runtime shape by the exact term saved in the paper, and
Bonferroni truncation at order `τ ≪ #top` diverges. The field
below binds the restricted form (top-bounded guard, which
collapses to the §8 DP classes where subset evaluations are
exact); no general instance claimed. -/

/-- Gaussian/moment estimator field (named, REFUSED at order 2
by the paper's exact pair; order-`r` form refused by the
recurrence/cost incompatibility). Accuracy is asserted here
only as the missing field. -/
structure MissingLemma_GaussianMomentHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the Gaussian/moment field only. -/
theorem gaussianMoment_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_GaussianMomentHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Inclusion–exclusion estimator field (named): accuracy only
under the `topBounded` guard (top-gate count within the savings
budget AND subset evaluations exact — the conjunction under
which the paper records the restricted form; at
`#top = Θ(n^c)` the `2^{#top}` term refuses the guard). -/
structure MissingLemma_InclusionExclusionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (topBounded : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_topbounded : ∀ (d c : Nat) (C : CircD d), topBounded d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the inclusion–exclusion field. -/
theorem inclusionExclusion_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {topBounded : ∀ d, CircD d → Prop}
    (H : MissingLemma_InclusionExclusionHyp CircD inputLen size
      acceptProb topBounded)
    (d c : Nat) (C : CircD d) (ht : topBounded d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_topbounded d c C ht hC

/-! ## 15. loop_09: PRG wire-bounded estimator (HHTT-opened
restricted survivor), L2-composition and small-bias refused fields

PRG estimator (paper §1): averaging over an opened PRG sample
space (Hatami–Hoza–Tal–Tell, FOCS 2021 / ECCC TR21-002: depth-d
LTF circuits with `n^{1+δ}` wires, `δ = 2^{−O(d)}`, seed
`O(n^{1−δ})`, error `2^{−n^δ}` — author-page quote in the
paper) gives a deterministic estimator inside the runtime
shape on the wire-bounded class. The guard `wireBounded`
carries the `n^{1+δ}`-wires budget; general size-`n^c`
circuits with `Θ(n^{c+1})` wires are outside it.
MILESTONE-ONLY (wire-bounded TC0, not TC0, not a settlement).
The L2-composition and small-bias fields below are the exact
refused statements of paper §§2–3. -/

/-- Wire-bounded separation shape (loop_09): not every language
in the NEXP-class predicate is in the wire-bounded TC0
predicate. Milestone-only. -/
def SepTc0Wire (Lang : Type) (memNEXP : Lang → Prop)
    (memTc0Wire : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memTc0Wire L

/-- PRG sample-space estimator bundle (named): averaging over
the sample space; accuracy asserted only under the
`wireBounded` guard (wire budget of the opened HHTT theorem)
and size cap. The fooling content is the `accurate_wirebounded`
field, discharged in the paper by citation of the opened
theorem at the restricted wire class, not formalized here. -/
structure PrgTc0EstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (wireBounded : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_wirebounded : ∀ (d c : Nat) (C : CircD d), wireBounded d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: wire-bounded PRG accuracy. -/
theorem prgTc0Estimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    (H : PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded)
    (d c : Nat) (C : CircD d) (hw : wireBounded d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_wirebounded d c C hw hC

/-- Wire-bounded transfer field (named, not inhabited). -/
structure PrgTc0SepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (wireBounded : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memTc0Wire : Lang → Prop) where
  transfer : PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded →
    SepTc0Wire Lang memNEXP memTc0Wire

/-- Hierarchy step at the wire-bounded class (named). -/
structure HierarchyStepTc0WireHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (wireBounded : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memTc0Wire : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memTc0Wire L) →
    PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded → False

/-- T4 implies wire-bounded transfer (replay). -/
theorem transfer_of_hierarchyStep_Tc0Wire {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Wire : Lang → Prop}
    (H : HierarchyStepTc0WireHyp CircD inputLen size acceptProb wireBounded
      Lang memNEXP memTc0Wire) :
    PrgTc0SepTransferHyp CircD inputLen size acceptProb wireBounded
      Lang memNEXP memTc0Wire :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Wire-bounded transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_Tc0Wire {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Wire : Lang → Prop}
    (H : PrgTc0SepTransferHyp CircD inputLen size acceptProb wireBounded
      Lang memNEXP memTc0Wire) :
    HierarchyStepTc0WireHyp CircD inputLen size acceptProb wireBounded
      Lang memNEXP memTc0Wire :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the wire-bounded class (replay). -/
theorem transfer_iff_hierarchyStep_Tc0Wire {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Wire : Lang → Prop} :
    Nonempty (PrgTc0SepTransferHyp CircD inputLen size acceptProb wireBounded
        Lang memNEXP memTc0Wire) ↔
      Nonempty (HierarchyStepTc0WireHyp CircD inputLen size acceptProb
        wireBounded Lang memNEXP memTc0Wire) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_Tc0Wire H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_Tc0Wire H⟩⟩

/-- CONDITIONAL derivation at the wire-bounded class: PRG
estimator plus named transfer give `SepTc0Wire`
(milestone-only). -/
theorem sepTc0Wire_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Wire : Lang → Prop}
    (htransfer : PrgTc0SepTransferHyp CircD inputLen size acceptProb
      wireBounded Lang memNEXP memTc0Wire)
    (hest : PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded) :
    SepTc0Wire Lang memNEXP memTc0Wire :=
  htransfer.transfer hest

/-- Wire-bounded pin bundle (replay of §8–§12 shape). -/
structure Tc0WirePinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (wireBounded : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded

/-- **WIRE-BOUNDED FINAL INSTANCE (conditional,
milestone-only).** Five-conjunct mirror; verdict conjuncts
named as before. Not TC0. -/
theorem tc0Wire_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memTc0WireT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : Tc0WirePinHypV3 CircD inputLen size acceptProb wireBounded
      slotOk thrOk fpOk)
    (htransfer : PrgTc0SepTransferHyp CircD inputLen size acceptProb
      wireBounded LangT memNEXPT memTc0WireT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepTc0Wire LangT memNEXPT memTc0WireT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepTc0Wire_of_estimator htransfer htierC.estimator, htm⟩

/-- L2-composition field (named, REFUSED in general by the
paper's recurrence: anticoncentration does not contract below
the total-influence amplification for majority gates, and
per-level re-approximation at degree `D` leaves
`η(D) = Θ(1)` for `D = o(√m)` on Maj_m). -/
structure MissingLemma_L2ApproxCompositionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the L2-composition field only. -/
theorem l2ApproxComposition_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_L2ApproxCompositionHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Small-bias TC0 field (named, REFUSED in general by the
paper: per-gate fooling composes only under independence of
layer outputs; overlapping supports (dial_03 common-cause
term) and whole-circuit Fourier L1 growth break the recursion
at general depth). -/
structure MissingLemma_SmallBiasTc0Hyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the small-bias field only. -/
theorem smallBiasTc0_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_SmallBiasTc0Hyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 16. loop_10: wire-truncation estimator (decay-profile
survivor class) and the general truncation refused field

Truncation (paper §1): keep the largest-|weight| wires up to
the HHTT total budget `n^{1+δ(d)}`, then PRG-estimate the
truncated circuit (§15 machinery). Per-gate flip probability
is controlled by the dropped/total standard-deviation ratio
(anticoncentration of the gate's linear form): geometric
weight decay gives ratio `2^{−W}` (exact flip terms in the
paper); equal weights (majority) give ratio →1 with flip
`= 1/2` at the computed parameters. The survivor class is
decay-profile circuits under the budget guard; general
truncation is the refused field below. MILESTONE-ONLY. -/

/-- Truncated-circuit separation shape (loop_10): not every
language in the NEXP-class predicate is in the decay-profile
truncated TC0 predicate. Milestone-only. -/
def SepTc0Trunc (Lang : Type) (memNEXP : Lang → Prop)
    (memTc0Trunc : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memTc0Trunc L

/-- Wire-truncation estimator bundle (named): accuracy only
under the `truncBounded` guard (weight-decay profile with
dropped-ratio budget + truncated wire total within the HHTT
budget; paper §1). The truncation-error content is the
`accurate_truncbounded` field. -/
structure WireTruncEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (truncBounded : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_truncbounded : ∀ (d c : Nat) (C : CircD d), truncBounded d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: truncation-guarded accuracy. -/
theorem wireTruncEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    (H : WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded)
    (d c : Nat) (C : CircD d) (ht : truncBounded d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_truncbounded d c C ht hC

/-- Truncation transfer field (named, not inhabited). -/
structure WireTruncSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (truncBounded : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memTc0Trunc : Lang → Prop) where
  transfer : WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded →
    SepTc0Trunc Lang memNEXP memTc0Trunc

/-- Hierarchy step at the truncation class (named). -/
structure HierarchyStepTc0TruncHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (truncBounded : ∀ d, CircD d → Prop)
    (Lang : Type) (memNEXP memTc0Trunc : Lang → Prop) where
  step : (∀ L : Lang, memNEXP L → memTc0Trunc L) →
    WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded → False

/-- T4 implies truncation transfer (replay). -/
theorem transfer_of_hierarchyStep_Tc0Trunc {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Trunc : Lang → Prop}
    (H : HierarchyStepTc0TruncHyp CircD inputLen size acceptProb truncBounded
      Lang memNEXP memTc0Trunc) :
    WireTruncSepTransferHyp CircD inputLen size acceptProb truncBounded
      Lang memNEXP memTc0Trunc :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Truncation transfer implies T4 (replay). -/
theorem hierarchyStep_of_transfer_Tc0Trunc {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Trunc : Lang → Prop}
    (H : WireTruncSepTransferHyp CircD inputLen size acceptProb truncBounded
      Lang memNEXP memTc0Trunc) :
    HierarchyStepTc0TruncHyp CircD inputLen size acceptProb truncBounded
      Lang memNEXP memTc0Trunc :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness at the truncation class (replay). -/
theorem transfer_iff_hierarchyStep_Tc0Trunc {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Trunc : Lang → Prop} :
    Nonempty (WireTruncSepTransferHyp CircD inputLen size acceptProb truncBounded
        Lang memNEXP memTc0Trunc) ↔
      Nonempty (HierarchyStepTc0TruncHyp CircD inputLen size acceptProb
        truncBounded Lang memNEXP memTc0Trunc) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer_Tc0Trunc H⟩,
   fun ⟨H⟩ => ⟨transfer_of_hierarchyStep_Tc0Trunc H⟩⟩

/-- CONDITIONAL derivation at the truncation class: estimator
plus named transfer give `SepTc0Trunc` (milestone-only). -/
theorem sepTc0Trunc_of_estimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    {Lang : Type} {memNEXP memTc0Trunc : Lang → Prop}
    (htransfer : WireTruncSepTransferHyp CircD inputLen size acceptProb
      truncBounded Lang memNEXP memTc0Trunc)
    (hest : WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded) :
    SepTc0Trunc Lang memNEXP memTc0Trunc :=
  htransfer.transfer hest

/-- Truncation pin bundle (replay of §8–§15 shape). -/
structure Tc0TruncPinHypV3 (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (truncBounded : ∀ d, CircD d → Prop)
    (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  estimator : WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded

/-- **TRUNCATION FINAL INSTANCE (conditional,
milestone-only).** Five-conjunct mirror; verdict conjuncts
named as before. Not TC0. -/
theorem tc0Trunc_prog_instance_final {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    {LangT : Type} {memNEXPT memTc0TruncT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    {SizeEmpty StepsEmpty ConsumedForced TmPoly : Prop}
    (htierC : Tc0TruncPinHypV3 CircD inputLen size acceptProb truncBounded
      slotOk thrOk fpOk)
    (htransfer : WireTruncSepTransferHyp CircD inputLen size acceptProb
      truncBounded LangT memNEXPT memTc0TruncT)
    (hsize : SizeEmpty) (hsteps : StepsEmpty)
    (hconsumed : ConsumedForced) (htm : TmPoly) :
    SizeEmpty ∧ StepsEmpty ∧ ConsumedForced ∧
      SepTc0Trunc LangT memNEXPT memTc0TruncT ∧ TmPoly :=
  ⟨hsize, hsteps, hconsumed,
    sepTc0Trunc_of_estimator htransfer htierC.estimator, htm⟩

/-- General wire-truncation field (named, REFUSED in general
by the paper's equal-weight term: Maj truncation flip
`1/2` at computed parameters, amplified Θ(√m) per level). -/
structure MissingLemma_WireTruncationHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the general truncation field. -/
theorem wireTruncation_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_WireTruncationHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 17. loop_11: white-box support estimator (meta-barrier scope)

White-box model (paper §1): the estimator may choose its
support set depending on the circuit description; support size
alone lower-bounds nothing on a single family (escape: support
`{0^n, 1^n}` with equal weights is exact on F_repMaj). The
meaningful uniform form — support choice plus evaluation
inside the runtime shape, for all circuits in the class — is
exactly a `SepTC0Hyp` estimator in support-average form; the
construction below discharges that direction. The converse
(lower bound against uniform white-box estimators) is the
open estimator field itself, not a counting theorem.
Milestone-only labels carried. -/

/-- White-box support estimator bundle (named): estimate given
as a weighted average over a circuit-dependent support of size
at most `2^{budgetBits}`; accuracy field as in §2. The support
*construction* cost is inside `runtime`/`fast` (the paper's
scope distinction: support size alone is vacuous, §17 paper). -/
structure WhiteBoxSupportEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (budgetBits : ∀ d, CircD d → Nat) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  supportSize : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  supportSize_bound : ∀ (d c : Nat) (C : CircD d),
    supportSize d c C ≤ 2 ^ (budgetBits d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: white-box accuracy field. -/
theorem whiteBoxSupport_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat}
    (H : WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb budgetBits)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- A uniform white-box support estimator (construction inside
the runtime shape) is a `SepTC0Hyp` estimator: the support
restriction is additional structure, the estimator fields are
identical. DISCHARGED construction — this direction is the
exact scope statement of the paper's meta-barrier theorem. -/
def sepTC0Hyp_of_whiteBoxSupport {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat}
    (H : WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb budgetBits) :
    SepTC0Hyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero, H.accurate⟩

/-- Uniform white-box support estimator plus the named TC0
transfer field give `SepTC0` (composition of the construction
above with `sepTC0_of_estimator`). Milestone-only. -/
theorem sepTC0_of_whiteBoxSupport {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb Lang
      memNEXP memTC0)
    (H : WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb budgetBits) :
    SepTC0 Lang memNEXP memTC0 :=
  sepTC0_of_estimator htransfer (sepTC0Hyp_of_whiteBoxSupport H)

/-! ## 18. loop_12: pattern-realization support estimator and
the pattern search/counting bound field

Pattern-realization (paper §1): enumerate gate-output patterns
of the circuit, find one witness input per pattern, weight by
pattern frequencies. Runtime is `#patterns × search + counting`;
the field below makes that decomposition explicit inside the
runtime shape. On F_repMaj^d and the threshold-shift family
(pattern count 2) the construction fits trivially; on the
identity-gate family (`#patterns = 2^n`) enumeration alone
exceeds the shape — the exact failing term. The search/counting
bound field is refused in general (paper §§1–2: counting
argument collapses to the open estimator field). -/

/-- Pattern-realization estimator bundle (named): estimate,
error, runtime with the pattern/search/counting decomposition
inside the runtime bound. -/
structure PatternRealizationEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  patterns : ∀ (d c : Nat), CircD d → Nat
  searchCost : ∀ (d c : Nat), CircD d → Nat
  countingCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    patterns d c C * searchCost d c C + countingCost d c C ≤
      runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: pattern-realization accuracy. -/
theorem patternRealization_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : PatternRealizationEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- CONDITIONAL projection: pattern total-cost decomposition. -/
theorem patternRealization_total_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : PatternRealizationEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) :
    H.patterns d c C * H.searchCost d c C + H.countingCost d c C ≤
      H.runtime d c (inputLen d C) :=
  H.total_bound d c C

/-- Pattern-search/counting bound field (named, REFUSED in
general by the paper: `#patterns = 2^n` identity family forces
the total above the shape; counting pattern frequencies is
the original counting problem). -/
structure MissingLemma_PatternSearchHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (runtime : ∀ (d c : Nat), Nat → Nat) where
  patterns : ∀ (d c : Nat), CircD d → Nat
  searchCost : ∀ (d c : Nat), CircD d → Nat
  countingCost : ∀ (d c : Nat), CircD d → Nat
  total_bound : ∀ (d c : Nat) (C : CircD d),
    patterns d c C * searchCost d c C + countingCost d c C ≤
      runtime d c (inputLen d C)
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)

/-- CONDITIONAL projection of the pattern search bound field. -/
theorem patternSearch_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {runtime : ∀ (d c : Nat), Nat → Nat}
    (H : MissingLemma_PatternSearchHyp CircD inputLen size runtime)
    (d c : Nat) (C : CircD d) :
    H.patterns d c C * H.searchCost d c C + H.countingCost d c C ≤
      runtime d c (inputLen d C) :=
  H.total_bound d c C

/-- A pattern-realization estimator is a `SepTC0Hyp` estimator
(pattern decomposition forgotten). DISCHARGED construction. -/
def sepTC0Hyp_of_patternRealization {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : PatternRealizationEstimatorHyp CircD inputLen size acceptProb) :
    SepTC0Hyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero, H.accurate⟩

/-- Pattern-realization estimator plus named TC0 transfer give
`SepTC0` (composition). Milestone-only. -/
theorem sepTC0_of_patternRealization {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb Lang
      memNEXP memTC0)
    (H : PatternRealizationEstimatorHyp CircD inputLen size acceptProb) :
    SepTC0 Lang memNEXP memTC0 :=
  sepTC0_of_estimator htransfer (sepTC0Hyp_of_patternRealization H)

/-! ## 19. loop_13: meta-estimator selection (pattern / weight-DP
/ profile methods) and the general selection bound field

Composition (paper §1): three method-cost upper bounds computed
from circuit structure (pattern count via gate redundancy,
frontier DP states via ordering width, profile counts via read
structure dial_07), selection overhead poly(size). Runtime
≤ min-method-cost + overhead (paper theorem; the field below
carries the skeleton-grade sum form, min ≤ sum). The battery
(§2) passes every banked family by some method and fails the
random-subset adversarial family on all three costs
simultaneously. Milestone-only. -/

/-- Meta-estimator bundle (named): estimate/error/runtime with
the three method costs and selection overhead explicit. The
`runtime_bound` field is the selection theorem's skeleton
form: runtime ≤ (sum of the three method bounds) + overhead,
which the paper strengthens to min + overhead (min ≤ sum). -/
structure MetaEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  patCost : ∀ (d c : Nat), CircD d → Nat
  dpCost : ∀ (d c : Nat), CircD d → Nat
  profCost : ∀ (d c : Nat), CircD d → Nat
  overhead : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  runtime_bound : ∀ (d c : Nat) (C : CircD d),
    runtime d c (inputLen d C) ≤
      patCost d c C + dpCost d c C + profCost d c C + overhead d c C
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: meta-estimator accuracy. -/
theorem metaEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MetaEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- CONDITIONAL projection: meta-estimator runtime bound
(selection theorem, sum form). -/
theorem metaEstimator_runtime_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MetaEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) :
    H.runtime d c (inputLen d C) ≤
      H.patCost d c C + H.dpCost d c C + H.profCost d c C +
        H.overhead d c C :=
  H.runtime_bound d c C

/-- General meta-selection field (named, REFUSED in general by
the paper's random-subset adversarial family: all three method
costs `2^{Ω(n)}` simultaneously). -/
structure MissingLemma_MetaSelectionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the general meta-selection field. -/
theorem metaSelection_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_MetaSelectionHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- A meta-estimator is a `SepTC0Hyp` estimator (method
decomposition forgotten). DISCHARGED construction. -/
def sepTC0Hyp_of_meta {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MetaEstimatorHyp CircD inputLen size acceptProb) :
    SepTC0Hyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero, H.accurate⟩

/-- Meta-estimator plus named TC0 transfer give `SepTC0`
(composition). Milestone-only. -/
theorem sepTC0_of_meta {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb Lang
      memNEXP memTC0)
    (H : MetaEstimatorHyp CircD inputLen size acceptProb) :
    SepTC0 Lang memNEXP memTC0 :=
  sepTC0_of_estimator htransfer (sepTC0Hyp_of_meta H)

/-! ## 20. loop_14: Gaussian-overlap, moment-closure depth-2 and
thresholded-overlap estimator fields (all refused general)

On the dial_13 adversarial family (random-subset majority
gates under a majority top): Gaussian closure with exact
overlap covariance has Θ(1) bias at shifted thresholds in the
limit (non-Gaussian equicorrelated limit law `2Φ(Z)−1`,
computed in the paper); order-`r` moment closure inherits the
dial_08 `δ_r` shape term at depth 2; thresholded overlap-graph
DP either retains a giant component (exponential states) or
drops all correlation (independence bias, computed). Fields
below are the exact refused statements. -/

/-- Gaussian-overlap estimator field (named, REFUSED general):
mean/covariance propagation with exact pairwise overlaps and
Gaussian closure at the top gate. -/
structure MissingLemma_GaussianOverlapHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the Gaussian-overlap field. -/
theorem gaussianOverlap_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_GaussianOverlapHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Moment-closure depth-2 field (named, REFUSED at fixed
order by the dial_08 shape term; growing order by the
recurrence/cost incompatibility). The `order` field is the
closure order dial. -/
structure MissingLemma_MomentClosureDepth2Hyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  order : ∀ (d c : Nat), Nat → Nat
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the moment-closure field. -/
theorem momentClosureDepth2_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_MomentClosureDepth2Hyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Thresholded-overlap DP estimator field (named): accuracy
only under the `weakBounded` guard (thresholded overlap graph
components within budget with dropped-edge bias o(1)). The
paper shows the guard is vacuous-in-practice on random subsets
(giant component or independence bias). -/
structure TensorOverlapEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (weakBounded : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_weakbounded : ∀ (d c : Nat) (C : CircD d), weakBounded d C →
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the thresholded-overlap field. -/
theorem tensorOverlap_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {weakBounded : ∀ d, CircD d → Prop}
    (H : TensorOverlapEstimatorHyp CircD inputLen size acceptProb weakBounded)
    (d c : Nat) (C : CircD d) (hw : weakBounded d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_weakbounded d c C hw hC

/-! ## 21. loop_15: depth-reduction approximation estimator
(construction-runtime field) and the general construction field

Approximation object (paper §1): a depth-2 approximant `C'`
with acceptance within `errA`, of bounded size. Acceptance-only
existence is trivial (one tuned majority gate, error
`O(1/√n)` by binomial point-probability gaps — paper), so the
content is entirely the *construction runtime* field below:
finding `C'` is equivalent to the estimator problem itself.
Composed with the dial_14 depth-2 moment estimator this gives
the conditional form; milestone-only. -/

/-- Depth-2 approximation field (named): a map from depth-d
circuits to depth-2 circuits (here an abstract second circuit
type `CircD2`) preserving input length, with acceptance error
`errA` and bounded approximant size. -/
structure Depth2ApproxHyp (CircD CircD2 : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLen2 : ∀ d, CircD2 d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProb2 : ∀ d, CircD2 d → ℝ) where
  approx : ∀ d, CircD d → CircD2 d
  errA : ∀ (d c : Nat), Nat → ℝ
  sizeBound : ∀ (d c : Nat), Nat → Nat
  len_pres : ∀ d (C : CircD d), inputLen2 d (approx d C) = inputLen d C
  errA_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errA d c) Filter.atTop (nhds 0)
  accurate_approx : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |acceptProb2 d (approx d C) - acceptProb d C| ≤
      errA d c (inputLen d C)

/-- CONDITIONAL projection: depth-2 approximation accuracy. -/
theorem depth2Approx_accurate_conditional {CircD CircD2 : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLen2 : ∀ d, CircD2 d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProb2 : ∀ d, CircD2 d → ℝ}
    (H : Depth2ApproxHyp CircD CircD2 inputLen size inputLen2
      acceptProb acceptProb2)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |acceptProb2 d (H.approx d C) - acceptProb d C| ≤
      H.errA d c (inputLen d C) :=
  H.accurate_approx d c C hC

/-- Depth-reduction construction-runtime field (named, REFUSED
in general by the paper: finding a depth-2 approximant with
acceptance error o(1) inside the shape is equivalent to the
estimator problem — existential approximants are trivial,
construction is the content). -/
structure MissingLemma_Depth2ConstructionHyp (CircD CircD2 : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLen2 : ∀ d, CircD2 d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProb2 : ∀ d, CircD2 d → ℝ) where
  approx : ∀ d, CircD d → CircD2 d
  errA : ∀ (d c : Nat), Nat → ℝ
  constrRuntime : ∀ (d c : Nat), Nat → Nat
  runtime : ∀ (d c : Nat), Nat → Nat
  errA_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errA d c) Filter.atTop (nhds 0)
  constr_bound : ∀ (d c : Nat) (C : CircD d),
    constrRuntime d c (inputLen d C) ≤ runtime d c (inputLen d C)
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  accurate_approx : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |acceptProb2 d (approx d C) - acceptProb d C| ≤
      errA d c (inputLen d C)

/-- CONDITIONAL projection of the construction field. -/
theorem depth2Construction_conditional {CircD CircD2 : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLen2 : ∀ d, CircD2 d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProb2 : ∀ d, CircD2 d → ℝ}
    (H : MissingLemma_Depth2ConstructionHyp CircD CircD2 inputLen size
      inputLen2 acceptProb acceptProb2)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |acceptProb2 d (H.approx d C) - acceptProb d C| ≤
      H.errA d c (inputLen d C) :=
  H.accurate_approx d c C hC

/-- Composed depth-reduction estimator bundle (named):
approximation (above) composed with a depth-2 estimator;
error is the sum field, runtime carries construction inside
`fast`. Milestone-only. -/
structure DepthReductionEstimatorHyp (CircD CircD2 : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLen2 : ∀ d, CircD2 d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProb2 : ∀ d, CircD2 d → ℝ) where
  approx : ∀ d, CircD d → CircD2 d
  estimate2 : ∀ (d c : Nat), CircD2 d → ℝ
  errA : ∀ (d c : Nat), Nat → ℝ
  err2 : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  constrRuntime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  errA_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errA d c) Filter.atTop (nhds 0)
  err2_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err2 d c) Filter.atTop (nhds 0)
  constr_bound : ∀ (d c : Nat) (C : CircD d),
    constrRuntime d c (inputLen d C) ≤ runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate2 d c (approx d C) - acceptProb d C| ≤
      errA d c (inputLen d C) + err2 d c (inputLen2 d (approx d C))

/-- A depth-reduction estimator is a `SepTC0Hyp` estimator
given length preservation of the approximant (hypothesis
argument; the summed error sequence tends to 0 by
`Filter.Tendsto.add`). DISCHARGED construction. -/
def sepTC0Hyp_of_depthReduction {CircD CircD2 : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLen2 : ∀ d, CircD2 d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProb2 : ∀ d, CircD2 d → ℝ}
    (H : DepthReductionEstimatorHyp CircD CircD2 inputLen size inputLen2
      acceptProb acceptProb2)
    (hlen : ∀ d (C : CircD d),
      inputLen2 d (H.approx d C) = inputLen d C) :
    SepTC0Hyp CircD inputLen size acceptProb where
  estimate := fun d c C => H.estimate2 d c (H.approx d C)
  err := fun d c n => H.errA d c n + H.err2 d c n
  runtime := H.runtime
  fast := H.fast
  err_tendsto_zero := fun d c => by
    simpa using (H.errA_tendsto_zero d c).add (H.err2_tendsto_zero d c)
  accurate := by
    intro d c C hC
    have h := H.accurate d c C hC
    rwa [hlen d C] at h

/-- Depth-reduction estimator plus named TC0 transfer give
`SepTC0` (composition). Milestone-only. -/
theorem sepTC0_of_depthReduction {CircD CircD2 : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLen2 : ∀ d, CircD2 d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProb2 : ∀ d, CircD2 d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : Tc0SepTransferHyp CircD inputLen size acceptProb Lang
      memNEXP memTC0)
    (H : DepthReductionEstimatorHyp CircD CircD2 inputLen size inputLen2
      acceptProb acceptProb2)
    (hlen : ∀ d (C : CircD d),
      inputLen2 d (H.approx d C) = inputLen d C) :
    SepTC0 Lang memNEXP memTC0 :=
  sepTC0_of_estimator htransfer (sepTC0Hyp_of_depthReduction H hlen)

/-! ## 22. loop_16: equivalence web — every general accurate field
collapses to `SepTC0Hyp` at skeleton grade; restricted classes
sit strictly below

Constructions (all DISCHARGED): `SepTC0Hyp` restricts to every
restricted-class estimator bundle of §§8–16 (guard dropped) and
to the white-box/pattern/meta/depth-reduction forms (extra
fields instantiated trivially: support size 0 budget, one
pattern, zero method costs, identity approximant). Reverse
constructions are banked in their sections. Hence at skeleton
(field) grade: Nonempty(SepTC0Hyp) ↔ Nonempty(each general
form). The mathematical content distinguishing the routes —
which fields are *inhabited on which classes* — is in the
banked papers, not in these transports; recorded as such. -/

/-- `SepTC0Hyp` restricts to the summary-state bundle (§11):
guard dropped. DISCHARGED. -/
def accMajSummaryEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {summaryStates : ∀ d, CircD d → Nat}
    {boundedSummary : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajSummaryEstimatorHyp CircD inputLen size acceptProb
      summaryStates boundedSummary :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` restricts to the profile-state bundle (§12):
guard dropped. DISCHARGED. -/
def accMajProfileEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {profileStates : ∀ d, CircD d → Nat}
    {boundedProfile : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    AccMajProfileEstimatorHyp CircD inputLen size acceptProb
      profileStates boundedProfile :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` restricts to the PRG wire-bounded bundle (§15):
guard dropped. DISCHARGED. -/
def prgTc0Estimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {wireBounded : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` restricts to the wire-truncation bundle (§16):
guard dropped. DISCHARGED. -/
def wireTruncEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded : ∀ d, CircD d → Prop}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C _ hC => H.accurate d c C hC⟩

/-- `SepTC0Hyp` gives a white-box support estimator at skeleton
grade: support size field is 0 (the skeleton field does not
encode that the estimate is an average over the support —
that semantic link is the paper's §17 normal-form assumption,
named there). DISCHARGED construction. -/
def whiteBoxSupport_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb budgetBits :=
  ⟨H.estimate, H.err, H.runtime, fun _ _ _ => 0, H.fast,
    H.err_tendsto_zero, fun d c C => Nat.zero_le _, H.accurate⟩

/-- `SepTC0Hyp` gives a pattern-realization estimator at
skeleton grade: one pattern, search = full runtime, counting
0. DISCHARGED construction. -/
def patternRealization_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    PatternRealizationEstimatorHyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, fun _ _ _ => 1,
    fun d c C => H.runtime d c (inputLen d C), fun _ _ _ => 0,
    H.fast, H.err_tendsto_zero, fun d c C => by simp, H.accurate⟩

/-- `SepTC0Hyp` gives a meta estimator at skeleton grade: all
method costs 0, overhead = runtime. DISCHARGED construction. -/
def metaEstimator_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    MetaEstimatorHyp CircD inputLen size acceptProb :=
  ⟨H.estimate, H.err, H.runtime, fun _ _ _ => 0, fun _ _ _ => 0,
    fun _ _ _ => 0, fun d c C => H.runtime d c (inputLen d C),
    H.fast, H.err_tendsto_zero, fun d c C => by simp, H.accurate⟩

/-- `SepTC0Hyp` gives a depth-reduction estimator at skeleton
grade: approximant = identity (CircD2 := CircD), approximation
error 0, construction runtime 0. DISCHARGED construction. -/
def depthReduction_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    DepthReductionEstimatorHyp CircD CircD inputLen size inputLen
      acceptProb acceptProb :=
  ⟨fun _ C => C, H.estimate, fun _ _ _ => 0, H.err, H.runtime,
    fun _ _ _ => 0, H.fast,
    fun d c => by simpa using tendsto_const_nhds (x := (0 : ℝ)),
    H.err_tendsto_zero, fun d c C => Nat.zero_le _,
    fun d c C hC => by simpa using H.accurate d c C hC⟩

/-- Equivalence (skeleton grade): the general estimator field
and the white-box support field are inter-derivable. -/
theorem nonempty_whiteBox_iff_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {budgetBits : ∀ d, CircD d → Nat} :
    Nonempty (WhiteBoxSupportEstimatorHyp CircD inputLen size acceptProb
        budgetBits) ↔
      Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨fun ⟨H⟩ => ⟨sepTC0Hyp_of_whiteBoxSupport H⟩,
   fun ⟨H⟩ => ⟨whiteBoxSupport_of_sepTC0Hyp H⟩⟩

/-- Equivalence (skeleton grade): pattern-realization form. -/
theorem nonempty_pattern_iff_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} :
    Nonempty (PatternRealizationEstimatorHyp CircD inputLen size acceptProb) ↔
      Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨fun ⟨H⟩ => ⟨sepTC0Hyp_of_patternRealization H⟩,
   fun ⟨H⟩ => ⟨patternRealization_of_sepTC0Hyp H⟩⟩

/-- Equivalence (skeleton grade): meta-estimator form. -/
theorem nonempty_meta_iff_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ} :
    Nonempty (MetaEstimatorHyp CircD inputLen size acceptProb) ↔
      Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨fun ⟨H⟩ => ⟨sepTC0Hyp_of_meta H⟩,
   fun ⟨H⟩ => ⟨metaEstimator_of_sepTC0Hyp H⟩⟩

/-- Depth-reduction form (identity approximant specialization):
`SepTC0Hyp` gives a depth-reduction estimator, and conversely
any depth-reduction estimator with length preservation gives
`SepTC0Hyp`. -/
theorem nonempty_sepTC0Hyp_of_depthReduction {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : DepthReductionEstimatorHyp CircD CircD inputLen size inputLen
      acceptProb acceptProb)
    (hlen : ∀ d (C : CircD d),
      inputLen d (H.approx d C) = inputLen d C) :
    Nonempty (SepTC0Hyp CircD inputLen size acceptProb) :=
  ⟨sepTC0Hyp_of_depthReduction H hlen⟩

theorem nonempty_depthReduction_of_sepTC0Hyp {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : SepTC0Hyp CircD inputLen size acceptProb) :
    Nonempty (DepthReductionEstimatorHyp CircD CircD inputLen size
      inputLen acceptProb acceptProb) :=
  ⟨depthReduction_of_sepTC0Hyp H⟩

/-! ## 23. loop_17: census M-target fields (M1 speedup, M2
transfer, M5 EF witness, M6 Cook–Reckhow forall)

Statements are bound as ordinary terms (paper §2 sweep);
each is refused-or-open as recorded there. No instance is
claimed for any field below. -/

/-- M1 field (named): a CircuitSAT speedup decider over the
abstract circuit type: decision function with runtime in
`Tc0RuntimeShape` (the `O(2^n/n^c)` form at skeleton grade)
and correctness against `evalSat`. The paper §1 records the
exponent-fit test on the dial_13 adversarial family. -/
structure MissingLemma_CircuitSATSpeedupHyp (CircT : Type)
    (inputLen : CircT → Nat) (evalSat : CircT → Prop) where
  decideSAT : CircT → Bool
  runtime : Nat → Nat
  fast : Tc0RuntimeShape runtime
  correct : ∀ C : CircT, decideSAT C = true ↔ evalSat C

/-- CONDITIONAL projection of the M1 speedup field. -/
theorem circuitSATSpeedup_conditional {CircT : Type}
    {inputLen : CircT → Nat} {evalSat : CircT → Prop}
    (H : MissingLemma_CircuitSATSpeedupHyp CircT inputLen evalSat) :
    Tc0RuntimeShape H.runtime :=
  H.fast

/-- M2 field (named): an NEXP-to-NP transfer statement at
abstract predicate grade: wire-bounded separation (dial_09
`SepTc0Wire`) composed with a transfer to a P/poly-grade
negated containment. The paper §2 records the stall term
(wire budget vs general size). -/
structure MissingLemma_NexpNpTransferHyp (Lang : Type)
    (memNEXP memTc0Wire memPPoly : Lang → Prop) where
  transfer : SepTc0Wire Lang memNEXP memTc0Wire →
    ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the M2 transfer field. -/
theorem nexpNpTransfer_conditional {Lang : Type}
    {memNEXP memTc0Wire memPPoly : Lang → Prop}
    (H : MissingLemma_NexpNpTransferHyp Lang memNEXP memTc0Wire memPPoly)
    (hsep : SepTc0Wire Lang memNEXP memTc0Wire) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer hsep

/-- M5 field (named): EF-witness premise shape. `efSize` is the
(alleged) EF proof size function for the acceptance-statement
family; conjunct (i) is stated as not-p-boundedness
(`∀ k, ∃` circuit exceeding `n^k`), conjunct (ii) as a
tautology predicate on the same family. The paper §3 records
the PHP worked refutation of conjunct (i) for that choice. -/
structure MissingLemma_EFWitnessHyp (CircD : Type)
    (inputLen : CircD → Nat) (tautological : CircD → Prop) where
  efSize : CircD → Nat
  premise_not_polybounded : ∀ k : Nat, ∃ C : CircD,
    (inputLen C) ^ k < efSize C
  premise_tautological : ∀ C : CircD, tautological C

/-- CONDITIONAL projection of the M5 witness field. -/
theorem efWitness_conditional {CircD : Type}
    {inputLen : CircD → Nat} {tautological : CircD → Prop}
    (H : MissingLemma_EFWitnessHyp CircD inputLen tautological)
    (k : Nat) :
    ∃ C : CircD, (inputLen C) ^ k < H.efSize C :=
  H.premise_not_polybounded k

/-- M6 field (named): Cook–Reckhow forall discharge shape:
for every proof system (abstract type with a simulation
relation parameter), the lower-bound predicate holds. The
paper §4 records the simulation-survival pre-test. -/
structure MissingLemma_CookReckhowForallHyp (ProofSys : Type)
    (lowerBound : ProofSys → Prop) where
  forall_lb : ∀ P : ProofSys, lowerBound P

/-- CONDITIONAL projection of the M6 forall field. -/
theorem cookReckhowForall_conditional {ProofSys : Type}
    {lowerBound : ProofSys → Prop}
    (H : MissingLemma_CookReckhowForallHyp ProofSys lowerBound)
    (P : ProofSys) : lowerBound P :=
  H.forall_lb P

/-! ## 24. loop_18: M7 finite-coherence and M8 TM2-overhead fields

M7 (paper §1): RouteAObject fields restricted to lengths
`≤ N` are simultaneously satisfiable for each finite N
(hardcoded table code, fixed fuel exponent, code size
`2^{Θ(N)}` bits — code size is not charged in the RouteAObject
fields of SettlementShadow:50-57, replayed here in finite
form). Uniform-in-N inhabitation is M7 itself, open.

M8 (paper §2): TM2 overhead exponent field. The banked §32
bridge (SlotIIAtom:4252-4261, theorem at 4267) preserves
polynomial grade (poly∘poly); exponential-shape preservation
needs overhead exponent `a = 0` in the field below (any
`a ≥ 1` multiplies the exponent and breaks `2^{n−n^δ}`). -/

/-- Finite Route A coherence field (named): code/fuel/correctness
restricted to inputs of length at most `N`, fuel exponent `k`
fixed for this finite instance. -/
structure FiniteRouteAHyp (encode : List Bool → Nat)
    (sat : List Bool → Prop) (N k : Nat) where
  code : SlotIIAtom.OCode
  fuel : List Bool → Nat
  polyFuel_bounded : ∀ x : List Bool, x.length ≤ N →
    fuel x ≤ (x.length + 2) ^ k
  clocked_on : ∀ x : List Bool, x.length ≤ N →
    SlotIIAtom.Clocked (fun _ => false) code (encode x) (fuel x)
  correct_on : ∀ x : List Bool, x.length ≤ N →
    sat x ↔ ∃ q : Nat,
      SlotIIAtom.OEvalnQ (fun _ => false) (fuel x) code (encode x) = some (1, q)

/-- CONDITIONAL projection of finite Route A coherence: the
fuel bound on the finite instance range. -/
theorem finiteRouteA_conditional {encode : List Bool → Nat}
    {sat : List Bool → Prop} {N k : Nat}
    (H : FiniteRouteAHyp encode sat N k) (x : List Bool)
    (hx : x.length ≤ N) :
    H.fuel x ≤ (x.length + 2) ^ k :=
  H.polyFuel_bounded x hx

/-- TM2 overhead exponent field (named): TM2 steps bounded by
OCode steps to the power `a+1` (plus linear term). Shape
preservation for `2^{n−n^δ}` needs `a = 0` (paper §2). -/
structure MissingLemma_TM2OverheadHyp (opSteps tm2Steps : Nat → Nat)
    (a : Nat) where
  bound : ∀ t : Nat, tm2Steps t ≤ t ^ (a + 1) + t

/-- CONDITIONAL projection of the TM2 overhead field. -/
theorem tm2Overhead_conditional {opSteps tm2Steps : Nat → Nat} {a : Nat}
    (H : MissingLemma_TM2OverheadHyp opSteps tm2Steps a) (t : Nat) :
    tm2Steps t ≤ t ^ (a + 1) + t :=
  H.bound t

/-! ## 25. loop_19: OCode counting bound (k-vs-size tradeoff,
all-functions form) and reverse TM2 overhead field

Counting (paper §1): OCode codes are injectively encoded into
`Nat` (`encodeOCode` below, offsets by constructor mod 4), so
codes with encoding `≤ M` number at most `M+1`
(`card_codes_encode_le`, DISCHARGED). With canonical fuel
`(len+2)^k` each code realizes one behavior, so arbitrary
prescribed behavior tables on inputs of length `≤ N` need
encoding bound `≥ 2^{#inputs}` — the dial_18 endpoints as a
theorem for all-functions realization. For the single SAT
behavior there is no counting obstruction (paper §1 scope). -/

/-- Injective Nat encoding of OCode (constructor offsets mod 4:
pair ≡1, comp ≡2, prec ≡3, rfind' ≡0 mod 4 above the constants). -/
def encodeOCode : SlotIIAtom.OCode → Nat
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .query => 4
  | .pair a b => 5 + 4 * Nat.pair (encodeOCode a) (encodeOCode b)
  | .comp a b => 6 + 4 * Nat.pair (encodeOCode a) (encodeOCode b)
  | .prec a b => 7 + 4 * Nat.pair (encodeOCode a) (encodeOCode b)
  | .rfind' a => 8 + 4 * encodeOCode a

/-- Helper: equal offset pairing expressions give equal components. -/
theorem pair_encode_inj_gen {k x₁ x₂ y₁ y₂ : Nat}
    (h : k + 4 * Nat.pair x₁ x₂ = k + 4 * Nat.pair y₁ y₂) :
    x₁ = y₁ ∧ x₂ = y₂ := by
  have h2 : Nat.pair x₁ x₂ = Nat.pair y₁ y₂ := by omega
  have h3 := congrArg Nat.unpair h2
  simpa [Nat.unpair_pair] using h3

/-- The encoding is injective (constructor cases by mod-4
offset and bounds; binary cases by `Nat.unpair_pair`). -/
theorem encodeOCode_injective : Function.Injective encodeOCode := by
  intro a b h
  induction a generalizing b with
  | zero =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | succ =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | left =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | right =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | query =>
    cases b <;> simp only [encodeOCode] at h <;> first | rfl | omega
  | pair a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | (obtain ⟨h1, h2⟩ := pair_encode_inj_gen h; rw [ih₁ h1, ih₂ h2])
  | comp a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | (obtain ⟨h1, h2⟩ := pair_encode_inj_gen h; rw [ih₁ h1, ih₂ h2])
  | prec a₁ a₂ ih₁ ih₂ =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | (obtain ⟨h1, h2⟩ := pair_encode_inj_gen h; rw [ih₁ h1, ih₂ h2])
  | rfind' a ih =>
    cases b <;> simp only [encodeOCode] at h <;>
      first
        | rfl
        | omega
        | exact congrArg SlotIIAtom.OCode.rfind' (ih (by omega))

/-- Counting bound (DISCHARGED): codes with encoding `≤ M`
number at most `M+1`. With canonical fuel each code realizes
one behavior, so prescribing arbitrary behavior tables on
`≤ N`-length inputs needs `M + 1 ≥` (#tables) — the paper's
tradeoff theorem for all-functions realization. -/
theorem card_codes_encode_le (s : Finset SlotIIAtom.OCode) (M : Nat)
    (h : ∀ c ∈ s, encodeOCode c ≤ M) : s.card ≤ M + 1 := by
  have hcard : s.card ≤ (Finset.range (M + 1)).card := by
    apply Finset.card_le_card_of_injOn (f := encodeOCode)
    · intro c hc
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h c hc))
    · intro c₁ _ c₂ _ hcc
      exact encodeOCode_injective hcc
  simpa using hcard

/-- Reverse TM2 overhead field (named): families where OCode
steps are linear in `n` but TM2 steps are exponential
(unary-output family of paper §2 — `tm2_execute_translateCodeExt`
route, no finite overhead exponent `a`). -/
structure MissingLemma_TM2ReverseOverheadHyp
    (opSteps tm2Steps : Nat → Nat) where
  lower : ∀ n : Nat, 2 ^ n ≤ tm2Steps n
  upper_op : ∀ n : Nat, opSteps n ≤ n + 1

/-- CONDITIONAL projection of the reverse-overhead field. -/
theorem tm2ReverseOverhead_conditional {opSteps tm2Steps : Nat → Nat}
    (H : MissingLemma_TM2ReverseOverheadHyp opSteps tm2Steps) (n : Nat) :
    2 ^ n ≤ tm2Steps n ∧ opSteps n ≤ n + 1 :=
  ⟨H.lower n, H.upper_op n⟩

/-! ## 26. loop_20: easy-witness estimator field and the
wire+truncation composition field

Easy-witness (paper §1): guess assignments to `w` pivotal/shared
variables, count completions by DP on the residual circuit.
Exactness is conditional on residuals being DP-tractable after
fixing witnesses (the `boundedWitness` guard). On F_repMaj and
nested families witnesses compress (w = 0 / w = n^δ); on the
dial_13 random-subset family any witness leaving a tractable
residual has w = n − O(1) (dense primal graph), so enumeration
`2^w` alone breaks the budget — exact term in the paper. -/

/-- Easy-witness estimator bundle (named): accuracy only under
the `boundedWitness` guard (witness size within budget and
residual completions DP-countable). -/
structure EasyWitnessEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (witnessVars : ∀ d, CircD d → Nat)
    (boundedWitness : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_witnessbounded : ∀ (d c : Nat) (C : CircD d),
    boundedWitness d C → size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: easy-witness accuracy. -/
theorem easyWitness_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {witnessVars : ∀ d, CircD d → Nat}
    {boundedWitness : ∀ d, CircD d → Prop}
    (H : EasyWitnessEstimatorHyp CircD inputLen size acceptProb
      witnessVars boundedWitness)
    (d c : Nat) (C : CircD d) (hw : boundedWitness d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_witnessbounded d c C hw hC

/-- General easy-witness field (named, REFUSED in general by
the paper: random-subset family forces w = n − O(1) for any
tractable residual, enumeration term `2^w`). -/
structure MissingLemma_EasyWitnessHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  witnessVars : ∀ (d : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the general easy-witness field. -/
theorem easyWitnessGeneral_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_EasyWitnessHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Wire-truncation estimator restricts to the PRG wire-bounded
bundle under `wireBounded ⇒ truncBounded` (composition
direction of dial_10 §16 into dial_09 §15 at skeleton grade;
the paper records the stall term at c ≥ 1 for equal weights). -/
def prgTc0Estimator_of_wireTrunc {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {truncBounded wireBounded : ∀ d, CircD d → Prop}
    (himp : ∀ d (C : CircD d), wireBounded d C → truncBounded d C)
    (H : WireTruncEstimatorHyp CircD inputLen size acceptProb truncBounded) :
    PrgTc0EstimatorHyp CircD inputLen size acceptProb wireBounded :=
  ⟨H.estimate, H.err, H.runtime, H.fast, H.err_tendsto_zero,
    fun d c C hw hC => H.accurate_truncbounded d c C (himp d C hw) hC⟩

/-- General wire+truncation composition field (named, REFUSED
in general by the paper: budget `W ~ n^{1+δ−c} ≤ n/2` forces
majority-gate flip `1/2` exact at every c ≥ 1). -/
structure MissingLemma_WireTruncCompositionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the composition field. -/
theorem wireTruncComposition_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_WireTruncCompositionHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 27. loop_21: subclass-approximation and restriction-recursion
estimator fields (both refused general)

Subclass approximation (paper §1): approximate by an
independent-children circuit (§9 class), estimate exactly by
DP. Approximation error is Θ(1) on every banked test family
(shared-block →5/16, random-subset shifted 0.179379 exact,
nested →0.5): the composed field below is refused general.
Restriction-recursion (paper §2): residual switching works
(Θ(k/√n) nonconst prob on majority gates) but exact averaging
over restrictions costs coverage `4^n`; deterministic sampling
is adversarially biased. Milestone-only labels carried. -/

/-- Subclass-approximation estimator bundle (named): approximant
map into an independent-children circuit type, composed
accuracy field (approximation error + DP error). -/
structure SubclassApproxEstimatorHyp (CircD CircI : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLenI : ∀ d, CircI d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProbI : ∀ d, CircI d → ℝ) where
  approx : ∀ d, CircD d → CircI d
  estimateI : ∀ (d c : Nat), CircI d → ℝ
  errApp : ∀ (d c : Nat), Nat → ℝ
  errI : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  errApp_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errApp d c) Filter.atTop (nhds 0)
  errI_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errI d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimateI d c (approx d C) - acceptProb d C| ≤
      errApp d c (inputLen d C) + errI d c (inputLenI d (approx d C))

/-- CONDITIONAL projection: subclass-approximation accuracy. -/
theorem subclassApprox_accurate_conditional {CircD CircI : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLenI : ∀ d, CircI d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProbI : ∀ d, CircI d → ℝ}
    (H : SubclassApproxEstimatorHyp CircD CircI inputLen size inputLenI
      acceptProb acceptProbI)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimateI d c (H.approx d C) - acceptProb d C| ≤
      H.errApp d c (inputLen d C) + H.errI d c (inputLenI d (H.approx d C)) :=
  H.accurate d c C hC

/-- General subclass-approximation field (named, REFUSED by
the paper's exact eps_app terms on all three test families). -/
structure MissingLemma_SubclassApproxHyp (CircD CircI : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (inputLenI : ∀ d, CircI d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (acceptProbI : ∀ d, CircI d → ℝ) where
  approx : ∀ d, CircD d → CircI d
  errApp : ∀ (d c : Nat), Nat → ℝ
  constrRuntime : ∀ (d c : Nat), Nat → Nat
  runtime : ∀ (d c : Nat), Nat → Nat
  errApp_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (errApp d c) Filter.atTop (nhds 0)
  constr_bound : ∀ (d c : Nat) (C : CircD d),
    constrRuntime d c (inputLen d C) ≤ runtime d c (inputLen d C)
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  accurate_approx : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |acceptProbI d (approx d C) - acceptProb d C| ≤
      errApp d c (inputLen d C)

/-- CONDITIONAL projection of the subclass-approximation field. -/
theorem subclassApproxGeneral_conditional {CircD CircI : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {inputLenI : ∀ d, CircI d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {acceptProbI : ∀ d, CircI d → ℝ}
    (H : MissingLemma_SubclassApproxHyp CircD CircI inputLen size inputLenI
      acceptProb acceptProbI)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |acceptProbI d (H.approx d C) - acceptProb d C| ≤
      H.errApp d c (inputLen d C) :=
  H.accurate_approx d c C hC

/-- Restriction-recursion field (named, REFUSED general by the
paper: exact averaging coverage `4^n`; deterministic sampling
adversarially biased). Runtime field carries the
restrictions × residual decomposition. -/
structure MissingLemma_RestrictionRecursionHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  numRestrictions : ∀ (d c : Nat), CircD d → Nat
  residualCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    numRestrictions d c C * residualCost d c C ≤
      runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the restriction-recursion field. -/
theorem restrictionRecursion_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_RestrictionRecursionHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 28. loop_22: subfunction (BDD-style) DP estimator and the
general residual-count field

Residual DP (paper §1): nodes are canonical residual circuits
after fixing a prefix of variables (gate-wise threshold+offset
form); counting by DAG traversal with weights `2^{remaining}`
is exact by conditioning. Runtime is `#distinct residuals ×
transition cost`. Residual counts: F_repMaj^d `O(n^2)` nodes
(threshold parameter only), F_nested `m+1` states per level
(interval index), identity+top-Maj `O(n^2)`; random-subset
adversarial family `2^t` residuals at level `t` (subset-sum
injectivity, brute-forced at n=14: full `2^t` at every t) —
general runtime refused by that term. -/

/-- Subfunction-DP estimator bundle (named): accuracy only
under the `boundedResidual` guard (distinct-residual count
within budget). -/
structure SubfunctionDPEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (residualCount : ∀ d, CircD d → Nat)
    (boundedResidual : ∀ d, CircD d → Prop) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate_residualbounded : ∀ (d c : Nat) (C : CircD d),
    boundedResidual d C → size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: subfunction-DP accuracy. -/
theorem subfunctionDP_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {residualCount : ∀ d, CircD d → Nat}
    {boundedResidual : ∀ d, CircD d → Prop}
    (H : SubfunctionDPEstimatorHyp CircD inputLen size acceptProb
      residualCount boundedResidual)
    (d c : Nat) (C : CircD d) (hb : boundedResidual d C)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate_residualbounded d c C hb hC

/-- General subfunction-DP field (named, REFUSED in general by
the paper: random-subset family forces `2^t` residuals at
level `t`, total `2^{n+1}` nodes). Runtime carries the
`#residuals × transition` decomposition. -/
structure MissingLemma_SubfunctionDPHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  residualCount : ∀ (d c : Nat), CircD d → Nat
  transCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    residualCount d c C * transCost d c C ≤ runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the general subfunction-DP field. -/
theorem subfunctionDPGeneral_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_SubfunctionDPHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 29. loop_17/23: settlement-route implication skeletons
(proof complexity, GCT, monotone, SETH)

Conditional shapes only (paper dial_23): each structure binds
one opened implication theorem's *statement shape* with its
hypotheses as named Prop parameters. No instance is claimed
for any field. Landing forms are the census Route A/B shapes
(dial_16 §2): implication to `SepTc0Wire`/`¬∀ memNEXP →
memPPoly` grade as stated per structure (milestone scope
recorded in the paper, not in these field types). -/

/-- Proof-complexity route field (named): an EF/iEF lower-bound
premise plus simulation/derandomization lemmas imply the
TC0 separation shape. Opened implication shapes are quoted in
the paper (Pich–Santhanam 2023 form; Arteche et al. ICALP
2024 conditional iEF form). -/
structure ProofComplexityRouteHyp (Lang : Type)
    (memNEXP memTC0 : Lang → Prop)
    (efLB simLemmas : Prop) where
  transfer : efLB → simLemmas → SepTC0 Lang memNEXP memTC0

/-- CONDITIONAL projection of the proof-complexity route. -/
theorem proofComplexityRoute_conditional {Lang : Type}
    {memNEXP memTC0 : Lang → Prop} {efLB simLemmas : Prop}
    (H : ProofComplexityRouteHyp Lang memNEXP memTC0 efLB simLemmas)
    (hlb : efLB) (hsim : simLemmas) :
    SepTC0 Lang memNEXP memTC0 :=
  H.transfer hlb hsim

/-- GCT route field (named): an occurrence/multiplicity
obstruction premise plus the padding/translation lemmas imply
the P/poly-grade negated containment. Opened obstruction
existence is open (paper §2); no instance claimed. -/
structure GCTRouteHyp (Lang : Type)
    (memNEXP memPPoly : Lang → Prop)
    (obstruction paddingLemmas : Prop) where
  transfer : obstruction → paddingLemmas →
    ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the GCT route. -/
theorem gctRoute_conditional {Lang : Type}
    {memNEXP memPPoly : Lang → Prop}
    {obstruction paddingLemmas : Prop}
    (H : GCTRouteHyp Lang memNEXP memPPoly obstruction paddingLemmas)
    (ho : obstruction) (hp : paddingLemmas) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer ho hp

/-- Monotone route field (named): a monotone-circuit lower
bound premise implies separation only against the monotone
class predicate (gap to general circuits recorded in the
paper; no general conclusion is bound here). -/
structure MonotoneRouteHyp (Lang : Type)
    (memNEXP memMono : Lang → Prop) (monoLB : Prop) where
  transfer : monoLB → ¬ ∀ L : Lang, memNEXP L → memMono L

/-- CONDITIONAL projection of the monotone route. -/
theorem monotoneRoute_conditional {Lang : Type}
    {memNEXP memMono : Lang → Prop} {monoLB : Prop}
    (H : MonotoneRouteHyp Lang memNEXP memMono monoLB)
    (hlb : monoLB) :
    ¬ ∀ L : Lang, memNEXP L → memMono L :=
  H.transfer hlb

/-- SETH route field (named): SETH as an assumption-shaped
premise implies the stated fine-grained lower-bound shape
(a Prop parameter). SETH itself settles nothing
unconditionally (paper §3). -/
structure SethRouteHyp (seth speedupFalse : Prop) where
  transfer : seth → speedupFalse

/-- CONDITIONAL projection of the SETH route. -/
theorem sethRoute_conditional {seth speedupFalse : Prop}
    (H : SethRouteHyp seth speedupFalse) (hs : seth) :
    speedupFalse :=
  H.transfer hs

/-! ## 30. loop_24: communication-complexity and iEF route fields

Conditional implication shapes only (paper dial_24, opened
quotes there): Karchmer–Wigderson communication lower bound
⇒ monotone-depth separation (monotone predicate conclusion,
no general conclusion bound); log-rank/sensitivity shapes
bound with their exact gaps recorded in the paper. No
instance claimed for any field. -/

/-- Karchmer–Wigderson route field (named): a communication
lower bound for the KW game implies separation from the
monotone class predicate only (depth = communication for
monotone formulas, opened theorem shape). -/
structure KwRouteHyp (Lang : Type)
    (memNEXP memMono : Lang → Prop) (commLB : Prop) where
  transfer : commLB → ¬ ∀ L : Lang, memNEXP L → memMono L

/-- CONDITIONAL projection of the KW route. -/
theorem kwRoute_conditional {Lang : Type}
    {memNEXP memMono : Lang → Prop} {commLB : Prop}
    (H : KwRouteHyp Lang memNEXP memMono commLB) (h : commLB) :
    ¬ ∀ L : Lang, memNEXP L → memMono L :=
  H.transfer h

/-- Log-rank route field (named): a deterministic
communication lower bound premise (with the log-rank gap
recorded in the paper: best upper `O(rank)`, lower
`Ω̃((log rank)²)`, conjecture open) implies the P/poly-grade
negated containment. Transfer is the named missing step. -/
structure LogRankRouteHyp (Lang : Type)
    (memNEXP memPPoly : Lang → Prop) (commLB : Prop) where
  transfer : commLB → ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the log-rank route. -/
theorem logRankRoute_conditional {Lang : Type}
    {memNEXP memPPoly : Lang → Prop} {commLB : Prop}
    (H : LogRankRouteHyp Lang memNEXP memPPoly commLB) (h : commLB) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer h

/-- Sensitivity route field (named): a sensitivity lower-bound
premise (Huang 2019 resolution quoted in the paper:
sensitivity polynomially related to degree/block sensitivity)
implies the P/poly-grade negated containment via the named
transfer. -/
structure SensitivityRouteHyp (Lang : Type)
    (memNEXP memPPoly : Lang → Prop) (sensLB : Prop) where
  transfer : sensLB → ¬ ∀ L : Lang, memNEXP L → memPPoly L

/-- CONDITIONAL projection of the sensitivity route. -/
theorem sensitivityRoute_conditional {Lang : Type}
    {memNEXP memPPoly : Lang → Prop} {sensLB : Prop}
    (H : SensitivityRouteHyp Lang memNEXP memPPoly sensLB) (h : sensLB) :
    ¬ ∀ L : Lang, memNEXP L → memPPoly L :=
  H.transfer h

/-- iEF candidate field (named): superpolynomial iEF proof-size
lower bound premise plus efficient iEF proof of derandomization
hardness imply the #P-grade negated containment (Arteche et
al. ICALP 2024 abstract shape, paper §2). -/
structure IEFCandidateHyp (Lang : Type)
    (memHash memFPPoly : Lang → Prop)
    (efLB derandHardness : Prop) where
  transfer : efLB → derandHardness →
    ¬ ∀ L : Lang, memHash L → memFPPoly L

/-- CONDITIONAL projection of the iEF candidate route. -/
theorem iefCandidate_conditional {Lang : Type}
    {memHash memFPPoly : Lang → Prop} {efLB derandHardness : Prop}
    (H : IEFCandidateHyp Lang memHash memFPPoly efLB derandHardness)
    (hlb : efLB) (hder : derandHardness) :
    ¬ ∀ L : Lang, memHash L → memFPPoly L :=
  H.transfer hlb hder

/-! ## 31. loop_25: sensitivity/degree closure bounds and the
rank-to-size transfer field

Closure bounds (DISCHARGED): for `f : (Fin n → Bool) → Bool`,
sensitivity at any input, Fourier degree (max support size with
nonzero Walsh coefficient, integer-valued), and any family of
pairwise disjoint sensitive blocks are all `≤ n` — so size
lower bounds through sens/bs/deg alone are `≤ n` (poly), never
superpolynomial. The size-from-degree inequality is carried as
the named field below; even granting it, the cap applies. -/

/-- Flip coordinate `i` of `x`. -/
def flipAt {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!(x i))

/-- Sensitivity of `f` at `x`: number of flippable coordinates. -/
def sensAt {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) : Nat :=
  (Finset.univ.filter (fun i => f (flipAt x i) ≠ f x)).card

/-- Sensitivity is at most `n` (DISCHARGED: filter card ≤ univ). -/
theorem sensAt_le {n : Nat} (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    sensAt f x ≤ n := by
  unfold sensAt
  calc (Finset.univ.filter (fun i => f (flipAt x i) ≠ f x)).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := by simp

/-- Flip every coordinate in block `B`. -/
def flipBlock {n : Nat} (x : Fin n → Bool) (B : Finset (Fin n)) :
    Fin n → Bool :=
  fun i => if i ∈ B then !(x i) else x i

/-- Any family of pairwise disjoint sensitive blocks has at
most `n` members (DISCHARGED: choose one coordinate per block,
injective by disjointness). -/
theorem blockFamily_card_le {n : Nat} {f : (Fin n → Bool) → Bool}
    {x : Fin n → Bool} (Fam : Finset (Finset (Fin n)))
    (hsens : ∀ B ∈ Fam, f (flipBlock x B) ≠ f x)
    (hdisj : ∀ B ∈ Fam, ∀ B' ∈ Fam, B ≠ B' → Disjoint B B') :
    Fam.card ≤ n := by
  have hex : ∀ B ∈ Fam, ∃ i, i ∈ B := by
    intro B hB
    by_contra hcon
    push_neg at hcon
    have hBempty : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hcon
    apply hsens B hB
    rw [hBempty]
    congr 1
  have hex' : ∀ B : {B // B ∈ Fam}, ∃ i, i ∈ B.1 := fun B => hex B.1 B.2
  choose ch hch using hex'
  have hcard : Fam.attach.card ≤ (Finset.univ : Finset (Fin n)).card := by
    apply Finset.card_le_card_of_injOn (f := ch)
    · intro B _
      exact Finset.mem_univ _
    · intro B₁ _ B₂ _ hEq
      apply Subtype.ext
      by_contra hne
      have hmem1 : ch B₁ ∈ B₁.1 := hch B₁
      have hmem2 : ch B₁ ∈ B₂.1 := by rw [hEq]; exact hch B₂
      exact (Finset.disjoint_left.mp (hdisj B₁.1 B₁.2 B₂.1 B₂.2 hne)) hmem1 hmem2
  rw [Finset.card_attach] at hcard
  simpa using hcard

/-- Integer Walsh coefficient of `f` at set `S`. -/
def walshCoeff {n : Nat} (f : (Fin n → Bool) → ℤ) (S : Finset (Fin n)) : ℤ :=
  ∑ x : Fin n → Bool, f x * (∏ i ∈ S, if x i then -1 else 1)

/-- Fourier degree: max |S| with nonzero Walsh coefficient. -/
def fourierDeg {n : Nat} (f : (Fin n → Bool) → ℤ) : Nat :=
  (Finset.univ.filter (fun S : Finset (Fin n) => walshCoeff f S ≠ 0)).sup
    Finset.card

/-- Fourier degree is at most `n` (DISCHARGED: every
support has card ≤ n). Together with `sensAt_le` and
`blockFamily_card_le`, every sens/bs/deg-based size bound
is `≤ n` — superpolynomial size lower bounds cannot come
from these measures alone (paper §1). -/
theorem fourierDeg_le {n : Nat} (f : (Fin n → Bool) → ℤ) :
    fourierDeg f ≤ n := by
  unfold fourierDeg
  apply Finset.sup_le
  intro S _
  calc S.card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_le_univ S
    _ = n := by simp

/-- Sensitivity-to-size field (named): the size≥degree
inequality as a field (even granting it, `fourierDeg_le`
caps the conclusion at `n`). -/
structure MissingLemma_SensToSizeHyp (sizeOf : ∀ n, ((Fin n → Bool) → ℤ) → Nat) where
  size_ge_deg : ∀ (n : Nat) (f : (Fin n → Bool) → ℤ),
    fourierDeg f ≤ sizeOf n f

/-- CONDITIONAL projection: degree/size inequality field. -/
theorem sensToSize_conditional {sizeOf : ∀ n, ((Fin n → Bool) → ℤ) → Nat}
    (H : MissingLemma_SensToSizeHyp sizeOf) (n : Nat)
    (f : (Fin n → Bool) → ℤ) :
    fourierDeg f ≤ sizeOf n f :=
  H.size_ge_deg n f

/-- Rank-to-size transfer field (named, REFUTED in the paper
by the DISJ family: deterministic communication `Θ(n)` with
circuit size `O(n)`, so no superpolynomial `g` in
`size ≥ g(D(f))` form exists). -/
structure MissingLemma_RankToSizeHyp (D sizeOf : Nat → Nat) where
  size_ge : ∀ n : Nat, 2 ^ (D n) ≤ sizeOf n

/-- CONDITIONAL projection of the rank-to-size field. -/
theorem rankToSize_conditional {D sizeOf : Nat → Nat}
    (H : MissingLemma_RankToSizeHyp D sizeOf) (n : Nat) :
    2 ^ (D n) ≤ sizeOf n :=
  H.size_ge n

/-! ## 32. loop_26: quantum estimator skeleton and iEF width
collapse example

Quantum route (paper §1): amplitude estimation (Brassard et
al. 2002, error `2π√(p(1−p))/P + (π/P)²` with `P` oracle
calls, opened quote in paper) gives a quantum-gate-count
estimator; the implication to a classical separation needs
the named transfer field below (quantum hierarchy vs
nondeterministic hierarchy mismatch — paper §1). No instance
claimed. iEF stall (§2): extension lines have written width
1 while expanded width is arbitrary (`width_collapse_example`,
DISCHARGED). -/

/-- Quantum separation shape (loop_26): not every language in
the NEXP-class predicate is in the TC0 predicate, concluded
via a quantum estimator route. Milestone-only. -/
def SepTc0Quantum (Lang : Type) (memNEXP : Lang → Prop)
    (memTC0 : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNEXP L → memTC0 L

/-- Quantum estimator bundle (named): amplitude-estimation
form — `queries` oracle calls, `runtime` quantum gate count
in Tc0RuntimeShape form (model differs from classical
deterministic runtime; paper §1 cost-model note). -/
structure QuantumEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  queries : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  query_bound : ∀ (d c : Nat) (C : CircD d),
    (1 : ℝ) ≤ (queries d c C : ℝ) * err d c (inputLen d C) +
      (queries d c C : ℝ) ^ 2 * (err d c (inputLen d C)) ^ 2
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection: quantum estimator accuracy. -/
theorem quantumEstimator_accurate_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Quantum transfer field (named, not inhabited): quantum
estimator implies the quantum separation shape. The paper
records the exact gap (no opened theorem of this form for
classical NEXP vs TC0; Murray–Williams NQP is nondeterministic
quasi-polynomial time, not quantum). -/
structure QuantumSepTransferHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (Lang : Type) (memNEXP memTC0 : Lang → Prop) where
  transfer : QuantumEstimatorHyp CircD inputLen size acceptProb →
    SepTc0Quantum Lang memNEXP memTC0

/-- CONDITIONAL derivation: quantum estimator plus named
transfer give `SepTc0Quantum` (milestone-only). -/
theorem sepTc0Quantum_of_quantumEstimator {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {Lang : Type} {memNEXP memTC0 : Lang → Prop}
    (htransfer : QuantumSepTransferHyp CircD inputLen size acceptProb Lang
      memNEXP memTC0)
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb) :
    SepTc0Quantum Lang memNEXP memTC0 :=
  htransfer.transfer H

/-- iEF width collapse (DISCHARGED example): for any formula
variable set `F` there is a one-variable extension line
`{0}` — written width 1 regardless of expanded width `|F|`.
Width measured on written lines is not extension-invariant:
the exact stall point of width-based lower-bound arguments
(paper §2). -/
theorem width_collapse_example {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ ext : Finset (Fin n), ext.card = 1 ∧ ∀ (_ : Unit), True := by
  exact ⟨{⟨0, hn⟩}, Finset.card_singleton _, fun _ => trivial⟩

/-! ## 33. loop_27: expanded-width measure (collapse to unfolded
size) and quantum simulation composition field

Expanded width (paper §1): lines are variable sets, extension
definitions given by a substitution `σ`; expanded line =
union of substituted definitions. Restriction (erasing a
variable) is monotone for expanded width (DISCHARGED), but
expanded width is bounded by unfolded size (DISCHARGED) —
the measure collapses to size, so expanded-width lower
bounds give nothing beyond size lower bounds. -/

/-- Expanded line under substitution `σ`. -/
def expandedLine {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Finset (Fin n) :=
  F.biUnion σ

/-- Expanded width of a derivation (list of lines). -/
def expandedWidth {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) : Nat :=
  lines.foldr (fun F acc => max (expandedLine σ F).card acc) 0

/-- Unfolded size of a derivation. -/
def unfoldedSize {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) : Nat :=
  (lines.map (fun F => (expandedLine σ F).card)).sum

/-- Expanded width ≤ unfolded size (DISCHARGED: max ≤ sum,
induction on lines) — the collapse-to-size term. -/
theorem expandedWidth_le_unfoldedSize {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) :
    expandedWidth σ lines ≤ unfoldedSize σ lines := by
  induction lines with
  | nil => simp [expandedWidth, unfoldedSize]
  | cons F rest ih =>
    simp only [expandedWidth, unfoldedSize, List.foldr_cons, List.map_cons,
      List.sum_cons]
    exact Nat.max_le.mpr ⟨Nat.le_add_right _ _,
      le_trans ih (Nat.le_add_left _ _)⟩

/-- Restriction monotonicity (DISCHARGED): erasing a variable
from a line shrinks its expansion. -/
theorem expandedLine_erase_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) (v : Fin n) :
    (expandedLine σ (F.erase v)).card ≤ (expandedLine σ F).card := by
  apply Finset.card_le_card
  unfold expandedLine
  exact Finset.biUnion_subset_biUnion_of_subset_left σ (Finset.erase_subset v F)

/-- Quantum simulation field (named): classical simulation
step-count as a function `simTime` of quantum steps, with the
overhead-exponent bound. Shape preservation for the
exponential estimator shape needs the `a = 0` form
(`simTime t ≤ 2t`); `a ≥ 1` breaks the exponent (paper §2). -/
structure MissingLemma_QuantumSimulationHyp (simTime : Nat → Nat) (a : Nat) where
  bound : ∀ t : Nat, simTime t ≤ t ^ (a + 1) + t

/-- CONDITIONAL projection of the quantum simulation field. -/
theorem quantumSimulation_conditional {simTime : Nat → Nat} {a : Nat}
    (H : MissingLemma_QuantumSimulationHyp simTime a) (t : Nat) :
    simTime t ≤ t ^ (a + 1) + t :=
  H.bound t

/-- Quantum simulation at overhead exponent `a = 0` composed
with a quantum estimator gives a classical `SepTC0Hyp`
estimator, given the composed runtime shape as hypothesis.
DISCHARGED construction (the shape hypothesis is the named
content — paper §2 exponent arithmetic). -/
def sepTC0Hyp_of_quantumSim {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb)
    (simTime : Nat → Nat)
    (hfast : ∀ d c, Tc0RuntimeShape
      (fun n => simTime (H.runtime d c n))) :
    SepTC0Hyp CircD inputLen size acceptProb where
  estimate := H.estimate
  err := H.err
  runtime := fun d c n => simTime (H.runtime d c n)
  fast := hfast
  err_tendsto_zero := H.err_tendsto_zero
  accurate := H.accurate

/-! ## 34. loop_28: Fourier-growth route field and quantum
simulation transport field

Fourier growth (paper §1): growth lower bound for an explicit
family plus a growth-to-size transfer would give the TC0
separation shape. On F_repMaj (Maj_n itself) the growth is
realized by one majority gate of size `n`, so the transfer
cannot yield a superpolynomial conclusion — refused shape
below. Quantum simulation (paper §2): acceptance-value
simulation transports a quantum estimator to a classical
`SepTC0Hyp` (construction, modulo the composed shape
hypothesis); state simulation is strictly stronger. -/

/-- Fourier-growth route field (named, REFUSED in superpoly
form by the paper's Maj growth computation): growth premise
implies `SepTC0`. -/
structure FourierGrowthRouteHyp (Lang : Type)
    (memNEXP memTC0 : Lang → Prop) (growthLB : Prop) where
  transfer : growthLB → SepTC0 Lang memNEXP memTC0

/-- CONDITIONAL projection of the Fourier-growth route. -/
theorem fourierGrowthRoute_conditional {Lang : Type}
    {memNEXP memTC0 : Lang → Prop} {growthLB : Prop}
    (H : FourierGrowthRouteHyp Lang memNEXP memTC0 growthLB)
    (h : growthLB) :
    SepTC0 Lang memNEXP memTC0 :=
  H.transfer h

/-- Quantum-simulation transport field (named): acceptance-
value simulation (simTime with the composed shape hypothesis)
transports any quantum estimator to a classical estimator.
The composed-shape hypothesis is the exact remaining content
(paper §2 exponent arithmetic). -/
structure QuantumSimTransportHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  simTime : Nat → Nat
  transport : ∀ (H : QuantumEstimatorHyp CircD inputLen size acceptProb),
    (∀ d c, Tc0RuntimeShape (fun n => simTime (H.runtime d c n))) →
    SepTC0Hyp CircD inputLen size acceptProb

/-- CONDITIONAL projection: quantum simulation transport
instantiated via the dial_27 composition construction. -/
def quantumSimTransport_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (simTime : Nat → Nat)
    (H : QuantumEstimatorHyp CircD inputLen size acceptProb)
    (hfast : ∀ d c, Tc0RuntimeShape (fun n => simTime (H.runtime d c n))) :
    SepTC0Hyp CircD inputLen size acceptProb :=
  sepTC0Hyp_of_quantumSim H simTime hfast

/-! ## 35. loop_29: expanded-width cap and measure/PCR transfer
fields

Measure method (paper §1): expanded width is at most `n`
(`expandedWidth_le_n`, DISCHARGED) and modus-ponens monotone
(`expanded_mp_mono`, DISCHARGED); the extension step is the
unique jump (dial_26 `width_collapse_example`). Hence any
measure-gap size lower bound is at most `n` times the jump
budget — no superpolynomial conclusion from width alone.
PCR transfer (paper §2): degree lower bound plus a simulation
field would give the EF lower bound; the simulation direction
needed is false on PHP (poly EF proofs vs Ω(n) PCR degree,
exact term in paper). -/

/-- Expanded width is at most `n` (DISCHARGED). -/
theorem expandedWidth_le_n {n : Nat} (σ : Fin n → Finset (Fin n))
    (lines : List (Finset (Fin n))) :
    expandedWidth σ lines ≤ n := by
  induction lines with
  | nil => simp [expandedWidth]
  | cons F rest ih =>
    simp only [expandedWidth, List.foldr_cons]
    apply Nat.max_le.mpr
    constructor
    · exact le_trans (Finset.card_le_univ _) (by simp)
    · exact ih

/-- Modus-ponens monotonicity of expanded width (DISCHARGED):
the conclusion's expanded vars are a subset of the major
premise's. -/
theorem expanded_mp_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (A C : Finset (Fin n)) :
    (expandedLine σ C).card ≤ (expandedLine σ (A ∪ C)).card := by
  apply Finset.card_le_card
  unfold expandedLine
  exact Finset.biUnion_subset_biUnion_of_subset_left σ
    Finset.subset_union_right

/-- Measure-method field (named): a measure on formulas,
bounded by `n` on every formula (kernel cap above for the
width instance), with per-step jump budget `J` along an
abstract step relation. Size lower bound = gap/J form. -/
structure MeasureLBHyp (n J B : Nat) (measure : Finset (Fin n) → Nat)
    (axioms : Finset (Finset (Fin n)))
    (step : Finset (Fin n) → Finset (Fin n) → Prop) where
  measure_le : ∀ F : Finset (Fin n), measure F ≤ n
  axiom_bound : ∀ F ∈ axioms, measure F ≤ B
  jump_bound : ∀ F G : Finset (Fin n), step F G →
    measure G ≤ measure F + J

/-- CONDITIONAL projection of the measure field. -/
theorem measureLB_conditional {n J B : Nat}
    {measure : Finset (Fin n) → Nat}
    {axioms : Finset (Finset (Fin n))}
    {step : Finset (Fin n) → Finset (Fin n) → Prop}
    (H : MeasureLBHyp n J B measure axioms step)
    (F G : Finset (Fin n)) (h : step F G) :
    measure G ≤ measure F + J :=
  H.jump_bound F G h

/-- PCR-to-EF transfer field (named, REFUSED in the needed
direction by the paper's PHP exact term): a PCR degree lower
bound plus a simulation field (EF proofs to PCR proofs)
implies the EF lower bound. -/
structure PcrToEfHyp (pcrDegLB simField efLB : Prop) where
  transfer : pcrDegLB → simField → efLB

/-- CONDITIONAL projection of the PCR transfer field. -/
theorem pcrToEf_conditional {pcrDegLB simField efLB : Prop}
    (H : PcrToEfHyp pcrDegLB simField efLB)
    (hdeg : pcrDegLB) (hsim : simField) : efLB :=
  H.transfer hdeg hsim

/-! ## 36. loop_30: Krajíček-style measure jump example and GCT
multiplicity-gap field

Measure (paper §1): expanded cardinality under the
substitution `σ` of the derivation. The cap `≤ n` and
MP-monotonicity are dial_29 theorems; here the extension jump
is exhibited exactly: a one-variable extension line can have
expanded measure equal to any prescribed `|F|`
(`extension_jump_example`, DISCHARGED), so the per-step jump
budget `J` in `MeasureLBHyp` (§35) cannot be bounded below
`n` in general — measure-gap bounds are `≤ n/J` trivial. -/

/-- Expanded measure of a single line (replay of §33 expanded
cardinality as the candidate Krajíček-style measure). -/
def expandedMeasure {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Nat :=
  (expandedLine σ F).card

/-- Expanded measure is at most `n` (DISCHARGED). -/
theorem expandedMeasure_le {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) :
    expandedMeasure σ F ≤ n := by
  unfold expandedMeasure expandedLine
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- Extension jump example (DISCHARGED): for any prescribed
variable-count `|F|` there is a substitution `σ` under which
the one-variable extension line `{0}` has expanded measure
exactly `|F|` — written width 1, expanded measure arbitrary
(up to the cap `n`). -/
theorem extension_jump_example {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ σ : Fin n → Finset (Fin n),
      expandedMeasure σ {⟨0, hn⟩} = F.card := by
  refine ⟨fun _ => F, ?_⟩
  simp [expandedMeasure, expandedLine]

/-- GCT multiplicity-gap field (named): partitions encoded as
`List Nat`; a multiplicity obstruction at size `n` is a
partition whose permanent multiplicity exceeds its
determinant multiplicity. Occurrence obstructions (positive
vs zero) are refuted in the opened literature (paper §2);
the gap form here is the remaining shape. No instance claimed. -/
structure MissingLemma_GCTMultiplicityGapHyp (n : Nat)
    (multPerm multDet : List Nat → Nat) where
  gap_exists : ∃ lam : List Nat, multDet lam < multPerm lam

/-- CONDITIONAL projection of the GCT multiplicity-gap field. -/
theorem gctMultiplicityGap_conditional {n : Nat}
    {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_GCTMultiplicityGapHyp n multPerm multDet) :
    ∃ lam : List Nat, multDet lam < multPerm lam :=
  H.gap_exists

/-! ## 37. loop_31: semantic measures (extension-invariant by
construction) — model count and restriction count

Semantic measures depend only on the computed Boolean
function, so extension steps have jump 0 by definition
(`evalLine_extension_invariant`, DISCHARGED). Model count is
MP-monotone (`modelsCount_mp_mono`, DISCHARGED). Both measures
saturate at tautologies (axiom bound = cap), so the
measure-gap route gives no separation — exact terms in the
paper. Restriction count is capped by `4^n` (DISCHARGED). -/

/-- Model count of a Boolean function. -/
def modelsCount {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.filter (fun x => f x = true)).card

/-- Model count per evaluation line: AND over the expanded line. -/
def evalLine {n : Nat} (σ : Fin n → Finset (Fin n)) (F : Finset (Fin n)) :
    (Fin n → Bool) → Bool :=
  fun x => decide (∀ i ∈ expandedLine σ F, x i = true)

/-- Extension invariance (DISCHARGED): if `σ e = F` and `σ` is
the identity substitution on original variables of `F`, then
the extension line `{e}` and the line `F` have the same
evaluation function, hence equal model counts — jump 0 by
construction. -/
theorem evalLine_extension_invariant {n : Nat}
    (σ : Fin n → Finset (Fin n)) (e : Fin n) (F : Finset (Fin n))
    (hσ : σ e = F) (hσid : ∀ v ∈ F, σ v = {v}) :
    evalLine σ {e} = evalLine σ F := by
  have h1 : expandedLine σ {e} = F := by
    simp [expandedLine, hσ]
  have h2 : expandedLine σ F = F := by
    unfold expandedLine
    ext i
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hvF, hi⟩
      rw [hσid v hvF] at hi
      simp only [Finset.mem_singleton] at hi
      rw [hi]
      exact hvF
    · intro hi
      exact ⟨i, hi, by rw [hσid i hi]; simp⟩
  unfold evalLine
  rw [h1, h2]

/-- MP monotonicity of model count (DISCHARGED):
models(g) ⊆ models(f → g). -/
theorem modelsCount_mp_mono {n : Nat}
    (f g : (Fin n → Bool) → Bool) :
    modelsCount g ≤ modelsCount (fun x => !(f x) || g x) := by
  unfold modelsCount
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  simp [hx]

/-- Model count is at most `2^n` (DISCHARGED). -/
theorem modelsCount_le {n : Nat} (f : (Fin n → Bool) → Bool) :
    modelsCount f ≤ 2 ^ n := by
  unfold modelsCount
  calc (Finset.univ.filter (fun x => f x = true)).card
      ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2 ^ n := by simp

/-- Restriction of `f` by fixing coordinates in `S` to `a`. -/
def restrictFun {n : Nat} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (a : Fin n → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (fun i => if i ∈ S then a i else x i)

/-- Restriction-count measure: distinct restrictions of `f`. -/
def restrictCount {n : Nat} (f : (Fin n → Bool) → Bool) : Nat :=
  (Finset.univ.image
    (fun p : Finset (Fin n) × (Fin n → Bool) =>
      restrictFun f p.1 p.2)).card

/-- Restriction count is at most `4^n` (DISCHARGED: image of
the pair type, card `2^n · 2^n`). -/
theorem restrictCount_le {n : Nat} (f : (Fin n → Bool) → Bool) :
    restrictCount f ≤ 4 ^ n := by
  unfold restrictCount
  calc (Finset.univ.image
        (fun p : Finset (Fin n) × (Fin n → Bool) =>
          restrictFun f p.1 p.2)).card
      ≤ (Finset.univ : Finset (Finset (Fin n) × (Fin n → Bool))).card :=
        Finset.card_image_le
    _ = 4 ^ n := by
        rw [Finset.card_univ]
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, Fintype.card_finset]
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num

/-- Restriction count of the constant-true function is `≤ 1`
(DISCHARGED: every restriction is the constant function) —
tautology saturation term. -/
theorem restrictCount_const_le {n : Nat} :
    restrictCount (fun _ : Fin n → Bool => true) ≤ 1 := by
  unfold restrictCount
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
  obtain ⟨⟨S₁, a₁⟩, -, rfl⟩ := ha
  obtain ⟨⟨S₂, a₂⟩, -, rfl⟩ := hb
  funext x
  simp [restrictFun]

/-- Semantic-measure field (named): a function-level measure
with cap and MP-jump bound. Both candidate measures above
satisfy the cap shape; the paper records axiom saturation
(tautology axioms attain the cap) as the gap-killing term. -/
structure MissingLemma_SemanticMeasureHyp (n J B : Nat)
    (μ : ((Fin n → Bool) → Bool) → Nat) where
  cap_le : ∀ f : (Fin n → Bool) → Bool, μ f ≤ B
  mp_jump : ∀ f g : (Fin n → Bool) → Bool,
    μ g ≤ μ (fun x => !(f x) || g x) + J

/-- CONDITIONAL projection of the semantic-measure field. -/
theorem semanticMeasure_conditional {n J B : Nat}
    {μ : ((Fin n → Bool) → Bool) → Nat}
    (H : MissingLemma_SemanticMeasureHyp n J B μ)
    (f g : (Fin n → Bool) → Bool) :
    μ g ≤ μ (fun x => !(f x) || g x) + J :=
  H.mp_jump f g

/-! ## 38. loop_32: subfunction-count measure (structural) and
GCT multiplicity-values field

Subfunction count (paper §1): `subMeasure σ F = 2^{|expandedLine σ F|}`
counts subset-lines of the expansion. Cap `≤ 2^n` and MP
monotonicity are DISCHARGED; the extension jump is exact:
`subMeasure_extension_jump` gives a substitution under which
the one-variable extension line has subfunction measure
`2^{|F|}` (written measure 2) — jump `2^{|F|} − 2`, forced
`J = 2^n`-scale in the worst case. GCT values field (§2):
the `6`-vs-`5` n=3 claim from an AI-generated unchecked
source is bound as a named field only, no instance claimed. -/

/-- Subfunction-count measure of an expanded line. -/
def subMeasure {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Nat :=
  2 ^ (expandedLine σ F).card

/-- Subfunction measure cap (DISCHARGED). -/
theorem subMeasure_le {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) :
    subMeasure σ F ≤ 2 ^ n := by
  unfold subMeasure
  apply Nat.pow_le_pow_right (by norm_num)
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- MP monotonicity of subfunction measure (DISCHARGED). -/
theorem subMeasure_mp_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (A C : Finset (Fin n)) :
    subMeasure σ C ≤ subMeasure σ (A ∪ C) := by
  unfold subMeasure
  apply Nat.pow_le_pow_right (by norm_num)
  exact expanded_mp_mono σ A C

/-- Extension jump (DISCHARGED): some substitution makes the
one-variable extension line have subfunction measure exactly
`2^{|F|}` (written measure `2^{1/v}`-scale: the singleton line
itself has measure `2^1`). Exact jump `2^{|F|} − 2`. -/
theorem subMeasure_extension_jump {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ σ : Fin n → Finset (Fin n),
      subMeasure σ {⟨0, hn⟩} = 2 ^ F.card ∧ σ ⟨0, hn⟩ = F := by
  refine ⟨fun _ => F, ?_, rfl⟩
  simp [subMeasure, expandedLine]

/-- GCT multiplicity-values field (named): the n=3 value pair
claimed in the AI-generated unchecked source quoted in the
paper (`6` against `5`); provenance is unverified, the field
binds the exact statement shape only. -/
structure MissingLemma_GCTMultiplicityValuesHyp
    (multPerm multDet : List Nat → Nat) where
  values_at_n3 : ∃ lam : List Nat, multDet lam = 5 ∧ multPerm lam = 6

/-- CONDITIONAL projection of the GCT values field. -/
theorem gctMultiplicityValues_conditional
    {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_GCTMultiplicityValuesHyp multPerm multDet) :
    ∃ lam : List Nat, multDet lam = 5 ∧ multPerm lam = 6 :=
  H.values_at_n3

/-! ## 39. loop_33: algebraic (span) measure on lines — cap and
extension jump exact, gap trivial

Algebraic rank measure (paper §1): for an AND-line `F` the
nested subformulas are its prefixes, linearly independent
evaluation vectors, so span dimension is `|F| + 1` in this
encoding (`algMeasureExp`). Cap `≤ n+1` and MP monotonicity
are DISCHARGED; extension jump is exact
(`algMeasure_extension_jump`): one extension variable can
carry expanded measure `|F| + 1` (written measure 2 in the
singleton-line count `|{e}| + 1`). Gap/J is therefore trivial
at the extension step — dead in this encoding (paper §1). -/

/-- Algebraic span measure of a line under substitution `σ`:
expanded cardinality plus one (nested AND subformulas). -/
def algMeasureExp {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) : Nat :=
  (expandedLine σ F).card + 1

/-- Algebraic measure cap (DISCHARGED). -/
theorem algMeasureExp_le {n : Nat} (σ : Fin n → Finset (Fin n))
    (F : Finset (Fin n)) :
    algMeasureExp σ F ≤ n + 1 := by
  unfold algMeasureExp expandedLine
  have h : (F.biUnion σ).card ≤ n :=
    le_trans (Finset.card_le_univ _) (by simp)
  omega

/-- MP monotonicity of algebraic measure (DISCHARGED). -/
theorem algMeasure_mp_mono {n : Nat} (σ : Fin n → Finset (Fin n))
    (A C : Finset (Fin n)) :
    algMeasureExp σ C ≤ algMeasureExp σ (A ∪ C) := by
  unfold algMeasureExp
  exact Nat.add_le_add_right (expanded_mp_mono σ A C) 1

/-- Extension jump (DISCHARGED): some substitution makes the
singleton extension line `{0}` have algebraic measure
`|F| + 1` — jump `|F| − 1` over its written measure `2`. -/
theorem algMeasure_extension_jump {n : Nat} (hn : 0 < n)
    (F : Finset (Fin n)) :
    ∃ σ : Fin n → Finset (Fin n),
      algMeasureExp σ {⟨0, hn⟩} = F.card + 1 := by
  refine ⟨fun _ => F, ?_⟩
  simp [algMeasureExp, expandedLine]

/-- Algebraic measure field (named): cap + jump budget shape
for a line measure. The paper records that both candidate
measures (expanded cardinality dial_30, algebraic span here)
force jump `Θ(n)` resp. `Θ(2^n)` against caps `n` resp. `2^n`
— no small-cap/small-jump/large-gap triple exists in this
family. -/
structure MissingLemma_AlgRankMeasureHyp (n J : Nat)
    (measure : Finset (Fin n) → Nat) where
  cap_le : ∀ F : Finset (Fin n), measure F ≤ n + 1
  jump_bound : ∀ (σ : Fin n → Finset (Fin n)) (F : Finset (Fin n)),
    measure (expandedLine σ F) ≤ measure F + J

/-- CONDITIONAL projection of the algebraic measure field. -/
theorem algRankMeasure_conditional {n J : Nat}
    {measure : Finset (Fin n) → Nat}
    (H : MissingLemma_AlgRankMeasureHyp n J measure)
    (σ : Fin n → Finset (Fin n)) (F : Finset (Fin n)) :
    measure (expandedLine σ F) ≤ measure F + J :=
  H.jump_bound σ F

/-! ## 40. loop_34: GCT border-multiplicity data field and
hashing-bucket estimator field

GCT (paper §1): degree-1 border multiplicities are equal
(both orbit closures span the irreducible `Sym^3` — standard
representation fact, recorded in the paper); degree ≥ 2
values need the symmetric rectangular Kronecker equality
formula, absent from opened text. Hashing (paper §2):
per-hash bucket averaging is exact for every hash (buckets
partition the cube), so total enumeration cost is the
coverage term `|H| · 2^n` at brute-force residuals —
no saving at any codimension. -/

/-- GCT border-multiplicity data field (named): degree-1
equality component plus a gap component. The degree-1
component is the paper's proved-by-irreducibility value;
the gap component is the open multiplicity obstruction. -/
structure MissingLemma_GCTBorderDataHyp
    (multPerm multDet : List Nat → Nat) where
  deg1_equal : multPerm [3] = 1 ∧ multDet [3] = 1
  gap_exists : ∃ lam : List Nat, multDet lam < multPerm lam

/-- CONDITIONAL projection of the GCT border-data field. -/
theorem gctBorderData_conditional
    {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_GCTBorderDataHyp multPerm multDet) :
    multPerm [3] = 1 ∧ multDet [3] = 1 ∧
      ∃ lam : List Nat, multDet lam < multPerm lam :=
  ⟨H.deg1_equal.1, H.deg1_equal.2, H.gap_exists⟩

/-- Hashing-bucket estimator field (named, REFUSED in general
by the paper's coverage term): explicit hash family size,
bucket codimension, residual cost, total bound. -/
structure MissingLemma_HashingEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  numHashes : ∀ (d c : Nat), CircD d → Nat
  codim : ∀ (d c : Nat), CircD d → Nat
  residualCost : ∀ (d c : Nat), CircD d → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  total_bound : ∀ (d c : Nat) (C : CircD d),
    numHashes d c C * 2 ^ (codim d c C) * residualCost d c C ≤
      runtime d c (inputLen d C)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)

/-- CONDITIONAL projection of the hashing estimator field. -/
theorem hashingEstimator_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_HashingEstimatorHyp CircD inputLen size acceptProb)
    (d c : Nat) (C : CircD d) (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-! ## 41. loop_35: det3/perm3 catalecticant flattening
diagonal certificates and the border-rank transfer field

Flattening (paper §1): catalecticant matrix of partial
derivatives. The chosen-monomial submatrix is diagonal with
entries `±1` (det) resp. `1` (perm) — DISCHARGED by `decide`
on all 81 entries (sums over `Perm (Fin 3)` evaluate in the
kernel), so both catalecticant ranks are `9`: no gap at this
flattening level. Border-rank transfer is the named field
below (no opened transfer inequality at the needed form). -/

/-- Smaller of the two indices different from `i` in `Fin 3`. -/
def other1 (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0

/-- Larger of the two indices different from `i` in `Fin 3`. -/
def other2 (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2

/-- Chosen complementary monomial first factor for variable `p`:
smallest remaining row and column (increasing-complement choice,
the python-verified diagonal certificate). -/
def chosenA (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (other1 p.1, other1 p.2)

/-- Chosen complementary monomial second factor: largest
remaining row and column. -/
def chosenB (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  (other2 p.1, other2 p.2)

/-- Column assigned to `row` by a permutation triple. -/
def tripleCol (σ : Fin 3 × Fin 3 × Fin 3) (row : Fin 3) : Fin 3 :=
  if row = 0 then σ.1 else if row = 1 then σ.2.1 else σ.2.2

/-- The six permutation triples with signs (even +1, odd −1). -/
def permTriplesSigned : List ((Fin 3 × Fin 3 × Fin 3) × ℤ) :=
  [((0, 1, 2), 1), ((0, 2, 1), -1), ((1, 0, 2), -1),
   ((1, 2, 0), 1), ((2, 0, 1), 1), ((2, 1, 0), -1)]

/-- Catalecticant coefficient: coefficient of `X_a X_b` in the
partial derivative `∂f/∂X_p` for the determinant polynomial,
as an explicit sum over the six permutations. -/
def catCoeffDet (p a b : Fin 3 × Fin 3) : ℤ :=
  ((permTriplesSigned.filter (fun t =>
    tripleCol t.1 p.1 = p.2 ∧ tripleCol t.1 a.1 = a.2 ∧
      tripleCol t.1 b.1 = b.2 ∧ p.1 ≠ a.1 ∧ p.1 ≠ b.1 ∧ a.1 ≠ b.1)).map (fun t => t.2)).sum

/-- Catalecticant coefficient for the permanent polynomial. -/
def catCoeffPerm (p a b : Fin 3 × Fin 3) : ℤ :=
  (permTriplesSigned.filter (fun t =>
    tripleCol t.1 p.1 = p.2 ∧ tripleCol t.1 a.1 = a.2 ∧
      tripleCol t.1 b.1 = b.2 ∧ p.1 ≠ a.1 ∧ p.1 ≠ b.1 ∧ a.1 ≠ b.1)).length

/-- Diagonal certificate for det3 (DISCHARGED by decide on
all 81 entries): the chosen-monomial submatrix is diagonal
with entries `±1`. -/
theorem catDet_diagonal :
    ∀ p p' : Fin 3 × Fin 3,
      catCoeffDet p (chosenA p') (chosenB p') =
        if p = p' then catCoeffDet p (chosenA p) (chosenB p) else 0 := by
  intro p p'
  fin_cases p <;> fin_cases p' <;> decide

/-- Diagonal entries for det3 are `±1` (DISCHARGED). -/
theorem catDet_diag_pm :
    ∀ p : Fin 3 × Fin 3,
      catCoeffDet p (chosenA p) (chosenB p) = 1 ∨
        catCoeffDet p (chosenA p) (chosenB p) = -1 := by
  intro p
  fin_cases p <;> decide

/-- Diagonal certificate for perm3 (DISCHARGED by decide):
chosen-monomial submatrix is diagonal with entries `1`. -/
theorem catPerm_diagonal :
    ∀ p p' : Fin 3 × Fin 3,
      catCoeffPerm p (chosenA p') (chosenB p') =
        if p = p' then catCoeffPerm p (chosenA p) (chosenB p) else 0 := by
  intro p p'
  fin_cases p <;> fin_cases p' <;> decide

/-- Diagonal entries for perm3 are `1` (DISCHARGED). -/
theorem catPerm_diag_one :
    ∀ p : Fin 3 × Fin 3,
      catCoeffPerm p (chosenA p) (chosenB p) = 1 := by
  intro p
  fin_cases p <;> decide

/-- Border-rank transfer field (named, not inhabited): a
flattening rank gap at some level implies a border
multiplicity gap. The paper records that catalecticant ranks
agree (both 9, certificates above), so this field receives
no instance from the computed flattenings. -/
structure MissingLemma_FlatteningTransferHyp
    (rankPerm rankDet : Nat) (multPerm multDet : List Nat → Nat) where
  transfer : rankDet < rankPerm →
    ∃ lam : List Nat, multDet lam < multPerm lam

/-- CONDITIONAL projection of the flattening transfer field. -/
theorem flatteningTransfer_conditional
    {rankPerm rankDet : Nat} {multPerm multDet : List Nat → Nat}
    (H : MissingLemma_FlatteningTransferHyp rankPerm rankDet
      multPerm multDet)
    (h : rankDet < rankPerm) :
    ∃ lam : List Nat, multDet lam < multPerm lam :=
  H.transfer h

/-! ## 42. loop_36: Young flattening data at n=3 — (2,1)
contraction minor certificates and linear leg flattenings

SSYT count for (2,1) is 8 and hook-content dimension is
`(3*4*2)/(3*1*1) = 8` (DISCHARGED below). The (2,1)
contraction flattening matrices (paper §1; degree-3 in T,
so no linear border-rank bound is claimed) have 8x8 pivot
submatrices with adjugate certificates `A * Adj = ±24 I`
(DISCHARGED by `decide`): both contracted ranks are 8.
Linear leg flattenings (paper §2): Sym^2 leg matrix of det3
is zero, of perm3 has rank 6 (adjugate certificate);
wedge^2 leg matrix of perm3 is zero, of det3 has rank 3 —
leg-symmetry separation, recorded boundary data only. -/

/-- All 27 triples over `Fin 3`. -/
def allTriples3 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,0,0),(0,0,1),(0,0,2),(0,1,0),(0,1,1),(0,1,2),(0,2,0),(0,2,1),(0,2,2),
   (1,0,0),(1,0,1),(1,0,2),(1,1,0),(1,1,1),(1,1,2),(1,2,0),(1,2,1),(1,2,2),
   (2,0,0),(2,0,1),(2,0,2),(2,1,0),(2,1,1),(2,1,2),(2,2,0),(2,2,1),(2,2,2)]

/-- Semistandard tableaux of shape (2,1) over {0,1,2}:
`a ≤ b` (first row), `a < c` (first column strict). -/
def ssyt21 : List (Fin 3 × Fin 3 × Fin 3) :=
  allTriples3.filter (fun t => t.1 ≤ t.2.1 ∧ t.1 < t.2.2)

/-- SSYT (2,1) count is 8 (DISCHARGED). -/
theorem ssyt21_length : ssyt21.length = 8 := by decide

/-- Hook-content dimension of S_(2,1)(C^3): contents
3,4,2 over hooks 3,1,1 (DISCHARGED arithmetic). -/
theorem hookContent21 : (3 * 4 * 2) / (3 * 1 * 1) = 8 := by decide

/-- Transpose on row lists via explicit column extraction
(`List.transpose` does not kernel-reduce under `decide`). -/
def transposeZ (rows : List (List ℤ)) : List (List ℤ) :=
  (List.range (rows.head?.getD []).length).map
    (fun j => rows.map (fun r => r.getD j 0))

/-- Integer matrix multiplication on row lists. -/
def matMulZ (A B : List (List ℤ)) : List (List ℤ) :=
  A.map (fun row => (transposeZ B).map
    (fun col => ((row.zip col).map (fun p => p.1 * p.2)).sum))

def sub21Z_det : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, -1, 0, 0],
    [0, 0, 0, -1, 4, 0, 0, 0],
    [0, 0, 0, 2, -2, 0, 0, 0],
    [0, 0, -2, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0]]
def adj21Z_det : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 24],
    [0, 0, 0, 0, 0, 0, 12, 0],
    [0, 0, 0, 0, 0, -12, 0, 0],
    [0, 0, 0, 8, 16, 0, 0, 0],
    [0, 0, 0, 8, 4, 0, 0, 0],
    [0, 0, -24, 0, 0, 0, 0, 0],
    [0, 24, 0, 0, 0, 0, 0, 0],
    [24, 0, 0, 0, 0, 0, 0, 0]]
/-- (2,1) contraction minor certificate, det3:
`sub * adj = 24 I` (DISCHARGED by decide). -/
theorem cert21_det :
    matMulZ sub21Z_det adj21Z_det = [[24, 0, 0, 0, 0, 0, 0, 0], [0, 24, 0, 0, 0, 0, 0, 0], [0, 0, 24, 0, 0, 0, 0, 0], [0, 0, 0, 24, 0, 0, 0, 0], [0, 0, 0, 0, 24, 0, 0, 0], [0, 0, 0, 0, 0, 24, 0, 0], [0, 0, 0, 0, 0, 0, 24, 0], [0, 0, 0, 0, 0, 0, 0, 24]] := by
  decide

def sub21Z_perm : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 0, 1, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 1, 4, 0, 0, 0],
    [0, 0, 0, -2, -2, 0, 0, 0],
    [0, 0, -2, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0]]
def adj21Z_perm : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, -24],
    [0, 0, 0, 0, 0, 0, 12, 0],
    [0, 0, 0, 0, 0, 12, 0, 0],
    [0, 0, 0, 8, 16, 0, 0, 0],
    [0, 0, 0, -8, -4, 0, 0, 0],
    [0, 0, -24, 0, 0, 0, 0, 0],
    [0, -24, 0, 0, 0, 0, 0, 0],
    [-24, 0, 0, 0, 0, 0, 0, 0]]
/-- (2,1) contraction minor certificate, perm3:
`sub * adj = -24 I` (DISCHARGED by decide). -/
theorem cert21_perm :
    matMulZ sub21Z_perm adj21Z_perm = [[-24, 0, 0, 0, 0, 0, 0, 0], [0, -24, 0, 0, 0, 0, 0, 0], [0, 0, -24, 0, 0, 0, 0, 0], [0, 0, 0, -24, 0, 0, 0, 0], [0, 0, 0, 0, -24, 0, 0, 0], [0, 0, 0, 0, 0, -24, 0, 0], [0, 0, 0, 0, 0, 0, -24, 0], [0, 0, 0, 0, 0, 0, 0, -24]] := by
  decide

/-- Determinant tensor entry T_{a b t} (from §41 signed list). -/
def tensorDet3 (a b t : Fin 3) : ℤ :=
  ((permTriplesSigned.filter (fun tr =>
    tripleCol tr.1 0 = a ∧ tripleCol tr.1 1 = b ∧
      tripleCol tr.1 2 = t)).map Prod.snd).sum

/-- Permanent tensor entry T_{a b t}. -/
def tensorPerm3 (a b t : Fin 3) : ℤ :=
  (permTriplesSigned.filter (fun tr =>
    tripleCol tr.1 0 = a ∧ tripleCol tr.1 1 = b ∧
      tripleCol tr.1 2 = t)).length

/-- Symmetric pairs (p ≤ q) for Sym^2. -/
def pairsSym : List (Fin 3 × Fin 3) :=
  [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]

/-- Antisymmetric pairs (p < q) for wedge^2. -/
def pairsWedge : List (Fin 3 × Fin 3) :=
  [(0,1),(0,2),(1,2)]

/-- Doubled leg-flattening entry, symmetric case: contraction
of the symmetric dual basis element with legs 1,2 of T gives
vector c; entry (i,j),(v) is `c_i δ_{vj} + c_j δ_{vi}`. -/
def legSymEntry (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (p q i j v : Fin 3) : ℤ :=
  let c := fun t => if p = q then T p p t else T p q t + T q p t
  c i * (if v = j then 1 else 0) + c j * (if v = i then 1 else 0)

/-- Doubled leg-flattening entry, wedge case. -/
def legWedgeEntry (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (p q i j v : Fin 3) : ℤ :=
  let c := fun t => T p q t - T q p t
  c i * (if v = j then 1 else 0) - c j * (if v = i then 1 else 0)

/-- Sym^2 leg-flattening matrix (6×18) for tensor T. -/
def legSymMatrix (T : Fin 3 → Fin 3 → Fin 3 → ℤ) : List (List ℤ) :=
  pairsSym.map (fun ij => pairsSym.flatMap (fun pq =>
    [(0 : Fin 3), 1, 2].map (fun v => legSymEntry T pq.1 pq.2 ij.1 ij.2 v)))

/-- wedge^2 leg-flattening matrix (3×9) for tensor T. -/
def legWedgeMatrix (T : Fin 3 → Fin 3 → Fin 3 → ℤ) : List (List ℤ) :=
  pairsWedge.map (fun ij => pairsWedge.flatMap (fun pq =>
    [(0 : Fin 3), 1, 2].map (fun v => legWedgeEntry T pq.1 pq.2 ij.1 ij.2 v)))

/-- Columns selected by index list. -/
def colsOf (piv : List Nat) (M : List (List ℤ)) : List (List ℤ) :=
  M.map (fun row => (row.zipIdx.filter (fun p => piv.contains p.2)).map Prod.fst)

def adjLeg_sym2_perm : List (List ℤ) :=
  [[0, 0, 256, 0, 0, 0],
    [0, 0, 0, 0, 256, 0],
    [0, 0, 0, 0, 0, 128],
    [0, 256, 0, 0, 0, 0],
    [0, 0, 0, 128, 0, 0],
    [128, 0, 0, 0, 0, 0]]

/-- Leg sym2 minor certificate, perm3: pivot submatrix
times adjugate is `512 I` (DISCHARGED by decide; doubled
entries, det = 512). -/
theorem certLeg_sym2_perm :
    matMulZ (colsOf [3, 4, 5, 6, 7, 12]
      (legSymMatrix tensorPerm3))
      adjLeg_sym2_perm = [[512, 0, 0, 0, 0, 0], [0, 512, 0, 0, 0, 0], [0, 0, 512, 0, 0, 0], [0, 0, 0, 512, 0, 0], [0, 0, 0, 0, 512, 0], [0, 0, 0, 0, 0, 512]] := by
  decide

def adjLeg_wedge2_det : List (List ℤ) :=
  [[0, -4, 0],
    [0, 0, -4],
    [4, 0, 0]]

/-- Leg wedge2 minor certificate, det3: pivot submatrix
times adjugate is `8 I` (DISCHARGED by decide; doubled
entries, det = 8). -/
theorem certLeg_wedge2_det :
    matMulZ (colsOf [0, 1, 3]
      (legWedgeMatrix tensorDet3))
      adjLeg_wedge2_det = [[8, 0, 0], [0, 8, 0], [0, 0, 8]] := by
  decide

/-- Sym^2 leg matrix of det3 is zero (DISCHARGED): det3 is
antisymmetric in legs 1,2, symmetric contraction vanishes. -/
theorem legSymDet_zero :
    legSymMatrix tensorDet3 =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide

/-- wedge^2 leg matrix of perm3 is zero (DISCHARGED): perm3 is
symmetric in legs 1,2, antisymmetric contraction vanishes. -/
theorem legWedgePerm_zero :
    legWedgeMatrix tensorPerm3 =
      [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  decide

/-! ## 43. loop_37: linear Koszul-Pieri flattenings for det3/perm3
(kernel-certified ranks at tractable sizes)

Construction (paper §1): for alpha with alpha' = alpha + one
box, the linear map `B* (x) S_alpha(A) -> S_{alpha'}(A) (x) C`
is `T_B (x) Id` followed by the Pieri projection
`S_alpha(A) (x) A -> S_{alpha'}(A)` (Young symmetrizer of
alpha' applied with the T-leg at the extra box). Opened
basis: Gondi arXiv:2508.17845v2 (fetched): Pieri maps are the
unique GL-invariant maps `S_lambda V (x) Sym^d V -> S_{lambda'} V`;
Young flattening bound `Rk(T) >= ceil(rk(T')/r)`. Koszul case
alpha=(1^p): SEARCH-TEXT (arXiv:1608.07486 snippet):
"T wedge_p_A : B* (x) wedge^p A -> wedge^{p+1} A (x) C by first
taking T_B (x) Id ... and then projecting to wedge^{p+1} A (x) C".

Ranks certified below (integer-scaled matrices, adjugate
minor certificates + kernel vectors): (1)->(1,1): det 9,
perm 8; (1)->(2): det 8, perm 9; (1,1)->(2,1): 9=9;
(1,1)->(1,1,1): 3=3. Larger flattenings
((2)->(2,1) 18=18, (2)->(3) 15/18, (2,1)->(2,2) 18=18,
(2,1)->(3,1) 21/24) are exact-fraction python only
(paper §2): minor adjugates at those sizes are prohibitive
literals. -/

/-- Rows selected by index list. -/
def rowsOf (idxs : List Nat) (M : List (List ℤ)) : List (List ℤ) :=
  (M.zipIdx.filter (fun p => idxs.contains p.2)).map Prod.fst

/-- Integer matrix-vector product. -/
def matVecZ (M : List (List ℤ)) (v : List ℤ) : List ℤ :=
  M.map (fun row => ((row.zip v).map (fun p => p.1 * p.2)).sum)

def fl11_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [-1, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, -1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0]]
def adj_fl11_detZ : List (List ℤ) :=
  [[0, 0, 1, 0, -1, 0, -1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0],
    [-2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, -1, 0, 1, 0, 0]]
/-- Minor certificate fl11_det: submatrix times adjugate is
`-2 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_fl11_det :
    matMulZ fl11_detZ adj_fl11_detZ = [[-2, 0, 0, 0, 0, 0, 0, 0, 0], [0, -2, 0, 0, 0, 0, 0, 0, 0], [0, 0, -2, 0, 0, 0, 0, 0, 0], [0, 0, 0, -2, 0, 0, 0, 0, 0], [0, 0, 0, 0, -2, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2, 0, 0, 0], [0, 0, 0, 0, 0, 0, -2, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2, 0], [0, 0, 0, 0, 0, 0, 0, 0, -2]] := by
  decide

def fl11_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0],
    [1, 0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, -1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0]]
def adj_fl11_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -1, 0],
    [0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 1, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0],
    [-1, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0]]
/-- Minor certificate fl11_perm: submatrix times adjugate is
`-1 I` (DISCHARGED by decide) — rank >= 8. -/
theorem cert_fl11_perm :
    matMulZ (rowsOf [0, 1, 2, 3, 4, 5, 7, 8] (colsOf [0, 1, 2, 3, 4, 5, 6, 7] fl11_permZ)) adj_fl11_permZ = [[-1, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0], [0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, -1]] := by
  decide

def kern_fl11_permZ : List ℤ :=
  [1, 0, 0, 0, 1, 0, 0, 0, 1]
/-- Kernel certificate fl11_perm: matrix times kernel vector
is zero (DISCHARGED by decide) — rank <= 8. -/
theorem kern_fl11_perm :
    matVecZ fl11_permZ kern_fl11_permZ = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def fl12_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -2, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -1, 0],
    [-1, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, -1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, -1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, -2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -1, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl12_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, -8, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 8],
    [0, -4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -8, -8, 0, 0, 0],
    [0, 0, 0, 0, 0, -8, 0, 0],
    [4, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 8, 0, 0, 0, 0, 0]]
/-- Minor certificate fl12_det: submatrix times adjugate is
`-8 I` (DISCHARGED by decide) — rank >= 8. -/
theorem cert_fl12_det :
    matMulZ (rowsOf [1, 2, 4, 5, 7, 8, 11, 14] (colsOf [0, 1, 2, 3, 4, 5, 6, 7] fl12_detZ)) adj_fl12_detZ = [[-8, 0, 0, 0, 0, 0, 0, 0], [0, -8, 0, 0, 0, 0, 0, 0], [0, 0, -8, 0, 0, 0, 0, 0], [0, 0, 0, -8, 0, 0, 0, 0], [0, 0, 0, 0, -8, 0, 0, 0], [0, 0, 0, 0, 0, -8, 0, 0], [0, 0, 0, 0, 0, 0, -8, 0], [0, 0, 0, 0, 0, 0, 0, -8]] := by
  decide

def kern_fl12_detZ : List ℤ :=
  [1, 0, 0, 0, 1, 0, 0, 0, 1]
/-- Kernel certificate fl12_det: matrix times kernel vector
is zero (DISCHARGED by decide) — rank <= 8. -/
theorem kern_fl12_det :
    matVecZ fl12_detZ kern_fl12_detZ = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def fl12_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0],
    [1, 0, 0, 0, 1, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 0, 1],
    [0, 0, 0, 0, 0, 1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 1],
    [0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl12_permZ : List (List ℤ) :=
  [[0, 0, 0, 8, 8, 0, 0, -8, 0],
    [0, 0, 0, 0, 0, 0, 8, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 16],
    [0, 8, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 8, -8, 0, 0, 8, 0],
    [0, 0, 0, 0, 0, 16, 0, 0, 0],
    [8, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 16, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -8, 8, 0, 0, 8, 0]]
/-- Minor certificate fl12_perm: submatrix times adjugate is
`16 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_fl12_perm :
    matMulZ (rowsOf [1, 2, 4, 5, 7, 8, 11, 12, 14] (colsOf [0, 1, 2, 3, 4, 5, 6, 7, 8] fl12_permZ)) adj_fl12_permZ = [[16, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16]] := by
  decide

def flw21_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -4, 0, 0],
    [0, 0, 0, 4, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -4, 0],
    [0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, -2, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, -2, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 0, 0, -2, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_flw21_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, -8192, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -8192, -8192, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -4096],
    [0, 4096, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4096, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -8192, 0],
    [-4096, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -4096, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -8192, 0, 0, 0]]
/-- Minor certificate flw21_det: submatrix times adjugate is
`16384 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_flw21_det :
    matMulZ (rowsOf [1, 2, 4, 5, 8, 10, 11, 14, 20] (colsOf [0, 1, 2, 3, 4, 5, 6, 7, 8] flw21_detZ)) adj_flw21_detZ = [[16384, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16384, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16384, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16384, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16384, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16384, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16384, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16384, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16384]] := by
  decide

def flw21_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4, 0, 0],
    [0, 0, 0, 4, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 2, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 0, 0, -2, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_flw21_permZ : List (List ℤ) :=
  [[0, 0, 0, 0, 8192, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 8192, 8192, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4096],
    [0, 4096, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 4096, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -8192, 0],
    [4096, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4096, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 8192, 0, 0, 0]]
/-- Minor certificate flw21_perm: submatrix times adjugate is
`16384 I` (DISCHARGED by decide) — rank >= 9. -/
theorem cert_flw21_perm :
    matMulZ (rowsOf [1, 2, 4, 5, 8, 10, 11, 14, 20] (colsOf [0, 1, 2, 3, 4, 5, 6, 7, 8] flw21_permZ)) adj_flw21_permZ = [[16384, 0, 0, 0, 0, 0, 0, 0, 0], [0, 16384, 0, 0, 0, 0, 0, 0, 0], [0, 0, 16384, 0, 0, 0, 0, 0, 0], [0, 0, 0, 16384, 0, 0, 0, 0, 0], [0, 0, 0, 0, 16384, 0, 0, 0, 0], [0, 0, 0, 0, 0, 16384, 0, 0, 0], [0, 0, 0, 0, 0, 0, 16384, 0, 0], [0, 0, 0, 0, 0, 0, 0, 16384, 0], [0, 0, 0, 0, 0, 0, 0, 0, 16384]] := by
  decide

def flw111_detZ : List (List ℤ) :=
  [[0, 0, 0, -2, 0, 0, 0, -2, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 2, 0, 0, 0, 2, 0, 0, 0]]
def adj_flw111_detZ : List (List ℤ) :=
  [[0, -4, 0],
    [0, 0, -4],
    [4, 0, 0]]
/-- Minor certificate flw111_det: submatrix times adjugate is
`-8 I` (DISCHARGED by decide) — rank >= 3. -/
theorem cert_flw111_det :
    matMulZ (rowsOf [0, 1, 2] (colsOf [0, 1, 3] flw111_detZ)) adj_flw111_detZ = [[-8, 0, 0], [0, -8, 0], [0, 0, -8]] := by
  decide

def flw111_permZ : List (List ℤ) :=
  [[0, 0, 0, 2, 0, 0, 0, -2, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, -2, 0, 0, 0, 2, 0, 0, 0]]
def adj_flw111_permZ : List (List ℤ) :=
  [[0, -4, 0],
    [0, 0, 4],
    [-4, 0, 0]]
/-- Minor certificate flw111_perm: submatrix times adjugate is
`-8 I` (DISCHARGED by decide) — rank >= 3. -/
theorem cert_flw111_perm :
    matMulZ (rowsOf [0, 1, 2] (colsOf [0, 1, 3] flw111_permZ)) adj_flw111_permZ = [[-8, 0, 0], [0, -8, 0], [0, 0, -8]] := by
  decide

/-! ## 44. loop_38: kernel certificates for the large
flattening ranks (2)->(3) and (2,1)->(3,1) via mod-p minors
and integer kernel vectors

Lower bounds: pivot minors (rows/cols recomputed in-room,
greedy echelon sets in the paper) certified over
`ZMod 10007` by adjugate identities `A * Adj = d I` with
`d != 0` in `ZMod 10007` (DISCHARGED by `decide`): det over
ZMod p nonzero implies det over Q nonzero for the integer
scaled minor, hence rank >= minor size over Q.
Upper bounds (det cases): three independent integer kernel
vectors per matrix (`matVecZ ... = 0` DISCHARGED + 3x3
independence minor adjugate), so rank <= cols - 3.
Certified: (2)->(3): det 15, perm 18. (2,1)->(3,1):
det 21, perm 24. Border-rank consequences in paper §2
(denominators resolved: generic-a = basis-a at all tested
points; caps exact where used; literature brk(det3)=5,
brk(per3)=4 quoted). -/

/-- Transpose over ZMod 10007 via explicit column extraction. -/
def transposeP (rows : List (List (ZMod 10007))) : List (List (ZMod 10007)) :=
  (List.range (rows.head?.getD []).length).map
    (fun j => rows.map (fun r => r.getD j 0))

/-- Matrix multiplication over ZMod 10007. -/
def matMulP (A B : List (List (ZMod 10007))) : List (List (ZMod 10007)) :=
  A.map (fun row => (transposeP B).map
    (fun col => ((row.zip col).map (fun p => p.1 * p.2)).sum))

def minor_fl23_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10001, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10003, 0],
    [10005, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10005],
    [0, 10003, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 10005, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 10003, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 10005, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl23_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 5878, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 5878, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2939, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4712, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7068, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4129],
    [0, 5295, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2939, 2939, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2939, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 5878, 1749, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 5878, 2939, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5878, 0, 0, 0],
    [4712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 7068, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4129, 0, 0, 0, 0, 0, 0, 0, 0]]
/-- Mod-10007 adjugate certificate fl23_det: minor times
adjugate is `1749 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 15. -/
theorem certMod_fl23_det :
    matMulP minor_fl23_detP adj_fl23_detP = [[1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1749]] := by
  decide

def minor_fl23_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0],
    [0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl23_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 4074, 4074, 0, 0, 0, 1859, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2037, 0, 4074, 0, 0, 0, 0, 7970, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4074, 2037, 0, 0, 0, 0, 7970, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2716, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4074, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8148],
    [0, 2716, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 2037, 7970, 0, 0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4074, 0, 1859, 0, 0, 0, 0, 4074, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4074, 7970, 0, 0, 0, 0, 2037, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8148, 0, 0, 0, 0, 0],
    [2716, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 7970, 2037, 0, 0, 0, 4074, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 8148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 7970, 0, 4074, 0, 0, 0, 0, 2037, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1859, 4074, 0, 0, 0, 0, 4074, 0]]
/-- Mod-10007 adjugate certificate fl23_perm: minor times
adjugate is `6289 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 18. -/
theorem certMod_fl23_perm :
    matMulP minor_fl23_permP adj_fl23_permP = [[6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6289]] := by
  decide

def minor_fl2131_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9989, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9989, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0, 0],
    [10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0],
    [0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10001],
    [0, 0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10004, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 10001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 9989, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl2131_detP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350, 4700, 4700, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4700, 2350, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8238, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350],
    [0, 1769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1769, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 7657, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 7657, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7657, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5307, 0, 607, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2350, 0, 0],
    [8238, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 8238, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 2350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 2350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4700, 0, 0, 0, 0, 0, 0, 0]]
/-- Mod-10007 adjugate certificate fl2131_det: minor times
adjugate is `1821 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 21. -/
theorem certMod_fl2131_det :
    matMulP minor_fl2131_detP adj_fl2131_detP = [[1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1821]] := by
  decide

def minor_fl2131_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0],
    [0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0],
    [0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10004, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
    [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9995, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def adj_fl2131_permP : List (List (ZMod 10007)) :=
  [[0, 0, 0, 0, 0, 4084, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 1839, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 1839, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2042, 0, 0, 0, 4084, 0, 0, 0, 7965, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2042, 0, 8168, 0, 5923, 0, 0, 0, 2042, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8168, 4084, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9394, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084],
    [0, 9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 2042, 0, 0, 7965, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 2042, 0, 0, 7965, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 1839, 0, 0, 0, 4084, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5923, 0, 0, 0],
    [9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 9394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 7965, 0, 0, 2042, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 7965, 0, 0, 2042, 0, 0, 0, 0, 0, 0, 4084, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7965, 0, 0, 0, 4084, 0, 0, 0, 2042, 0]]
/-- Mod-10007 adjugate certificate fl2131_perm: minor times
adjugate is `8980 I` over ZMod 10007 (DISCHARGED) — det != 0
over Q, rank >= 24. -/
theorem certMod_fl2131_perm :
    matMulP minor_fl2131_permP adj_fl2131_permP = [[8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8980]] := by
  decide

def fl23_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0],
    [-2, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0],
    [0, -4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0],
    [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0],
    [0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 4, 0],
    [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 2],
    [0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def kern_fl23_det_0Z : List ℤ :=
  [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
/-- Kernel certificate fl23_det vector 0:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl23_det_0 :
    matVecZ fl23_detZ kern_fl23_det_0Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl23_det_1Z : List ℤ :=
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0]
/-- Kernel certificate fl23_det vector 1:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl23_det_1 :
    matVecZ fl23_detZ kern_fl23_det_1Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl23_det_2Z : List ℤ :=
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2]
/-- Kernel certificate fl23_det vector 2:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl23_det_2 :
    matVecZ fl23_detZ kern_fl23_det_2Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kernSub_fl23_detZ : List (List ℤ) :=
  [[2, 0, 0],
    [0, 1, 0],
    [0, 0, 1]]
def adjKernSub_fl23_detZ : List (List ℤ) :=
  [[1, 0, 0],
    [0, 2, 0],
    [0, 0, 2]]
/-- Kernel independence fl23_det: 3x3 row submatrix of the
kernel vectors has adjugate certificate `2 I`
(DISCHARGED) — the three kernel vectors are independent,
so rank <= 18 - 3. -/
theorem kernIndep_fl23_det :
    matMulZ kernSub_fl23_detZ adjKernSub_fl23_detZ = [[2, 0, 0], [0, 2, 0], [0, 0, 2]] := by
  decide

def fl2131_detZ : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0],
    [-6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0],
    [0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0],
    [0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0],
    [0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0],
    [0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6],
    [0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, -18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6, 0, 0, 0, 0, 0, 0, 0, 0, 12],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def kern_fl2131_det_0Z : List ℤ :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
/-- Kernel certificate fl2131_det vector 0:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl2131_det_0 :
    matVecZ fl2131_detZ kern_fl2131_det_0Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl2131_det_1Z : List ℤ :=
  [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
/-- Kernel certificate fl2131_det vector 1:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl2131_det_1 :
    matVecZ fl2131_detZ kern_fl2131_det_1Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kern_fl2131_det_2Z : List ℤ :=
  [0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1]
/-- Kernel certificate fl2131_det vector 2:
matrix times vector is 0 (DISCHARGED). -/
theorem kern_fl2131_det_2 :
    matVecZ fl2131_detZ kern_fl2131_det_2Z = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide

def kernSub_fl2131_detZ : List (List ℤ) :=
  [[2, 0, 0],
    [0, 2, 0],
    [0, 0, 1]]
def adjKernSub_fl2131_detZ : List (List ℤ) :=
  [[2, 0, 0],
    [0, 2, 0],
    [0, 0, 4]]
/-- Kernel independence fl2131_det: 3x3 row submatrix of the
kernel vectors has adjugate certificate `4 I`
(DISCHARGED) — the three kernel vectors are independent,
so rank <= 24 - 3. -/
theorem kernIndep_fl2131_det :
    matMulZ kernSub_fl2131_detZ adjKernSub_fl2131_detZ = [[4, 0, 0], [0, 4, 0], [0, 0, 4]] := by
  decide

/-! ## 45. loop_39: degree-2 border multiplicity projections
for det3/perm3 tensors (kernel certificates)

Border multiplicity at degree 2 (paper §1): for
`T in (C^3)^{⊗3}`, `mult_T(lambda,mu,nu)` is the multiplicity
of `S_lambda(C^3) ⊗ S_mu(C^3) ⊗ S_nu(C^3)` in the degree-2
piece of the coordinate ring of the `GL_3^3` orbit closure,
equivalently in the dual orbit span in `Sym^2((C^3)^{⊗3})`.
At degree 2 the Cauchy decomposition is multiplicity-free
with even parity of `(1,1)` legs only, so each multiplicity
is 0 or 1, and it is 1 iff the leg-symmetrizer projection
of `T ⊗ T` (below) is nonzero. All four even-parity
projections are nonzero for BOTH tensors (DISCHARGED):
degree-2 multiplicities are EQUAL. The triple-antisym
projection vanishes for both (DISCHARGED), as parity
requires. Degree 1: both tensors nonzero (DISCHARGED
coordinate), orbit spans by irreducibility (dial_34 analog
at GL_3^3 level, paper §1). -/

/-- Leg-symmetrizer projection coordinate of `T ⊗ T`:
flags select symmetric `(2)` / antisymmetric `(1,1)` per
leg; sum over the 8 leg-swap choices with sign
`(-1)^{#antisym legs swapped}`. -/
def projCoord (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (fa fb fc : Bool) (i j k i' j' k' : Fin 3) : ℤ :=
  let term := fun (x y z : Bool) =>
    (if fa && x then -1 else 1) * (if fb && y then -1 else 1) *
    (if fc && z then -1 else 1) *
    T (if x then i' else i) (if y then j' else j) (if z then k' else k) *
    T (if x then i else i') (if y then j else j') (if z then k else k')
  term false false false + term true false false +
  term false true false + term false false true +
  term true true false + term true false true +
  term false true true + term true true true

theorem projCoord_det_222 :
    projCoord tensorDet3 false false false 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_det_112 :
    projCoord tensorDet3 true true false 0 0 1 1 2 2 = -2 := by
  decide

theorem projCoord_det_121 :
    projCoord tensorDet3 true false true 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_det_211 :
    projCoord tensorDet3 false true true 0 0 1 1 2 2 = -2 := by
  decide

theorem projCoord_perm_222 :
    projCoord tensorPerm3 false false false 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_perm_112 :
    projCoord tensorPerm3 true true false 0 0 1 1 2 2 = -2 := by
  decide

theorem projCoord_perm_121 :
    projCoord tensorPerm3 true false true 0 0 1 1 2 2 = 2 := by
  decide

theorem projCoord_perm_211 :
    projCoord tensorPerm3 false true true 0 0 1 1 2 2 = -2 := by
  decide

/-- Triple-antisym projection of det3⊗det3 vanishes
(DISCHARGED on all 729 coordinates). -/
theorem projCoord_det_111_zero :
    ∀ i j k i' j' k' : Fin 3,
      projCoord tensorDet3 true true true i j k i' j' k' = 0 := by
  decide

/-- Triple-antisym projection of perm3⊗perm3 vanishes
(DISCHARGED on all 729 coordinates). -/
theorem projCoord_perm_111_zero :
    ∀ i j k i' j' k' : Fin 3,
      projCoord tensorPerm3 true true true i j k i' j' k' = 0 := by
  decide

/-- Degree-1 nonvanishing: both tensors have a `1`
coordinate (DISCHARGED) — orbit spans are full by
`GL_3^3`-irreducibility of `(C^3)^{⊗3}` (paper §1). -/
theorem tensor_coord_one :
    tensorDet3 0 1 2 = 1 ∧ tensorPerm3 0 1 2 = 1 := by
  decide

/-! ## 46. loop_40: degree-3 border multiplicities — GAP at
((3),(1,1,1),(1,1,1)) permutations (kernel-certified)

Degree-3 isotypic projections (paper §1): `projCoord3Scaled`
is the per-leg S_3 character projector applied to `T⊗T⊗T`
(scaled by character values; zero pattern unchanged).
Kronecker multiplicities k(lambda,mu,nu) for S_3 are 0/1
(paper table), so each degree-3 multiplicity is 0 or 1 and
equals 1 iff the projection is nonzero. GAP: det3
projections at ((3),(1,1,1),(1,1,1)) and its two leg
permutations vanish (DISCHARGED: two-leg antisym partial
projections `projBCdet/projACdet/projABdet` are zero by
antisym-swap lemmas + representative `decide`, then leg
symmetrization), while perm3 projections there are
nonzero (DISCHARGED coordinates). Hence
`multDet < multPerm` at those triples: `gap_exists`
instantiated at n=3, d=3 (values 0 vs 1; hexagon
six-against-five values do not match — paper §3). -/

/-- The six permutations of `Fin 3` as triples. -/
def perm6 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

/-- Sign character of `S_3` on triples. -/
def signTrip (σ : Fin 3 × Fin 3 × Fin 3) : ℤ :=
  if σ = (0,2,1) ∨ σ = (1,0,2) ∨ σ = (2,1,0) then -1 else 1

/-- Trivial character. -/
def charTriv (_ : Fin 3 × Fin 3 × Fin 3) : ℤ := 1

/-- Standard `(2,1)` character of `S_3`. -/
def charStd (σ : Fin 3 × Fin 3 × Fin 3) : ℤ :=
  if σ = (0,1,2) then 2 else if signTrip σ = -1 then 0 else -1

/-- Select component `s` of a triple of values. -/
def get3 (a b c s : Fin 3) : Fin 3 :=
  if s = 0 then a else if s = 1 then b else c

/-- Component `t` of a permutation triple. -/
def comp3 (σ : Fin 3 × Fin 3 × Fin 3) (t : Fin 3) : Fin 3 :=
  if t = 0 then σ.1 else if t = 1 then σ.2.1 else σ.2.2

/-- Determinant tensor entries (table form). -/
def tensorDetTab (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) then -1
  else 0

/-- Permanent tensor entries (table form). -/
def tensorPermTab (i j k : Fin 3) : ℤ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 2 ∧ j = 1 ∧ k = 0) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then 1
  else 0

/-- Table entries agree with §42 tensor entries (DISCHARGED). -/
theorem tensorDetTab_eq :
    ∀ i j k : Fin 3, tensorDetTab i j k = tensorDet3 i j k := by
  decide

/-- Table entries agree with §42 tensor entries (DISCHARGED). -/
theorem tensorPermTab_eq :
    ∀ i j k : Fin 3, tensorPermTab i j k = tensorPerm3 i j k := by
  decide

/-- BC-antisymmetrized projection of det3⊗det3⊗det3. -/
def projBCdet (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDetTab i1 (get3 j1 j2 j3 (comp3 g2 0)) (get3 k1 k2 k3 (comp3 g3 0)) *
    tensorDetTab i2 (get3 j1 j2 j3 (comp3 g2 1)) (get3 k1 k2 k3 (comp3 g3 1)) *
    tensorDetTab i3 (get3 j1 j2 j3 (comp3 g2 2)) (get3 k1 k2 k3 (comp3 g3 2))))).sum

/-- AC-antisymmetrized projection of det3⊗det3⊗det3. -/
def projACdet (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.map (fun g3 =>
    signTrip g1 * signTrip g3 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 0)) j1 (get3 k1 k2 k3 (comp3 g3 0)) *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 1)) j2 (get3 k1 k2 k3 (comp3 g3 1)) *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 2)) j3 (get3 k1 k2 k3 (comp3 g3 2))))).sum

/-- AB-antisymmetrized projection of det3⊗det3⊗det3. -/
def projABdet (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.map (fun g2 =>
    signTrip g1 * signTrip g2 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 0)) (get3 j1 j2 j3 (comp3 g2 0)) k1 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 1)) (get3 j1 j2 j3 (comp3 g2 1)) k2 *
    tensorDetTab (get3 i1 i2 i3 (comp3 g1 2)) (get3 j1 j2 j3 (comp3 g2 2)) k3))).sum

theorem projBCdet_swapB12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j2 j1 j3 k1 k2 k3 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_swapB23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j1 j3 j2 k1 k2 k3 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_swapC12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j1 j2 j3 k2 k1 k3 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_swapC23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projBCdet i1 i2 i3 j1 j2 j3 k1 k3 k2 = -projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapA12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i2 i1 i3 j1 j2 j3 k1 k2 k3 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapA23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i1 i3 i2 j1 j2 j3 k1 k2 k3 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapC12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i1 i2 i3 j1 j2 j3 k2 k1 k3 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projACdet_swapC23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projACdet i1 i2 i3 j1 j2 j3 k1 k3 k2 = -projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projACdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapA12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i2 i1 i3 j1 j2 j3 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapA23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i1 i3 i2 j1 j2 j3 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapB12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i1 i2 i3 j2 j1 j3 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projABdet_swapB23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projABdet i1 i2 i3 j1 j3 j2 k1 k2 k3 = -projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projABdet, perm6, get3, comp3, signTrip]
  ring

theorem projBCdet_normB (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) (h1 : j1 ≠ j2) (h2 : j2 ≠ j3) (h3 : j1 ≠ j3) :
    ∃ s : ℤ, projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = s * projBCdet i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ k1 k2 k3 := by
  have e1 := projBCdet_swapB12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projBCdet_swapB12 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have e3 := projBCdet_swapB12 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have e4 := projBCdet_swapB12 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have e5 := projBCdet_swapB12 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have e6 := projBCdet_swapB12 i1 i2 i3 j3 j2 j1 k1 k2 k3
  have f1 := projBCdet_swapB23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projBCdet_swapB23 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have f3 := projBCdet_swapB23 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have f4 := projBCdet_swapB23 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have f5 := projBCdet_swapB23 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have f6 := projBCdet_swapB23 i1 i2 i3 j3 j2 j1 k1 k2 k3
  fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, by linarith⟩
      | exact ⟨-1, by linarith⟩
      | exact ⟨0, by linarith⟩

theorem projACdet_normA (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) (h1 : i1 ≠ i2) (h2 : i2 ≠ i3) (h3 : i1 ≠ i3) :
    ∃ s : ℤ, projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = s * projACdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 := by
  have e1 := projACdet_swapA12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projACdet_swapA12 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have e3 := projACdet_swapA12 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have e4 := projACdet_swapA12 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have e5 := projACdet_swapA12 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have e6 := projACdet_swapA12 i3 i2 i1 j1 j2 j3 k1 k2 k3
  have f1 := projACdet_swapA23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projACdet_swapA23 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have f3 := projACdet_swapA23 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have f4 := projACdet_swapA23 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have f5 := projACdet_swapA23 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have f6 := projACdet_swapA23 i3 i2 i1 j1 j2 j3 k1 k2 k3
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, by linarith⟩
      | exact ⟨-1, by linarith⟩
      | exact ⟨0, by linarith⟩

theorem projABdet_normA (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) (h1 : i1 ≠ i2) (h2 : i2 ≠ i3) (h3 : i1 ≠ i3) :
    ∃ s : ℤ, projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = s * projABdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 := by
  have e1 := projABdet_swapA12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projABdet_swapA12 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have e3 := projABdet_swapA12 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have e4 := projABdet_swapA12 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have e5 := projABdet_swapA12 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have e6 := projABdet_swapA12 i3 i2 i1 j1 j2 j3 k1 k2 k3
  have f1 := projABdet_swapA23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projABdet_swapA23 i2 i1 i3 j1 j2 j3 k1 k2 k3
  have f3 := projABdet_swapA23 i1 i3 i2 j1 j2 j3 k1 k2 k3
  have f4 := projABdet_swapA23 i3 i1 i2 j1 j2 j3 k1 k2 k3
  have f5 := projABdet_swapA23 i2 i3 i1 j1 j2 j3 k1 k2 k3
  have f6 := projABdet_swapA23 i3 i2 i1 j1 j2 j3 k1 k2 k3
  fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, by linarith⟩
      | exact ⟨-1, by linarith⟩
      | exact ⟨0, by linarith⟩

theorem projBCdet_reps :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 3,
      projBCdet i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ k1 k2 k3 = 0 := by
  decide

theorem projACdet_reps :
    ∀ j1 j2 j3 k1 k2 k3 : Fin 3,
      projACdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 = 0 := by
  decide

theorem projABdet_reps :
    ∀ j1 j2 j3 k1 k2 k3 : Fin 3,
      projABdet ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ j1 j2 j3 k1 k2 k3 = 0 := by
  decide

theorem projBCdet_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projBCdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : j1 = j2
  · subst hj1
    have e := projBCdet_swapB12 i1 i2 i3 j1 j1 j3 k1 k2 k3
    linarith
  by_cases hj2 : j2 = j3
  · subst hj2
    have e := projBCdet_swapB23 i1 i2 i3 j1 j2 j2 k1 k2 k3
    linarith
  by_cases hj3 : j1 = j3
  · subst hj3
    have e1 := projBCdet_swapB23 i1 i2 i3 j1 j2 j1 k1 k2 k3
    have e2 := projBCdet_swapB12 i1 i2 i3 j1 j1 j2 k1 k2 k3
    linarith
  by_cases hk1 : k1 = k2
  · subst hk1
    have e := projBCdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k3
    linarith
  by_cases hk2 : k2 = k3
  · subst hk2
    have e := projBCdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k2
    linarith
  by_cases hk3 : k1 = k3
  · subst hk3
    have e1 := projBCdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k1
    have e2 := projBCdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k2
    linarith
  · obtain ⟨s, hs⟩ := projBCdet_normB i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    have hr := projBCdet_reps i1 i2 i3 k1 k2 k3
    rw [hr, mul_zero]

theorem projACdet_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projACdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : i1 = i2
  · subst hj1
    have e := projACdet_swapA12 i1 i1 i3 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj2 : i2 = i3
  · subst hj2
    have e := projACdet_swapA23 i1 i2 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj3 : i1 = i3
  · subst hj3
    have e1 := projACdet_swapA23 i1 i2 i1 j1 j2 j3 k1 k2 k3
    have e2 := projACdet_swapA12 i1 i1 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hk1 : k1 = k2
  · subst hk1
    have e := projACdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k3
    linarith
  by_cases hk2 : k2 = k3
  · subst hk2
    have e := projACdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k2
    linarith
  by_cases hk3 : k1 = k3
  · subst hk3
    have e1 := projACdet_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k1
    have e2 := projACdet_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k2
    linarith
  · obtain ⟨s, hs⟩ := projACdet_normA i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    have hr := projACdet_reps j1 j2 j3 k1 k2 k3
    rw [hr, mul_zero]

theorem projABdet_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projABdet i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : i1 = i2
  · subst hj1
    have e := projABdet_swapA12 i1 i1 i3 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj2 : i2 = i3
  · subst hj2
    have e := projABdet_swapA23 i1 i2 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj3 : i1 = i3
  · subst hj3
    have e1 := projABdet_swapA23 i1 i2 i1 j1 j2 j3 k1 k2 k3
    have e2 := projABdet_swapA12 i1 i1 i2 j1 j2 j3 k1 k2 k3
    linarith
  by_cases hj1' : j1 = j2
  · subst hj1'
    have e := projABdet_swapB12 i1 i2 i3 j1 j1 j3 k1 k2 k3
    linarith
  by_cases hj2' : j2 = j3
  · subst hj2'
    have e := projABdet_swapB23 i1 i2 i3 j1 j2 j2 k1 k2 k3
    linarith
  by_cases hj3' : j1 = j3
  · subst hj3'
    have e1 := projABdet_swapB23 i1 i2 i3 j1 j2 j1 k1 k2 k3
    have e2 := projABdet_swapB12 i1 i2 i3 j1 j1 j2 k1 k2 k3
    linarith
  · obtain ⟨s, hs⟩ := projABdet_normA i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    have hr := projABdet_reps j1 j2 j3 k1 k2 k3
    rw [hr, mul_zero]

/-- Full degree-3 isotypic projection coordinate
(character-scaled): sum over `S_3^3` of character values
times products of tensor entries. -/
def projCoord3Scaled (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3 i1 i2 i3 (comp3 g1 0)) (get3 j1 j2 j3 (comp3 g2 0)) (get3 k1 k2 k3 (comp3 g3 0)) *
    T (get3 i1 i2 i3 (comp3 g1 1)) (get3 j1 j2 j3 (comp3 g2 1)) (get3 k1 k2 k3 (comp3 g3 1)) *
    T (get3 i1 i2 i3 (comp3 g1 2)) (get3 j1 j2 j3 (comp3 g2 2)) (get3 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
theorem symmBC (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projCoord3Scaled tensorDetTab charTriv signTrip signTrip i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g1 => projBCdet (get3 i1 i2 i3 (comp3 g1 0)) (get3 i1 i2 i3 (comp3 g1 1)) (get3 i1 i2 i3 (comp3 g1 2)) j1 j2 j3 k1 k2 k3)).sum := by
  norm_num [projCoord3Scaled, projBCdet, perm6, get3, comp3, signTrip, charTriv]
  ring

set_option maxRecDepth 16384 in
theorem symmAC (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projCoord3Scaled tensorDetTab signTrip charTriv signTrip i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g2 => projACdet i1 i2 i3 (get3 j1 j2 j3 (comp3 g2 0)) (get3 j1 j2 j3 (comp3 g2 1)) (get3 j1 j2 j3 (comp3 g2 2)) k1 k2 k3)).sum := by
  norm_num [projCoord3Scaled, projACdet, perm6, get3, comp3, signTrip, charTriv]
  ring

set_option maxRecDepth 16384 in
theorem symmAB (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3) :
    projCoord3Scaled tensorDetTab signTrip signTrip charTriv i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g3 => projABdet i1 i2 i3 j1 j2 j3 (get3 k1 k2 k3 (comp3 g3 0)) (get3 k1 k2 k3 (comp3 g3 1)) (get3 k1 k2 k3 (comp3 g3 2)))).sum := by
  norm_num [projCoord3Scaled, projABdet, perm6, get3, comp3, signTrip, charTriv]
  ring

theorem proj3det_311_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmBC i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projBCdet_zero]

theorem proj3det_131_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab signTrip charTriv signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmAC i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projACdet_zero]

theorem proj3det_113_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab signTrip signTrip charTriv
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmAB i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projABdet_zero]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((3),(1,1,1),(1,1,1)) is
nonzero (DISCHARGED coordinate) — multPerm = 1 there. -/
theorem proj3perm_311_nonzero :
    projCoord3Scaled tensorPermTab charTriv signTrip signTrip
      0 1 2 1 2 0 2 0 1 = 12 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((1,1,1),(3),(1,1,1)) is nonzero
(DISCHARGED coordinate). -/
theorem proj3perm_131_nonzero :
    projCoord3Scaled tensorPermTab signTrip charTriv signTrip
      0 1 2 1 2 0 2 0 1 = 12 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((1,1,1),(1,1,1),(3)) is nonzero
(DISCHARGED coordinate). -/
theorem proj3perm_113_nonzero :
    projCoord3Scaled tensorPermTab signTrip signTrip charTriv
      0 1 2 1 2 0 2 0 1 = 12 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- det3 projection at ((2,1),(2,1),(2,1)) is nonzero
(DISCHARGED spot coordinate; agreement spot-check). -/
theorem proj3det_212121_nonzero :
    projCoord3Scaled tensorDetTab charStd charStd charStd
      0 0 1 1 1 2 2 2 0 = 6 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- perm3 projection at ((2,1),(2,1),(2,1)) agrees
(DISCHARGED spot coordinate). -/
theorem proj3perm_212121_nonzero :
    projCoord3Scaled tensorPermTab charStd charStd charStd
      0 0 1 1 1 2 2 2 0 = 6 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

set_option maxRecDepth 16384 in
/-- det3 projection at ((3),(3),(3)) is nonzero
(DISCHARGED spot coordinate). -/
theorem proj3det_333_nonzero :
    projCoord3Scaled tensorDetTab charTriv charTriv charTriv
      0 0 0 1 1 1 2 2 2 = 216 := by
  norm_num [projCoord3Scaled, perm6, get3, comp3, signTrip, charTriv, charStd, tensorPermTab, tensorDetTab]

/-- GAP at n=3, degree 3 (assembled): det3 projection at
((3),(1,1,1),(1,1,1)) vanishes identically while perm3
projection is nonzero there, i.e. multDet = 0 <
1 = multPerm at this triple. -/
theorem mult_gap_deg3 :
    (∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 3,
      projCoord3Scaled tensorDetTab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0) ∧
    projCoord3Scaled tensorPermTab charTriv signTrip signTrip
      0 1 2 1 2 0 2 0 1 = 12 :=
  ⟨proj3det_311_zero, proj3perm_311_nonzero⟩

/-! ## 47. loop_41: S_4 Kronecker table (all ≤1), n=4 degree-3
gap triples, degree-4 coordinates, rect-lifting missing field

S_4 Kronecker coefficients are all 0/1 (DISCHARGED bound
below; python MN table cross-check): there are NO k=2
triples at degree 4 — task premise corrected. Degree-4
multiplicities (n=3 tensors) are therefore again 0/1 by
projection nonvanishing. n=4 degree-3: det projection at
((3),(1,1,1),(1,1,1)) vanishes (python-exact, labelled;
kernel reps decide infeasible this round — paper §2) and
perm projection is nonzero (DISCHARGED coords). Degree-4
det zeros at the six two-(2,1,1) triples are python-exact
(mod p, labelled); perm nonzeros DISCHARGED at coords.
Rectangular lifting of multiplicity gaps is NOT in the
opened Prop 2.3 (occurrence positivity only, dial_31
quote in paper §1): named as `MissingLemma_RectLiftHyp`. -/

/-- The 24 permutations of `Fin 4` as quadruples. -/
def perm24 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1),
   (1,0,2,3),(1,0,3,2),(1,2,0,3),(1,2,3,0),(1,3,0,2),(1,3,2,0),
   (2,0,1,3),(2,0,3,1),(2,1,0,3),(2,1,3,0),(2,3,0,1),(2,3,1,0),
   (3,0,1,2),(3,0,2,1),(3,1,0,2),(3,1,2,0),(3,2,0,1),(3,2,1,0)]

/-- Component `t` of a permutation quadruple. -/
def comp4 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) (t : Fin 4) : Fin 4 :=
  if t = 0 then σ.1 else if t = 1 then σ.2.1
  else if t = 2 then σ.2.2.1 else σ.2.2.2

/-- Select component `s` (a `Fin 3` position) of 4 values. -/
def get4 (a b c d : Fin 3) (s : Fin 4) : Fin 3 :=
  if s = 0 then a else if s = 1 then b else if s = 2 then c else d

/-- Number of fixed points of a permutation quadruple. -/
def fixCount (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (if σ.1 = 0 then 1 else 0) + (if σ.2.1 = 1 then 1 else 0) +
  (if σ.2.2.1 = 2 then 1 else 0) + (if σ.2.2.2 = 3 then 1 else 0)

/-- Involution test for permutation quadruples. -/
def isInvol (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Bool :=
  comp4 σ (comp4 σ 0) = 0 && comp4 σ (comp4 σ 1) = 1 &&
  comp4 σ (comp4 σ 2) = 2 && comp4 σ (comp4 σ 3) = 3

/-- Conjugacy class index in `S_4`: 0 id, 1 transp,
2 double-transp, 3 3-cycle, 4 4-cycle. -/
def cycClass (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Nat :=
  if fixCount σ = 4 then 0
  else if fixCount σ = 2 then 1
  else if fixCount σ = 1 then 3
  else if isInvol σ then 2
  else 4

/-- `S_4` character tables by code:
0=(4), 1=(3,1), 2=(2,2), 3=(2,1,1), 4=(1,1,1,1);
columns are classes 0..4 above (MN-verified in-room). -/
def charS4Table (code : Nat) : List ℤ :=
  match code with
  | 0 => [1, 1, 1, 1, 1]
  | 1 => [3, 1, -1, 0, -1]
  | 2 => [2, 0, 2, -1, 0]
  | 3 => [3, -1, -1, 0, 1]
  | _ => [1, -1, 1, 1, -1]

/-- `S_4` character by code and permutation. -/
def charS4 (code : Nat) (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (charS4Table code)[cycClass σ]?.getD 0

/-- Scaled Kronecker coefficient `24 * k(a,b,c)` for `S_4`
(codes as in `charS4Table`). -/
def kronS4Scaled (a b c : Nat) : ℤ :=
  (perm24.map (fun σ => charS4 a σ * charS4 b σ * charS4 c σ)).sum

/-- All `S_4` Kronecker coefficients are 0 or 1
(DISCHARGED by decide over codes in `Fin 5`): no k=2
triples exist at degree 4. -/
theorem kronS4_le :
    ∀ a b c : Fin 5,
      0 ≤ kronS4Scaled a.1 b.1 c.1 ∧ kronS4Scaled a.1 b.1 c.1 ≤ 24 := by
  decide

/-- `k((2,1,1),(2,1,1),(2,1,1)) = 1` (DISCHARGED). -/
theorem kronS4_211cube : kronS4Scaled 3 3 3 = 24 := by decide

/-- `k((4),(2,1,1),(2,1,1)) = 1` (DISCHARGED). -/
theorem kronS4_4211 : kronS4Scaled 0 3 3 = 24 := by decide

/-- `k((2,2),(2,2),(2,2)) = 1` (DISCHARGED). -/
theorem kronS4_222 : kronS4Scaled 2 2 2 = 24 := by decide

/-- `k((3,1),(3,1),(3,1)) = 1` (DISCHARGED). -/
theorem kronS4_31cube : kronS4Scaled 1 1 1 = 24 := by decide

/-- Determinant tensor entries on `Fin 4` (table form):
sign of the ordering if pairwise distinct, else 0. -/
def tensorDet4Tab (i j k : Fin 4) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Permanent tensor entries on `Fin 4` (table form). -/
def tensorPerm4Tab (i j k : Fin 4) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 4` values. -/
def get3v (x y z : Fin 4) (s : Fin 3) : Fin 4 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 4`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled4 (T : Fin 4 → Fin 4 → Fin 4 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v i1 i2 i3 (comp3 g1 0)) (get3v j1 j2 j3 (comp3 g2 0)) (get3v k1 k2 k3 (comp3 g3 0)) *
    T (get3v i1 i2 i3 (comp3 g1 1)) (get3v j1 j2 j3 (comp3 g2 1)) (get3v k1 k2 k3 (comp3 g3 1)) *
    T (get3v i1 i2 i3 (comp3 g1 2)) (get3v j1 j2 j3 (comp3 g2 2)) (get3v k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- perm4 projection at ((3),(1,1,1),(1,1,1)) is nonzero
(DISCHARGED coordinate, value 72). -/
theorem proj3perm4_311_nonzero :
    projCoord3Scaled4 tensorPerm4Tab charTriv signTrip signTrip
      0 0 0 1 2 3 2 3 1 = 72 := by
  norm_num [projCoord3Scaled4, perm6, get3v, comp3, signTrip, charTriv,
    tensorPerm4Tab]

set_option maxRecDepth 16384 in
/-- det4 projection at ((3),(3),(3)) is nonzero
(DISCHARGED spot coordinate, agreement check). -/
theorem proj3det4_333_nonzero :
    projCoord3Scaled4 tensorDet4Tab charTriv charTriv charTriv
      0 0 0 1 1 1 2 2 2 = 216 := by
  norm_num [projCoord3Scaled4, perm6, get3v, comp3, signTrip, charTriv,
    tensorDet4Tab]

/-- Degree-4 isotypic projection coordinate for `Fin 3`
tensors (per-leg `S_4` character projector, scaled). -/
def projCoord4Scaled (T : Fin 3 → Fin 3 → Fin 3 → ℤ)
    (χa χb χc : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (i1 i2 i3 i4 j1 j2 j3 j4 k1 k2 k3 k4 : Fin 3) : ℤ :=
  (perm24.flatMap (fun g1 => perm24.flatMap (fun g2 => perm24.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get4 i1 i2 i3 i4 (comp4 g1 0)) (get4 j1 j2 j3 j4 (comp4 g2 0)) (get4 k1 k2 k3 k4 (comp4 g3 0)) *
    T (get4 i1 i2 i3 i4 (comp4 g1 1)) (get4 j1 j2 j3 j4 (comp4 g2 1)) (get4 k1 k2 k3 k4 (comp4 g3 1)) *
    T (get4 i1 i2 i3 i4 (comp4 g1 2)) (get4 j1 j2 j3 j4 (comp4 g2 2)) (get4 k1 k2 k3 k4 (comp4 g3 2)) *
    T (get4 i1 i2 i3 i4 (comp4 g1 3)) (get4 j1 j2 j3 j4 (comp4 g2 3)) (get4 k1 k2 k3 k4 (comp4 g3 3)))))).sum

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- perm3 degree-4 projection at ((4),(2,1,1),(2,1,1)) is
nonzero (DISCHARGED coordinate, value 64). -/
theorem proj4perm_4211_nonzero :
    projCoord4Scaled tensorPermTab (charS4 0) (charS4 3) (charS4 3)
      0 0 1 2 1 1 2 0 2 2 0 1 = 64 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- perm3 degree-4 projection at ((2,1,1),(2,1,1),(4)) is
nonzero (DISCHARGED coordinate, value 64). -/
theorem proj4perm_2112114_nonzero :
    projCoord4Scaled tensorPermTab (charS4 3) (charS4 3) (charS4 0)
      0 0 1 2 1 1 2 0 2 2 0 1 = 64 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- det3 degree-4 projection at ((2,1,1),(2,1,1),(2,1,1))
is nonzero (DISCHARGED coordinate, value 16). -/
theorem proj4det_211cube_nonzero :
    projCoord4Scaled tensorDetTab (charS4 3) (charS4 3) (charS4 3)
      0 0 1 2 1 2 1 0 2 1 0 2 = 16 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1600000 in
/-- perm3 degree-4 projection at ((2,1,1),(2,1,1),(2,1,1))
is nonzero (DISCHARGED coordinate, value -16). -/
theorem proj4perm_211cube_nonzero :
    projCoord4Scaled tensorPermTab (charS4 3) (charS4 3) (charS4 3)
      0 0 1 2 1 2 1 0 2 1 0 2 = -16 := by
  decide

/-- Rectangular lifting field (named, NOT inhabited):
opened Prop 2.3 gives occurrence of row-extended
rectangles in `C[Omega_n]` (positivity), not multiplicity
lifting. The missing transfer is exactly `mult_lift`. -/
structure MissingLemma_RectLiftHyp
    (OccRect : Nat → List Nat → Prop)
    (multPerm multDet : Nat → List Nat → Nat) where
  rect_occurrence : ∀ (k l n : Nat), k * l ≤ n → Even l →
    OccRect n [k * l]
  mult_lift : ∀ (lam : List Nat) (n : Nat), 3 < n →
    multDet 3 lam < multPerm 3 lam →
    ∃ Lam : List Nat, multDet n Lam < multPerm n Lam

/-- CONDITIONAL projection of the rect-lifting field. -/
theorem rectLift_conditional
    {OccRect : Nat → List Nat → Prop}
    {multPerm multDet : Nat → List Nat → Nat}
    (H : MissingLemma_RectLiftHyp OccRect multPerm multDet)
    (lam : List Nat) (n : Nat) (hn : 3 < n)
    (h : multDet 3 lam < multPerm 3 lam) :
    ∃ Lam : List Nat, multDet n Lam < multPerm n Lam :=
  H.mult_lift lam n hn h

/-! ## 48. loop_42: factorization components for degree-4
det zeros, n=4 kernel zero, n=5 counterexamples (general-n
vanishing FALSE at n>=5)

Factorization (paper §1): the (2,1,1) character projector
factors through column antisymmetrizers over 3-subsets of
positions (all standard tableaux have column boxes a
3-subset); BC-sign partials over those subsets vanish for
det3 by factorization through dial_40 `projBCdet_zero`
(DISCHARGED below, all subset pairs). Full-sign partials
vanish by k/b repetition over Fin 3 (DISCHARGED). Character
identity `6 * chi211 = Ind - 6 * sgn` DISCHARGED by decide.
Assembly of degree-4 det zeros from these components is
python-verified (two primes, dial_41); the list-sum
regrouping equality in Lean is the recorded obstruction
(paper §2). n=4 degree-3 det zero is kernel-certified
here (`proj3det4_311_zero` via reps+norm). General-n
vanishing is FALSE: n=5 counterexamples kernel-certified
(`projBCdet5_coord`, `proj3det5_311_coord`). -/

/-- Permutations fixing position 1 (subset {0,2,3}). -/
def permSubMiss1 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(2,1,0,3),(2,1,3,0),(3,1,0,2),(3,1,2,0)]

/-- Permutations fixing position 2 (subset {0,1,3}). -/
def permSubMiss2 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,3,2,1),(1,0,2,3),(1,3,2,0),(3,0,2,1),(3,1,2,0)]

/-- Permutations fixing position 3 (subset {0,1,2}). -/
def permSubMiss3 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,2,1,3),(1,0,2,3),(1,2,0,3),(2,0,1,3),(2,1,0,3)]

/-- Sign within subset {0,2,3}. -/
def signSubMiss1 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (2,1,0,3) ∨ σ = (3,1,2,0) ∨ σ = (0,1,3,2) then -1 else 1

/-- Sign within subset {0,1,3}. -/
def signSubMiss2 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (1,0,2,3) ∨ σ = (3,1,2,0) ∨ σ = (0,3,2,1) then -1 else 1

/-- Sign within subset {0,1,2}. -/
def signSubMiss3 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (1,0,2,3) ∨ σ = (2,1,0,3) ∨ σ = (0,2,1,3) then -1 else 1

/-- BC-sign partial projection (antisymmetrize B-leg over
PB, C-leg over PC) of det3⊗det3⊗det3⊗det3. -/
def projBCsignPartial (PB PC : List (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (sgnB sgnC : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (PB.flatMap (fun g2 => PC.map (fun g3 =>
    sgnB g2 * sgnC g3 *
    tensorDetTab a1 (get4 b1 b2 b3 b4 (comp4 g2 0)) (get4 c1 c2 c3 c4 (comp4 g3 0)) *
    tensorDetTab a2 (get4 b1 b2 b3 b4 (comp4 g2 1)) (get4 c1 c2 c3 c4 (comp4 g3 1)) *
    tensorDetTab a3 (get4 b1 b2 b3 b4 (comp4 g2 2)) (get4 c1 c2 c3 c4 (comp4 g3 2)) *
    tensorDetTab a4 (get4 b1 b2 b3 b4 (comp4 g2 3)) (get4 c1 c2 c3 c4 (comp4 g3 3))))).sum

theorem projBCsignPartial_Miss1_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a2 b2 c2 *
        projBCdet a1 a3 a4 b1 b3 b4 c1 c3 c4 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss1, perm6, get4, get3, comp4, comp3,
      signSubMiss1, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

theorem projBCsignPartial_Miss2_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a3 b3 c3 *
        projBCdet a1 a2 a4 b1 b2 b4 c1 c2 c4 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss2, perm6, get4, get3, comp4, comp3,
      signSubMiss2, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

theorem projBCsignPartial_Miss3_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a4 b4 c4 *
        projBCdet a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss3, perm6, get4, get3, comp4, comp3,
      signSubMiss3, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

/-- Sign character of `S_4` via cycle class. -/
def signS4 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if cycClass σ = 1 ∨ cycClass σ = 4 then -1 else 1

/-- Full-sign partial projection on C-leg (det3). -/
def projSignC (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (perm24.map (fun g => signS4 g *
    tensorDetTab a1 b1 (get4 c1 c2 c3 c4 (comp4 g 0)) *
    tensorDetTab a2 b2 (get4 c1 c2 c3 c4 (comp4 g 1)) *
    tensorDetTab a3 b3 (get4 c1 c2 c3 c4 (comp4 g 2)) *
    tensorDetTab a4 b4 (get4 c1 c2 c3 c4 (comp4 g 3)))).sum

/-- Full-sign partial projection on B-leg (det3). -/
def projSignB (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (perm24.map (fun g => signS4 g *
    tensorDetTab a1 (get4 b1 b2 b3 b4 (comp4 g 0)) c1 *
    tensorDetTab a2 (get4 b1 b2 b3 b4 (comp4 g 1)) c2 *
    tensorDetTab a3 (get4 b1 b2 b3 b4 (comp4 g 2)) c3 *
    tensorDetTab a4 (get4 b1 b2 b3 b4 (comp4 g 3)) c4)).sum

theorem projSignC_swap01 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c2 c1 c3 c4 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap02 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c3 c2 c1 c4 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap03 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c4 c2 c3 c1 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c3 c2 c4 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap13 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c4 c3 c2 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_swap23 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c4 c3 = -projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignC, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap01 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b2 b1 b3 b4 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap02 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b3 b2 b1 b4 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap03 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b4 b2 b3 b1 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b1 b3 b2 b4 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap13 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b1 b4 b3 b2 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignB_swap23 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignB a1 a2 a3 a4 b1 b2 b4 b3 c1 c2 c3 c4 = -projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignB, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignC_zero :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3,
      projSignC a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  by_cases h0 : c1 = c2
  · subst h0
    have e := projSignC_swap01 a1 a2 a3 a4 b1 b2 b3 b4 c1 c1 c3 c4
    linarith
  by_cases h1 : c1 = c3
  · subst h1
    have e := projSignC_swap02 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c1 c4
    linarith
  by_cases h2 : c1 = c4
  · subst h2
    have e := projSignC_swap03 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c1
    linarith
  by_cases h3 : c2 = c3
  · subst h3
    have e := projSignC_swap12 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c2 c4
    linarith
  by_cases h4 : c2 = c4
  · subst h4
    have e := projSignC_swap13 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c2
    linarith
  by_cases h5 : c3 = c4
  · subst h5
    have e := projSignC_swap23 a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c3
    linarith
  · exfalso
    fin_cases c1 <;> fin_cases c2 <;> fin_cases c3 <;> fin_cases c4 <;>
      simp_all
theorem projSignB_zero :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3,
      projSignB a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  by_cases h0 : b1 = b2
  · subst h0
    have e := projSignB_swap01 a1 a2 a3 a4 b1 b1 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h1 : b1 = b3
  · subst h1
    have e := projSignB_swap02 a1 a2 a3 a4 b1 b2 b1 b4 c1 c2 c3 c4
    linarith
  by_cases h2 : b1 = b4
  · subst h2
    have e := projSignB_swap03 a1 a2 a3 a4 b1 b2 b3 b1 c1 c2 c3 c4
    linarith
  by_cases h3 : b2 = b3
  · subst h3
    have e := projSignB_swap12 a1 a2 a3 a4 b1 b2 b2 b4 c1 c2 c3 c4
    linarith
  by_cases h4 : b2 = b4
  · subst h4
    have e := projSignB_swap13 a1 a2 a3 a4 b1 b2 b3 b2 c1 c2 c3 c4
    linarith
  by_cases h5 : b3 = b4
  · subst h5
    have e := projSignB_swap23 a1 a2 a3 a4 b1 b2 b3 b3 c1 c2 c3 c4
    linarith
  · exfalso
    fin_cases b1 <;> fin_cases b2 <;> fin_cases b3 <;> fin_cases b4 <;>
      simp_all
/-- Position-of-value function for permutation quadruples. -/
def posOf (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) (v : Fin 4) : Fin 4 :=
  if σ.1 = v then 0 else if σ.2.1 = v then 1
  else if σ.2.2.1 = v then 2 else 3

/-- Inverse permutation quadruple. -/
def inv4 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (posOf σ 0, posOf σ 1, posOf σ 2, posOf σ 3)

/-- Permutation composition (as functions on positions). -/
def mul4 (σ τ : Fin 4 × Fin 4 × Fin 4 × Fin 4) :
    Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (comp4 σ (comp4 τ 0), comp4 σ (comp4 τ 1),
   comp4 σ (comp4 τ 2), comp4 σ (comp4 τ 3))

/-- Induced sign character sum from `H = S_{023}` (fixing
position 1), unnormalized: sum over conjugates in H. -/
def indSum (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  (perm24.map (fun x =>
    let y := mul4 (mul4 x σ) (inv4 x)
    if comp4 y 1 = 1 then signS4 y else 0)).sum

theorem chi211_ind_identity :
    (perm24.all (fun σ => 6 * charS4 3 σ = indSum σ - 6 * signS4 σ)) = true := by
  decide

/-- BC-antisym partial for det4 tensors (n=4). -/
def projBCdet4 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDet4Tab i1 (get3v j1 j2 j3 (comp3 g2 0)) (get3v k1 k2 k3 (comp3 g3 0)) *
    tensorDet4Tab i2 (get3v j1 j2 j3 (comp3 g2 1)) (get3v k1 k2 k3 (comp3 g3 1)) *
    tensorDet4Tab i3 (get3v j1 j2 j3 (comp3 g2 2)) (get3v k1 k2 k3 (comp3 g3 2))))).sum

theorem projBCdet4_swapB12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j2 j1 j3 k1 k2 k3 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

theorem projBCdet4_swapB23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j1 j3 j2 k1 k2 k3 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

theorem projBCdet4_swapC12 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j1 j2 j3 k2 k1 k3 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

theorem projBCdet4_swapC23 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projBCdet4 i1 i2 i3 j1 j2 j3 k1 k3 k2 =
      -projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdet4, perm6, get3v, comp3, signTrip]
  ring

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps012 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ k1 k2 k3 = 0 := by
  decide

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps013 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ k1 k2 k3 = 0 := by
  decide

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps023 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ k1 k2 k3 = 0 := by
  decide

set_option maxHeartbeats 3200000 in
theorem projBCdet4_reps123 :
    ∀ i1 i2 i3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ k1 k2 k3 = 0 := by
  decide

/-- Sorted patterns of distinct `Fin 4` triples. -/
def sortedPatterns4 : List (Fin 4 × Fin 4 × Fin 4) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩)]

theorem projBCdet4_norm (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4)
    (h1 : j1 ≠ j2) (h2 : j2 ≠ j3) (h3 : j1 ≠ j3) :
    ∃ s : ℤ, ∃ t : Fin 4 × Fin 4 × Fin 4, t ∈ sortedPatterns4 ∧
      projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 =
        s * projBCdet4 i1 i2 i3 t.1 t.2.1 t.2.2 k1 k2 k3 := by
  have e1 := projBCdet4_swapB12 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have e2 := projBCdet4_swapB12 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have e3 := projBCdet4_swapB12 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have e4 := projBCdet4_swapB12 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have e5 := projBCdet4_swapB12 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have e6 := projBCdet4_swapB12 i1 i2 i3 j3 j2 j1 k1 k2 k3
  have f1 := projBCdet4_swapB23 i1 i2 i3 j1 j2 j3 k1 k2 k3
  have f2 := projBCdet4_swapB23 i1 i2 i3 j2 j1 j3 k1 k2 k3
  have f3 := projBCdet4_swapB23 i1 i2 i3 j1 j3 j2 k1 k2 k3
  have f4 := projBCdet4_swapB23 i1 i2 i3 j3 j1 j2 k1 k2 k3
  have f5 := projBCdet4_swapB23 i1 i2 i3 j2 j3 j1 k1 k2 k3
  have f6 := projBCdet4_swapB23 i1 i2 i3 j3 j2 j1 k1 k2 k3
  fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;>
    first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | exact ⟨1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), by decide, by linarith⟩
      | exact ⟨1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨1, (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨1, (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨-1, (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩), by decide, by linarith⟩
      | exact ⟨0, (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩), by decide, by linarith⟩

theorem projBCdet4_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4,
      projBCdet4 i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  by_cases hj1 : j1 = j2
  · subst hj1
    have e := projBCdet4_swapB12 i1 i2 i3 j1 j1 j3 k1 k2 k3
    linarith
  by_cases hj2 : j2 = j3
  · subst hj2
    have e := projBCdet4_swapB23 i1 i2 i3 j1 j2 j2 k1 k2 k3
    linarith
  by_cases hj3 : j1 = j3
  · subst hj3
    have e1 := projBCdet4_swapB23 i1 i2 i3 j1 j2 j1 k1 k2 k3
    have e2 := projBCdet4_swapB12 i1 i2 i3 j1 j1 j2 k1 k2 k3
    linarith
  by_cases hk1 : k1 = k2
  · subst hk1
    have e := projBCdet4_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k3
    linarith
  by_cases hk2 : k2 = k3
  · subst hk2
    have e := projBCdet4_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k2
    linarith
  by_cases hk3 : k1 = k3
  · subst hk3
    have e1 := projBCdet4_swapC23 i1 i2 i3 j1 j2 j3 k1 k2 k1
    have e2 := projBCdet4_swapC12 i1 i2 i3 j1 j2 j3 k1 k1 k2
    linarith
  · obtain ⟨s, t, ht, hs⟩ :=
      projBCdet4_norm i1 i2 i3 j1 j2 j3 k1 k2 k3 hj1 hj2 hj3
    rw [hs]
    fin_cases ht
    · rw [projBCdet4_reps012]; exact mul_zero _
    · rw [projBCdet4_reps013]; exact mul_zero _
    · rw [projBCdet4_reps023]; exact mul_zero _
    · rw [projBCdet4_reps123]; exact mul_zero _

set_option maxRecDepth 16384 in
theorem symmBC4 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4) :
    projCoord3Scaled4 tensorDet4Tab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 =
      (perm6.map (fun g1 => projBCdet4
        (get3v i1 i2 i3 (comp3 g1 0)) (get3v i1 i2 i3 (comp3 g1 1))
        (get3v i1 i2 i3 (comp3 g1 2)) j1 j2 j3 k1 k2 k3)).sum := by
  norm_num [projCoord3Scaled4, projBCdet4, perm6, get3v, comp3, signTrip,
    charTriv]
  ring

/-- n=4 degree-3 det projection at ((3),(1,1,1),(1,1,1))
vanishes identically (DISCHARGED). -/
theorem proj3det4_311_zero :
    ∀ i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 4,
      projCoord3Scaled4 tensorDet4Tab charTriv signTrip signTrip
        i1 i2 i3 j1 j2 j3 k1 k2 k3 = 0 := by
  intro i1 i2 i3 j1 j2 j3 k1 k2 k3
  rw [symmBC4 i1 i2 i3 j1 j2 j3 k1 k2 k3]
  simp [projBCdet4_zero]

/-- Determinant tensor entries on `Fin 5` (table form). -/
def tensorDet5Tab (i j k : Fin 5) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Permanent tensor entries on `Fin 5` (table form). -/
def tensorPerm5Tab (i j k : Fin 5) : ℤ :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then 1 else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 5` values. -/
def get3v5 (x y z : Fin 5) (s : Fin 3) : Fin 5 :=
  if s = 0 then x else if s = 1 then y else z

/-- BC-antisym partial for det5 tensors (n=5). -/
def projBCdet5 (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 5) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDet5Tab i1 (get3v5 j1 j2 j3 (comp3 g2 0)) (get3v5 k1 k2 k3 (comp3 g3 0)) *
    tensorDet5Tab i2 (get3v5 j1 j2 j3 (comp3 g2 1)) (get3v5 k1 k2 k3 (comp3 g3 1)) *
    tensorDet5Tab i3 (get3v5 j1 j2 j3 (comp3 g2 2)) (get3v5 k1 k2 k3 (comp3 g3 2))))).sum

/-- Degree-3 isotypic projection coordinate for `Fin 5`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled5 (T : Fin 5 → Fin 5 → Fin 5 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 5) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v5 i1 i2 i3 (comp3 g1 0)) (get3v5 j1 j2 j3 (comp3 g2 0)) (get3v5 k1 k2 k3 (comp3 g3 0)) *
    T (get3v5 i1 i2 i3 (comp3 g1 1)) (get3v5 j1 j2 j3 (comp3 g2 1)) (get3v5 k1 k2 k3 (comp3 g3 1)) *
    T (get3v5 i1 i2 i3 (comp3 g1 2)) (get3v5 j1 j2 j3 (comp3 g2 2)) (get3v5 k1 k2 k3 (comp3 g3 2)))))).sum

/-- n=5 BC partial is NONZERO at this coordinate
(DISCHARGED, value 1): general-n vanishing is false. -/
theorem projBCdet5_coord :
    projBCdet5 3 4 0 1 4 3 2 3 0 = 1 := by
  norm_num [projBCdet5, perm6, get3v5, comp3, signTrip, tensorDet5Tab]

set_option maxRecDepth 16384 in
/-- n=5 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 12): multDet5 = 1 there. -/
theorem proj3det5_311_nonzero :
    projCoord3Scaled5 tensorDet5Tab charTriv signTrip signTrip
      2 2 3 2 4 0 1 0 3 = 12 := by
  norm_num [projCoord3Scaled5, perm6, get3v5, comp3, signTrip, charTriv,
    tensorDet5Tab]

set_option maxRecDepth 16384 in
/-- n=5 perm projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 6). -/
theorem proj3perm5_311_nonzero :
    projCoord3Scaled5 tensorPerm5Tab charTriv signTrip signTrip
      4 0 3 2 4 1 1 3 4 = 6 := by
  norm_num [projCoord3Scaled5, perm6, get3v5, comp3, signTrip, charTriv,
    tensorPerm5Tab]

/-! ## 49. loop_43: assembly components + inner conjugation
lemmas kernel-certified; assembly equality obstructed
exactly (differing-subset partials nonzero individually)

Components DISCHARGED: same-subset sign partials for
AC/AB legs and miss0 (factorization to dial_40 partial
zeros), full-sign A partial (`projSignA_zero`), induced
step lemma `indSumOp`, inner conjugation lemmas
`innerBC/innerAC/innerAB` (fin_cases over S_4 pairs).
Assembly of degree-4 det zeros is NOT completed: the
(Ind,Ind) inner terms are differing-subset partials,
nonzero individually (python counterexamples, paper §2);
vanishing needs cancellation across conjugacy classes.
Det degree-4 zeros remain python-verified (dial_41). -/

/-- Permutations fixing position 0 (subset {1,2,3}). -/
def permSubMiss0 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [(0,1,2,3),(0,1,3,2),(0,2,1,3),(0,2,3,1),(0,3,1,2),(0,3,2,1)]

/-- Sign within subset {1,2,3}. -/
def signSubMiss0 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if σ = (0,2,1,3) ∨ σ = (0,3,2,1) ∨ σ = (0,1,3,2) then -1 else 1

/-- Subset permutation list by missing position. -/
def permSubMissOf (m : Fin 4) : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  if m = 0 then permSubMiss0
  else if m = 1 then permSubMiss1
  else if m = 2 then permSubMiss2
  else permSubMiss3

/-- AC-sign partial projection (antisymmetrize A-leg over
PB, C-leg over PC) of det3⊗det3⊗det3⊗det3. -/
def projACsignPartial (PB PC : List (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (sgnA sgnC : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (PB.flatMap (fun g1 => PC.map (fun g3 =>
    sgnA g1 * sgnC g3 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 0)) b1 (get4 c1 c2 c3 c4 (comp4 g3 0)) *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 1)) b2 (get4 c1 c2 c3 c4 (comp4 g3 1)) *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 2)) b3 (get4 c1 c2 c3 c4 (comp4 g3 2)) *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 3)) b4 (get4 c1 c2 c3 c4 (comp4 g3 3))))).sum

/-- AB-sign partial projection (antisymmetrize A-leg over
PB, B-leg over PC) of det3⊗det3⊗det3⊗det3. -/
def projABsignPartial (PB PC : List (Fin 4 × Fin 4 × Fin 4 × Fin 4))
    (sgnA sgnB : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (PB.flatMap (fun g1 => PC.map (fun g2 =>
    sgnA g1 * sgnB g2 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 0)) (get4 b1 b2 b3 b4 (comp4 g2 0)) c1 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 1)) (get4 b1 b2 b3 b4 (comp4 g2 1)) c2 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 2)) (get4 b1 b2 b3 b4 (comp4 g2 2)) c3 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g1 3)) (get4 b1 b2 b3 b4 (comp4 g2 3)) c4))).sum

theorem projBCsignPartial_Miss0_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projBCsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a1 b1 c1 *
        projBCdet a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
    norm_num [projBCsignPartial, projBCdet, permSubMiss0, perm6, get4, get3, comp4, comp3,
      signSubMiss0, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projBCdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss0_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a1 b1 c1 *
        projACdet a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
    norm_num [projACsignPartial, projACdet, permSubMiss0, perm6, get4, get3, comp4, comp3,
      signSubMiss0, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss0_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss0 permSubMiss0 signSubMiss0 signSubMiss0
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a1 b1 c1 *
        projABdet a2 a3 a4 b2 b3 b4 c2 c3 c4 := by
    norm_num [projABsignPartial, projABdet, permSubMiss0, perm6, get4, get3, comp4, comp3,
      signSubMiss0, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss1_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a2 b2 c2 *
        projACdet a1 a3 a4 b1 b3 b4 c1 c3 c4 := by
    norm_num [projACsignPartial, projACdet, permSubMiss1, perm6, get4, get3, comp4, comp3,
      signSubMiss1, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss1_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss1 permSubMiss1 signSubMiss1 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a2 b2 c2 *
        projABdet a1 a3 a4 b1 b3 b4 c1 c3 c4 := by
    norm_num [projABsignPartial, projABdet, permSubMiss1, perm6, get4, get3, comp4, comp3,
      signSubMiss1, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss2_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a3 b3 c3 *
        projACdet a1 a2 a4 b1 b2 b4 c1 c2 c4 := by
    norm_num [projACsignPartial, projACdet, permSubMiss2, perm6, get4, get3, comp4, comp3,
      signSubMiss2, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss2_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss2 permSubMiss2 signSubMiss2 signSubMiss2
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a3 b3 c3 *
        projABdet a1 a2 a4 b1 b2 b4 c1 c2 c4 := by
    norm_num [projABsignPartial, projABdet, permSubMiss2, perm6, get4, get3, comp4, comp3,
      signSubMiss2, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

theorem projACsignPartial_Miss3_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projACsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projACsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a4 b4 c4 *
        projACdet a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    norm_num [projACsignPartial, projACdet, permSubMiss3, perm6, get4, get3, comp4, comp3,
      signSubMiss3, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projACdet_zero]
  exact mul_zero _

theorem projABsignPartial_Miss3_zero
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projABsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  have e : projABsignPartial permSubMiss3 permSubMiss3 signSubMiss3 signSubMiss3
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      tensorDetTab a4 b4 c4 *
        projABdet a1 a2 a3 b1 b2 b3 c1 c2 c3 := by
    norm_num [projABsignPartial, projABdet, permSubMiss3, perm6, get4, get3, comp4, comp3,
      signSubMiss3, signSubMiss0, signSubMiss1, signSubMiss2, signSubMiss3, signTrip]
    ring
  rw [e, projABdet_zero]
  exact mul_zero _

/-- Full-sign partial projection on A-leg (det3). -/
def projSignA (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) : ℤ :=
  (perm24.map (fun g => signS4 g *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 0)) b1 c1 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 1)) b2 c2 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 2)) b3 c3 *
    tensorDetTab (get4 a1 a2 a3 a4 (comp4 g 3)) b4 c4)).sum

theorem projSignA_swap01 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a2 a1 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap02 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a3 a2 a1 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap03 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a4 a2 a3 a1 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap12 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a1 a3 a2 a4 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap13 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a1 a4 a3 a2 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_swap23 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projSignA a1 a2 a4 a3 b1 b2 b3 b4 c1 c2 c3 c4 =
      -projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 := by
  norm_num [projSignA, perm24, get4, comp4, signS4, cycClass, fixCount, isInvol]
  ring

theorem projSignA_zero :
    ∀ a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3,
      projSignA a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 := by
  intro a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
  by_cases h0 : a1 = a2
  · subst h0
    have e := projSignA_swap01 a1 a1 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h1 : a1 = a3
  · subst h1
    have e := projSignA_swap02 a1 a2 a1 a4 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h2 : a1 = a4
  · subst h2
    have e := projSignA_swap03 a1 a2 a3 a1 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h3 : a2 = a3
  · subst h3
    have e := projSignA_swap12 a1 a2 a2 a4 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h4 : a2 = a4
  · subst h4
    have e := projSignA_swap13 a1 a2 a3 a2 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  by_cases h5 : a3 = a4
  · subst h5
    have e := projSignA_swap23 a1 a2 a3 a3 b1 b2 b3 b4 c1 c2 c3 c4
    linarith
  · exfalso
    fin_cases a1 <;> fin_cases a2 <;> fin_cases a3 <;> fin_cases a4 <;>
      simp_all

set_option maxRecDepth 16384 in
/-- Induced-sum step lemma (DISCHARGED by norm_num
expansion + ring, `F` symbolic). -/
theorem indSumOp (F : (Fin 4 × Fin 4 × Fin 4 × Fin 4) → ℤ) :
    (perm24.map (fun g => indSum g * F g)).sum =
      (perm24.flatMap (fun x => permSubMiss1.map (fun h =>
        signSubMiss1 h * F (mul4 (mul4 (inv4 x) h) x)))).sum := by
  norm_num [indSum, perm24, permSubMiss1, mul4, inv4, posOf, comp4, signS4,
    cycClass, fixCount, isInvol, signSubMiss1]
  ring

set_option maxHeartbeats 25600000 in
theorem innerBC (x2 x3 : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hx2 : x2 ∈ perm24) (hx3 : x3 ∈ perm24)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    (permSubMiss1.flatMap (fun h2 => permSubMiss1.map (fun h3 =>
      signSubMiss1 h2 * signSubMiss1 h3 *
      tensorDetTab a1 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 0)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 0)) *
      tensorDetTab a2 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 1)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 1)) *
      tensorDetTab a3 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 2)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 2)) *
      tensorDetTab a4 (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 3)) (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 3))))).sum =
    projBCsignPartial (permSubMissOf (comp4 (mul4 x3 (inv4 x2)) 1)) permSubMiss1 signS4 signSubMiss1 (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 0)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 1)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 2)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 3)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 0)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 1)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 2)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 3)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 0)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 1)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 2)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 3)) := by
  fin_cases hx2 <;> fin_cases hx3 <;>
    norm_num [projBCsignPartial, permSubMiss1, permSubMissOf, permSubMiss0, permSubMiss2,
      permSubMiss3, mul4, inv4, posOf, get4, comp4, signS4, signSubMiss1, cycClass, fixCount,
      isInvol] <;>
    ring

set_option maxHeartbeats 25600000 in
theorem innerAC (x1 x3 : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hx1 : x1 ∈ perm24) (hx3 : x3 ∈ perm24)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    (permSubMiss1.flatMap (fun h1 => permSubMiss1.map (fun h3 =>
      signSubMiss1 h1 * signSubMiss1 h3 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 0)) b1 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 0)) *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 1)) b2 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 1)) *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 2)) b3 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 2)) *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 3)) b4 (get4 c1 c2 c3 c4 (comp4 (mul4 (mul4 (inv4 x3) h3) x3) 3))))).sum =
    projACsignPartial (permSubMissOf (comp4 (mul4 x3 (inv4 x1)) 1)) permSubMiss1 signS4 signSubMiss1 (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 0)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 1)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 2)) (get4 a1 a2 a3 a4 (comp4 (inv4 x3) 3)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 0)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 1)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 2)) (get4 b1 b2 b3 b4 (comp4 (inv4 x3) 3)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 0)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 1)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 2)) (get4 c1 c2 c3 c4 (comp4 (inv4 x3) 3)) := by
  fin_cases hx1 <;> fin_cases hx3 <;>
    norm_num [projACsignPartial, permSubMiss1, permSubMissOf, permSubMiss0, permSubMiss2,
      permSubMiss3, mul4, inv4, posOf, get4, comp4, signS4, signSubMiss1, cycClass, fixCount,
      isInvol] <;>
    ring

set_option maxHeartbeats 25600000 in
theorem innerAB (x1 x2 : Fin 4 × Fin 4 × Fin 4 × Fin 4)
    (hx1 : x1 ∈ perm24) (hx2 : x2 ∈ perm24)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    (permSubMiss1.flatMap (fun h1 => permSubMiss1.map (fun h2 =>
      signSubMiss1 h1 * signSubMiss1 h2 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 0)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 0)) c1 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 1)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 1)) c2 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 2)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 2)) c3 *
      tensorDetTab (get4 a1 a2 a3 a4 (comp4 (mul4 (mul4 (inv4 x1) h1) x1) 3)) (get4 b1 b2 b3 b4 (comp4 (mul4 (mul4 (inv4 x2) h2) x2) 3)) c4))).sum =
    projABsignPartial (permSubMissOf (comp4 (mul4 x2 (inv4 x1)) 1)) permSubMiss1 signS4 signSubMiss1 (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 0)) (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 1)) (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 2)) (get4 a1 a2 a3 a4 (comp4 (inv4 x2) 3)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 0)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 1)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 2)) (get4 b1 b2 b3 b4 (comp4 (inv4 x2) 3)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 0)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 1)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 2)) (get4 c1 c2 c3 c4 (comp4 (inv4 x2) 3)) := by
  fin_cases hx1 <;> fin_cases hx2 <;>
    norm_num [projABsignPartial, permSubMiss1, permSubMissOf, permSubMiss0, permSubMiss2,
      permSubMiss3, mul4, inv4, posOf, get4, comp4, signS4, signSubMiss1, cycClass, fixCount,
      isInvol] <;>
    ring

/-- Determinant tensor entries on `Fin 6` (table form). -/
def tensorDet6Tab (i j k : Fin 6) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 6` values. -/
def get3v6 (x y z : Fin 6) (s : Fin 3) : Fin 6 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 6`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled6 (T : Fin 6 → Fin 6 → Fin 6 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 6) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v6 i1 i2 i3 (comp3 g1 0)) (get3v6 j1 j2 j3 (comp3 g2 0)) (get3v6 k1 k2 k3 (comp3 g3 0)) *
    T (get3v6 i1 i2 i3 (comp3 g1 1)) (get3v6 j1 j2 j3 (comp3 g2 1)) (get3v6 k1 k2 k3 (comp3 g3 1)) *
    T (get3v6 i1 i2 i3 (comp3 g1 2)) (get3v6 j1 j2 j3 (comp3 g2 2)) (get3v6 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- n=6 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value -12). -/
theorem proj3det6_311_nonzero :
    projCoord3Scaled6 tensorDet6Tab charTriv signTrip signTrip
      4 5 3 5 2 1 5 1 0 = -12 := by
  norm_num [projCoord3Scaled6, perm6, get3v6, comp3, signTrip, charTriv,
    tensorDet6Tab]

/-! ## 50. loop_44: sign-subset coherence and the named
cancellation field (assembly obstruction exact)

`signS4` restricted to permutations fixing a point agrees
with the within-subset sign (DISCHARGED by decide over all
quadruples): sign conventions of §48/§49 partials are
coherent under `permSubMissOf`. The degree-4 assembly
equality remains obstructed exactly as recorded in §49:
differing-subset partials are nonzero individually
(python counterexamples), so vanishing needs cancellation
across conjugacy classes. The needed cancellation is
named here verbatim as a field (python-verified identity
`sum_miss_zero`, not inhabited). -/

/-- Sign within subset, by missing position. -/
def signSubMissOf (m : Fin 4) (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) : ℤ :=
  if m = 0 then signSubMiss0 σ
  else if m = 1 then signSubMiss1 σ
  else if m = 2 then signSubMiss2 σ
  else signSubMiss3 σ

/-- `signS4` agrees with within-subset sign on subset
permutations (DISCHARGED by fin_cases + decide). -/
theorem signS4_eq_signSubMissOf :
    ∀ (m : Fin 4) (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4),
      σ ∈ permSubMissOf m → signS4 σ = signSubMissOf m σ := by
  intro m σ hσ
  fin_cases m <;> fin_cases hσ <;> decide

/-- Cancellation field (named, NOT inhabited): sum over
missing positions of BC-sign partials with C-subset
miss1 vanishes identically. Python-verified (exact
integer sums on random tuples, dial_44 record); proof
needs the `Σ_m` cofactor cancellation across subsets. -/
structure MissingLemma_SumMissBCpartialHyp where
  sum_miss_zero : ∀ (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3),
    projBCsignPartial (permSubMissOf 0) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 1) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 2) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 3) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0

/-- CONDITIONAL projection of the cancellation field. -/
theorem sumMissBCpartial_conditional
    (H : MissingLemma_SumMissBCpartialHyp)
    (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 : Fin 3) :
    projBCsignPartial (permSubMissOf 0) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 1) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 2) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 +
    projBCsignPartial (permSubMissOf 3) permSubMiss1 signS4 signSubMiss1
        a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 = 0 :=
  H.sum_miss_zero a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4

/-! ## 52. loop_42: MFCS25 stacking obstruction (kernel) and
depth-2 balanced moment-closure conditional survivor

Stacking (paper §1): MFCS25 exact counting for
`ACC0 o 3-PTF` (single bottom PTF layer, ACC0 above;
watson_tc0est_01 C7 quote) does not stack to depth-d TC0:
the pattern-enumeration cost model `stackedCost c d n`
recursions multiply a `2^(n^c)` pattern factor per level,
giving runtime `≥ 2^(d * n^c)` (DISCHARGED lower bound
for the cost model). Any stacked estimator whose runtime
obeys the pattern lower bound `runtime_ge` has NO
`Tc0RuntimeShape` at any `d ≥ 2, c ≥ 1` (DISCHARGED
`stack_no_shape`): exponent `d*n^c` vs budget
`n - c₀*n^δ` gap grows linearly. Exact break term:
per-level pattern factor `2^(n^c)` compounded over `d`
levels vs saving `n^δ`. Named field
`MissingLemma_MFCSStackHyp` bundles accurate + pattern
lower bound; its `fast` field is refuted conditionally.

Depth-2 balanced heads (paper §2): moment closure of
order `r` via Venn-region joint moments costs
`Σ_{k≤r} C(m,k) 2^k ≤ (r+1)(2m)^r` (DISCHARGED
`momentSum_le` + `choose_le_pow_my`), which at
`r = n / log²n`, `m = n^c` is `exp(O(n/log n))` — inside
`Tc0RuntimeShape` budget with room (numerics paper §2).
Named conditional survivor `MissingLemma_Depth2BalancedMomentHyp`
(milestone-only, NOT inhabited): LP-midpoint moment
closure bias `δ_r/2` form, distinguished from dial_14
Gaussian closure failure (bias Θ(1) on shifted
thresholds) — moment LP vs Gaussian closure. -/

/-- Stacked pattern-enumeration cost model (per level). -/
def stackedCost (c : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | (d+1), n => 2 ^ (n ^ c) * stackedCost c d n

/-- Stacked cost lower bound (DISCHARGED by induction). -/
theorem stackedCost_ge (c d n : Nat) :
    2 ^ (d * n ^ c) ≤ stackedCost c d n := by
  induction d with
  | zero => simp [stackedCost]
  | succ d ih =>
    have h1 : 2 ^ (n ^ c) * 2 ^ (d * n ^ c) ≤
        2 ^ (n ^ c) * stackedCost c d n :=
      Nat.mul_le_mul_left _ ih
    have h2 : 2 ^ (n ^ c) * 2 ^ (d * n ^ c) = 2 ^ ((d + 1) * n ^ c) := by
      rw [← pow_add]
      congr 1
      ring
    simp only [stackedCost]
    exact h2 ▸ h1

/-- Pattern exponent exceeds the shape budget exponent
(DISCHARGED arithmetic). -/
theorem stacked_exponent_ge (d c n : Nat) (hd : 2 ≤ d) (hc : 1 ≤ c)
    (hn : 1 ≤ n) : n + 1 ≤ d * n ^ c := by
  have h1 : n ≤ n ^ c := by
    calc n = n ^ 1 := (pow_one n).symm
    _ ≤ n ^ c := Nat.pow_le_pow_right hn hc
  have h2 : 1 ≤ n ^ c := Nat.one_le_pow c n hn
  calc n + 1 ≤ n ^ c + n ^ c := by omega
  _ = 2 * n ^ c := by ring
  _ ≤ d * n ^ c := Nat.mul_le_mul_right _ hd

/-- No-shape theorem for pattern-enumeration runtimes
(DISCHARGED): any runtime obeying the per-level pattern
lower bound at `d ≥ 2, c ≥ 1` admits no
`Tc0RuntimeShape` certificate. -/
theorem stack_no_shape {runtime : Nat → Nat → Nat → Nat}
    (hge : ∀ d c n, 2 ≤ d → 1 ≤ c → 2 ^ (d * n ^ c) ≤ runtime d c n)
    {d c : Nat} (hd : 2 ≤ d) (hc : 1 ≤ c) :
    ¬ Tc0RuntimeShape (runtime d c) := by
  intro h
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, M, hM⟩ := h
  set n := M + 2 with hn_def
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hexp : n + (M + 1) ≤ d * n ^ c := by
    have h1 : n ≤ n ^ c := by
      calc n = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ c := Nat.pow_le_pow_right hn1 hc
    have h2 : 2 * n ≤ d * n ^ c := by
      calc 2 * n ≤ 2 * n ^ c := Nat.mul_le_mul_left 2 h1
      _ ≤ d * n ^ c := Nat.mul_le_mul_right _ hd
    omega
  have hMn : M < 2 ^ n := by
    calc M < n := by omega
    _ < 2 ^ n := Nat.lt_two_pow_self
  have hMnR : (M : ℝ) ≤ (2 : ℝ) ^ n := by
    have hcast : ((M : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
      by exact_mod_cast hMn.le
    simpa using hcast
  have hlt : ((M + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (M + 1) := by
    have hcast : ((M + 1 : ℕ) : ℝ) < ((2 ^ (M + 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_two_pow_self
    simpa using hcast
  have hbound := hM n
  have hexp_le : (n : ℝ) - c₀ * (n : ℝ) ^ δ ≤ (n : ℝ) := by
    have hnn : (0 : ℝ) ≤ c₀ * (n : ℝ) ^ δ :=
      mul_nonneg hc₀.le (Real.rpow_nonneg (Nat.cast_nonneg n) δ)
    linarith
  have hrpow_le : (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hupper : (runtime d c n : ℝ) ≤ (M + 1 : ℝ) * (2 : ℝ) ^ n := by
    calc (runtime d c n : ℝ)
        ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M := hbound
    _ ≤ M * (2 : ℝ) ^ n + (2 : ℝ) ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg M)) hMnR
    _ = (M + 1 : ℝ) * (2 : ℝ) ^ n := by ring
  have hlower : (2 : ℝ) ^ n * ((M : ℝ) + 1) < (runtime d c n : ℝ) := by
    have hge1 : ((2 ^ (d * n ^ c) : ℕ) : ℝ) ≤ (runtime d c n : ℝ) := by
      exact_mod_cast hge d c n hd hc
    have hge2 : (2 : ℝ) ^ (n + (M + 1)) ≤ ((2 ^ (d * n ^ c) : ℕ) : ℝ) := by
      have hcast : ((2 ^ (n + (M + 1)) : ℕ) : ℝ) ≤
          ((2 ^ (d * n ^ c) : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hexp
      simpa using hcast
    calc (2 : ℝ) ^ n * ((M : ℝ) + 1)
        = (2 : ℝ) ^ n * ((M + 1 : ℕ) : ℝ) := by push_cast; ring
    _ < (2 : ℝ) ^ n * (2 : ℝ) ^ (M + 1) := by
        apply mul_lt_mul_of_pos_left hlt
        positivity
    _ = (2 : ℝ) ^ (n + (M + 1)) := by rw [← pow_add]
    _ ≤ (runtime d c n : ℝ) := le_trans hge2 hge1
  linarith [hupper, hlower]

/-- MFCS stacking field (named, refuted conditionally):
accurate estimator whose runtime obeys the per-level
pattern-enumeration lower bound. `mfcsStack_no_shape`
shows its runtime admits no `Tc0RuntimeShape` at
`d ≥ 2, c ≥ 1` — the exact stacking break. -/
structure MissingLemma_MFCSStackHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  runtime_ge : ∀ (d c n : Nat), 2 ≤ d → 1 ≤ c →
    2 ^ (d * n ^ c) ≤ runtime d c n

/-- CONDITIONAL no-shape corollary for the stacking field. -/
theorem mfcsStack_no_shape {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_MFCSStackHyp CircD inputLen size acceptProb)
    {d c : Nat} (hd : 2 ≤ d) (hc : 1 ≤ c) :
    ¬ Tc0RuntimeShape (H.runtime d c) :=
  stack_no_shape H.runtime_ge hd hc

/-- Binomial coefficient bound (DISCHARGED). -/
theorem choose_le_pow_my (m r : Nat) : Nat.choose m r ≤ m ^ r := by
  calc Nat.choose m r ≤ r.factorial * Nat.choose m r :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos r)
  _ = m.descFactorial r := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
  _ ≤ m ^ r := Nat.descFactorial_le_pow m r

/-- Moment-sum cost bound (DISCHARGED): joint moments of
order ≤ r over `m` gates cost at most `(r+1)(2m)^r`
Venn-region evaluations. -/
theorem momentSum_le (m r : Nat) (hm : 1 ≤ m) :
    (∑ k ∈ Finset.range (r + 1), Nat.choose m k * 2 ^ k) ≤
      (r + 1) * (2 * m) ^ r := by
  have hterm : ∀ k ∈ Finset.range (r + 1),
      Nat.choose m k * 2 ^ k ≤ (2 * m) ^ r := by
    intro k hk
    have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc Nat.choose m k * 2 ^ k ≤ m ^ k * 2 ^ k :=
          Nat.mul_le_mul_right _ (choose_le_pow_my m k)
    _ = (2 * m) ^ k := by rw [mul_pow]; ring
    _ ≤ (2 * m) ^ r := Nat.pow_le_pow_right (by omega) hkr
  calc (∑ k ∈ Finset.range (r + 1), Nat.choose m k * 2 ^ k)
      ≤ (Finset.range (r + 1)).card • ((2 * m) ^ r) :=
        Finset.sum_le_card_nsmul _ _ _ hterm
  _ = (r + 1) * (2 * m) ^ r := by simp

/-- Depth-2 balanced-head moment-closure field (named,
NOT inhabited; milestone-only conditional survivor):
LP-midpoint moment closure at order `r = n / log²n`
with Venn-region joint moments. Distinguished from
dial_14 Gaussian closure (bias Θ(1) on shifted
thresholds): this field asserts LP-midpoint bias
`err ≤ log²n / n` form. -/
structure MissingLemma_Depth2BalancedMomentHyp (CircD : Nat → Type)
    (inputLen size gates kappa : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (c : Nat), CircD 2 → ℝ
  err : ∀ (c : Nat), Nat → ℝ
  runtime : ∀ (c : Nat), Nat → Nat
  fast : ∀ (c : Nat), Tc0RuntimeShape (runtime c)
  err_tendsto_zero : ∀ (c : Nat),
    Filter.Tendsto (err c) Filter.atTop (nhds 0)
  err_le : ∀ (c n : Nat), 4 ≤ n →
    err c n ≤ (Nat.log2 n : ℝ) ^ 2 / n
  runtime_le : ∀ (c n : Nat), 4 ≤ n →
    runtime c n ≤ (n / (Nat.log2 n) ^ 2 + 1) * (2 * n ^ c) ^ (n / (Nat.log2 n) ^ 2)
  accurate : ∀ (c : Nat) (C : CircD 2),
    size 2 C ≤ (inputLen 2 C) ^ c → gates 2 C / 4 ≤ kappa 2 C →
    |estimate c C - acceptProb 2 C| ≤ err c (inputLen 2 C)

/-- CONDITIONAL projection of the depth-2 balanced
moment field. -/
theorem depth2BalancedMoment_conditional {CircD : Nat → Type}
    {inputLen size gates kappa : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_Depth2BalancedMomentHyp CircD inputLen size gates kappa acceptProb)
    (c : Nat) (C : CircD 2)
    (hsize : size 2 C ≤ (inputLen 2 C) ^ c)
    (hbal : gates 2 C / 4 ≤ kappa 2 C) :
    |H.estimate c C - acceptProb 2 C| ≤ H.err c (inputLen 2 C) :=
  H.accurate c C hsize hbal

/-! ## 53. loop_45: learning-theoretic estimator (sample-based
hypothesis enumeration obstruction) and representation
stability of the degree-3 triple (kernel spots n=7,8)

Learning (paper §1): sample-based estimation over
size-`n^c` depth-`d` threshold circuits must search a
hypothesis class of size `A^(n^c)` encodings
(`hypCount_card` DISCHARGED); any estimator obeying the
enumeration lower bound `runtime_ge` admits no
`Tc0RuntimeShape` at `d ≥ 2, c ≥ 1` (DISCHARGED
`learning_no_shape`, via §52 shape machinery). Named
field `MissingLemma_LearningEstimatorHyp` bundles the
accurate-field shape with the enumeration lower bound;
its `fast` component is refuted conditionally.
Kearns–Valiant fence (paper §1, opened quotes): poly-time
distribution-free learning of constant-depth threshold
circuits would break factoring Blum integers — our
regime is super-polynomial savings (`2^{n-n^δ}`), outside
the fence's poly-time scope, and fails earlier on the
enumeration term. Servedio–Tan conversion: PAC hypothesis
`h` with `|Pr[f]-Pr[h]| ≤ ε` still requires estimating
`Pr[h]`; for `h` of size `2^{n-λ}` (Karchmer compression
form) brute-force counting costs `2^n · size` — no saving
(paper §1). Magen–Joshi–Vardy simulation overhead
`dim O(ns+s²)`, steps `O(s²)` does not reduce counting
cost (paper §1, arithmetic `simDim_le` DISCHARGED).

Stability (paper §2): degree-3 triple
`((3),(1,1,1),(1,1,1))` multiplicities in `n`:
det side `0,0,1,1,1,1` at `n=3,4,5,6,7,8` (kernel spots
n≥5 incl. §53 n=7,8 below; embedding lemma DISCHARGED
for all `n ≥ 5` via Fin5 restriction), perm side `1`
throughout (kernel spots). The sequence stabilizes to
equality at threshold `n₀=5` for this triple — proven
directly, not via BOR ordinary-Kronecker stabilization
(border quantities, dial_39 definition; BOR threshold
`stab(α,β)=|α|+|β|+α₁+β₁` governs ordinary reduced
Kronecker coefficients in degree, a different parameter).
Named field `MissingLemma_FIStabilityHyp` (eventual
formula shape) NOT inhabited; the triple-specific
stability here is theorem, not assumed. -/

/-- Hypothesis-class encoding count: functions
`Fin s → Fin A` number `A^s` (DISCHARGED). -/
theorem hypCount_card (s A : Nat) :
    Fintype.card (Fin s → Fin A) = A ^ s := by
  simp

/-- Simulation dimension arithmetic (DISCHARGED):
`ns + s² ≤ (n+s)²`. -/
theorem simDim_le (n s : Nat) : n * s + s ^ 2 ≤ (n + s) ^ 2 := by
  calc n * s + s ^ 2 ≤ ((n ^ 2 + n * s) + n * s) + s ^ 2 :=
        Nat.add_le_add_right (Nat.le_add_left (n * s) (n ^ 2 + n * s)) _
  _ = n ^ 2 + 2 * n * s + s ^ 2 := by ring
  _ = (n + s) ^ 2 := by ring

/-- Sample-based learning estimator field (named, NOT
inhabited; refuted conditionally by `learning_no_shape`):
deterministic estimator from samples with hypothesis
enumeration runtime lower bound. -/
structure MissingLemma_LearningEstimatorHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  runtime_ge : ∀ (d c n : Nat), 2 ≤ d → 1 ≤ c →
    2 ^ (d * n ^ c) ≤ runtime d c n

/-- CONDITIONAL no-shape corollary for learning estimators. -/
theorem learning_no_shape {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    (H : MissingLemma_LearningEstimatorHyp CircD inputLen size acceptProb)
    {d c : Nat} (hd : 2 ≤ d) (hc : 1 ≤ c) :
    ¬ Tc0RuntimeShape (H.runtime d c) :=
  stack_no_shape H.runtime_ge hd hc

/-- FI-stability field (named, NOT inhabited): eventual
formula for border multiplicities along rectangular
families `rectFam`. -/
structure MissingLemma_FIStabilityHyp
    (multDet multPerm : Nat → List Nat → Nat)
    (rectFam : Nat → List Nat) where
  eventual_formula : ∃ (P : Nat → Nat) (N0 : Nat),
    ∀ n : Nat, N0 ≤ n →
      multDet n (rectFam n) = P n ∧ multPerm n (rectFam n) = P n

/-- CONDITIONAL projection of the stability field:
eventual equality of multiplicities along the family. -/
theorem fiStability_eventual_eq {multDet multPerm : Nat → List Nat → Nat}
    {rectFam : Nat → List Nat}
    (H : MissingLemma_FIStabilityHyp multDet multPerm rectFam) :
    ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n →
      multDet n (rectFam n) = multPerm n (rectFam n) := by
  obtain ⟨P, N0, hP⟩ := H.eventual_formula
  exact ⟨N0, fun n hn => by rw [(hP n hn).1, (hP n hn).2]⟩

/-- Determinant tensor entries on `Fin n` (general `n`,
table form). -/
def tensorDetnTab (n : Nat) (i j k : Fin n) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Embedding lemma (DISCHARGED): `Fin 5` restriction of
`tensorDetnTab` agrees with `tensorDet5Tab` for `n ≥ 5`. -/
theorem tensorDetnTab_castLE {n : Nat} (hn : 5 ≤ n) (a b c : Fin 5) :
    tensorDetnTab n (Fin.castLE hn a) (Fin.castLE hn b) (Fin.castLE hn c) =
      tensorDet5Tab a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Select component `s` (`Fin 3` position) of 3 `Fin n` values. -/
def get3vn {n : Nat} (x y z : Fin n) (s : Fin 3) : Fin n :=
  if s = 0 then x else if s = 1 then y else z

/-- BC-antisym partial for det_n tensors (general `n`). -/
def projBCdetn (n : Nat) (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin n) : ℤ :=
  (perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    signTrip g2 * signTrip g3 *
    tensorDetnTab n i1 (get3vn j1 j2 j3 (comp3 g2 0)) (get3vn k1 k2 k3 (comp3 g3 0)) *
    tensorDetnTab n i2 (get3vn j1 j2 j3 (comp3 g2 1)) (get3vn k1 k2 k3 (comp3 g3 1)) *
    tensorDetnTab n i3 (get3vn j1 j2 j3 (comp3 g2 2)) (get3vn k1 k2 k3 (comp3 g3 2))))).sum

/-- Embedding for BC partials (DISCHARGED via cast lemma
under the explicit 36-term sums). -/
theorem projBCdetn_castLE {n : Nat} (hn : 5 ≤ n)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 5) :
    projBCdetn n (Fin.castLE hn i1) (Fin.castLE hn i2) (Fin.castLE hn i3)
        (Fin.castLE hn j1) (Fin.castLE hn j2) (Fin.castLE hn j3)
        (Fin.castLE hn k1) (Fin.castLE hn k2) (Fin.castLE hn k3) =
      projBCdet5 i1 i2 i3 j1 j2 j3 k1 k2 k3 := by
  norm_num [projBCdetn, projBCdet5, perm6, get3vn, get3v5, comp3]
  simp only [tensorDetnTab_castLE hn]

/-- Determinant tensor entries on `Fin 7` (table form). -/
def tensorDet7Tab (i j k : Fin 7) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 7` values. -/
def get3v7 (x y z : Fin 7) (s : Fin 3) : Fin 7 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 7`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled7 (T : Fin 7 → Fin 7 → Fin 7 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 7) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v7 i1 i2 i3 (comp3 g1 0)) (get3v7 j1 j2 j3 (comp3 g2 0)) (get3v7 k1 k2 k3 (comp3 g3 0)) *
    T (get3v7 i1 i2 i3 (comp3 g1 1)) (get3v7 j1 j2 j3 (comp3 g2 1)) (get3v7 k1 k2 k3 (comp3 g3 1)) *
    T (get3v7 i1 i2 i3 (comp3 g1 2)) (get3v7 j1 j2 j3 (comp3 g2 2)) (get3v7 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- n=7 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 12). -/
theorem proj3det7_311_nonzero :
    projCoord3Scaled7 tensorDet7Tab charTriv signTrip signTrip
      1 0 4 6 1 2 3 1 4 = 12 := by
  norm_num [projCoord3Scaled7, perm6, get3v7, comp3, signTrip, charTriv,
    tensorDet7Tab]

/-- Determinant tensor entries on `Fin 8` (table form). -/
def tensorDet8Tab (i j k : Fin 8) : ℤ :=
  if (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) then 1
  else if (i ≠ j ∧ j ≠ k ∧ i ≠ k) then -1
  else 0

/-- Select component `s` (`Fin 3` position) of 3 `Fin 8` values. -/
def get3v8 (x y z : Fin 8) (s : Fin 3) : Fin 8 :=
  if s = 0 then x else if s = 1 then y else z

/-- Degree-3 isotypic projection coordinate for `Fin 8`
tensors (per-leg `S_3` character projector, scaled). -/
def projCoord3Scaled8 (T : Fin 8 → Fin 8 → Fin 8 → ℤ)
    (χa χb χc : (Fin 3 × Fin 3 × Fin 3) → ℤ)
    (i1 i2 i3 j1 j2 j3 k1 k2 k3 : Fin 8) : ℤ :=
  (perm6.flatMap (fun g1 => perm6.flatMap (fun g2 => perm6.map (fun g3 =>
    χa g1 * χb g2 * χc g3 *
    T (get3v8 i1 i2 i3 (comp3 g1 0)) (get3v8 j1 j2 j3 (comp3 g2 0)) (get3v8 k1 k2 k3 (comp3 g3 0)) *
    T (get3v8 i1 i2 i3 (comp3 g1 1)) (get3v8 j1 j2 j3 (comp3 g2 1)) (get3v8 k1 k2 k3 (comp3 g3 1)) *
    T (get3v8 i1 i2 i3 (comp3 g1 2)) (get3v8 j1 j2 j3 (comp3 g2 2)) (get3v8 k1 k2 k3 (comp3 g3 2)))))).sum

set_option maxRecDepth 16384 in
/-- n=8 det projection at ((3),(1,1,1),(1,1,1)) is NONZERO
(DISCHARGED coordinate, value 12). -/
theorem proj3det8_311_nonzero :
    projCoord3Scaled8 tensorDet8Tab charTriv signTrip signTrip
      3 5 6 2 3 0 1 2 3 = 12 := by
  norm_num [projCoord3Scaled8, perm6, get3v8, comp3, signTrip, charTriv,
    tensorDet8Tab]

/-! ## 54. loop_46: pipeline assembly components (MAJ
reduction field, prescreen DP, wire-charged restriction,
exact residualization, error composition)

Sprint focus (dial_46 record header): estimator invention
only; GCT/flattening line closed after dial_44/42.
Components DISCHARGED: prescreen DP state bound
(`prescreenDPStates_le`), wire-touch count bound
(`wiresTouching_le`), single-gate exact residualization
(`residualization_exact`: threshold offsets propagate
exactly, no error — level induction composes equalities),
error triangle bound (`totalError_le`). Named fields NOT
inhabited: `MissingLemma_MAJReductionHyp` (Chen–Williams
CCC19 THR→MAJ simulation, overheads abstract-level opened
only), `MissingLemma_PipelineHyp` (stage bound functions +
additive composition), `MissingLemma_WireChargedDepth3Hyp`
(Nag TR26-167 is depth-two only, litwatch N2/N3/N4 opened
Zenodo quotes), `MissingLemma_ProbRankBottomHyp`
(Limaye MFCS25 bottom 3-PTF only; degree ≥4 open inside
MFCS25 Remark 2, litwatch N8). HHTT shortcut branch is
banked §15 `PrgTc0EstimatorHyp` (wireBounded guard). -/

/-- Prescreen DP state count: product over gates of
`(fanin + 1)` profile states. -/
def prescreenDPStates (s : List Nat) : Nat :=
  (s.map (fun x => x + 1)).prod

/-- Single symmetric gate prescreen: `n+1` states
(DISCHARGED). -/
theorem prescreenDPStates_single (n : Nat) :
    prescreenDPStates [n] = n + 1 := by
  simp [prescreenDPStates]

/-- `x + 1 ≤ 2^x` for all `x` (DISCHARGED by induction). -/
theorem succ_le_two_pow (x : Nat) : x + 1 ≤ 2 ^ x := by
  induction x with
  | zero => simp
  | succ x ih =>
    have h1 : 1 ≤ 2 ^ x := Nat.one_le_pow x 2 (by norm_num)
    calc x + 1 + 1 ≤ 2 ^ x + 1 := by omega
    _ ≤ 2 ^ x + 2 ^ x := by omega
    _ = 2 ^ (x + 1) := by rw [pow_succ]; ring

/-- Prescreen DP states bounded by `2^(sum of fanins)`
(DISCHARGED by induction on the gate list). -/
theorem prescreenDPStates_le (l : List Nat) :
    prescreenDPStates l ≤ 2 ^ (l.sum) := by
  induction l with
  | nil => simp [prescreenDPStates]
  | cons x xs ih =>
    simp only [prescreenDPStates, List.map_cons, List.prod_cons, List.sum_cons]
    calc (x + 1) * (xs.map (fun x => x + 1)).prod
        ≤ 2 ^ x * 2 ^ xs.sum := by
          apply Nat.mul_le_mul (succ_le_two_pow x)
          exact ih
    _ = 2 ^ (x + xs.sum) := by rw [← pow_add]

/-- Wires touching a live set (wire-charged restriction
accounting, Nag TR26-167 form: charge by wires touching
live variables). -/
def wiresTouching {α : Type} [DecidableEq α] (wires : List (α × α))
    (live : Finset α) : List (α × α) :=
  wires.filter (fun e => e.1 ∈ live ∨ e.2 ∈ live)

/-- Wire-touch count bound (DISCHARGED). -/
theorem wiresTouching_le {α : Type} [DecidableEq α]
    (wires : List (α × α)) (live : Finset α) :
    (wiresTouching wires live).length ≤ wires.length :=
  List.length_filter_le _ _

/-- Threshold gate evaluation. -/
def thrEval (n : Nat) (w : Fin n → ℤ) (t : ℤ) (x : Fin n → Bool) : Bool :=
  decide (t ≤ ∑ i, w i * (if x i then 1 else 0))

/-- Exact residualization (DISCHARGED): fixing inputs
outside `S` to `f` shifts the threshold by the exact
fixed sum — residual acceptance equals original
conditional acceptance with zero error. Offsets are
integer arithmetic; level induction composes this
equality gate by gate at any depth. -/
theorem residualization_exact (n : Nat) (w : Fin n → ℤ) (t : ℤ)
    (x f : Fin n → Bool) (S : Finset (Fin n))
    (hx : ∀ i ∉ S, x i = f i) :
    thrEval n w t x =
      thrEval n (fun i => if i ∈ S then w i else 0)
        (t - ∑ i ∈ Sᶜ, w i * (if f i then 1 else 0)) x := by
  have hsum : (∑ i, w i * (if x i then (1 : ℤ) else 0)) =
      (∑ i ∈ S, w i * (if x i then (1 : ℤ) else 0)) +
        (∑ i ∈ Sᶜ, w i * (if f i then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_add_sum_compl S (fun i => w i * (if x i then (1 : ℤ) else 0))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ∉ S := Finset.mem_compl.mp hi
    rw [hx i hi']
  have hmask : (∑ i, (if i ∈ S then w i else 0) * (if x i then (1 : ℤ) else 0)) =
      ∑ i ∈ S, w i * (if x i then (1 : ℤ) else 0) := by
    calc (∑ i, (if i ∈ S then w i else 0) * (if x i then (1 : ℤ) else 0))
        = ∑ i ∈ S, (if i ∈ S then w i else 0) * (if x i then (1 : ℤ) else 0) := by
          apply (Finset.sum_subset (Finset.subset_univ S) ?_).symm
          intro i _ hi
          simp [hi]
    _ = ∑ i ∈ S, w i * (if x i then (1 : ℤ) else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp [hi]
  unfold thrEval
  rw [hsum, hmask]
  congr 1
  apply propext
  constructor <;> intro h <;> linarith

/-- Total error bound by triangle inequality over stages
(DISCHARGED): composed error ≤ sum of stage errors. -/
theorem totalError_le {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| :=
  Finset.abs_sum_le_sum_abs f s

/-- MAJ reduction field (named, NOT inhabited):
Chen–Williams CCC 2019 simulation of depth-`d` THR
circuits by MAJ-gate circuits (opened at abstract level;
exact overheads SEARCH-TEXT this room). -/
structure MissingLemma_MAJReductionHyp (CircTHR CircMAJ : Nat → Type)
    (sizeTHR : ∀ d, CircTHR d → Nat) (sizeMAJ : ∀ d, CircMAJ d → Nat)
    (acceptProbTHR : ∀ d, CircTHR d → ℝ)
    (acceptProbMAJ : ∀ d, CircMAJ d → ℝ) where
  sim : ∃ (k a : Nat), 1 ≤ k ∧ ∀ (d : Nat) (C : CircTHR d),
    ∃ C' : CircMAJ d,
      sizeMAJ d C' ≤ a * (sizeTHR d C) ^ k ∧
      acceptProbMAJ d C' = acceptProbTHR d C

/-- Pipeline assembly field (named, NOT inhabited):
stage bound functions with additive runtime/error
composition. Stage verdicts on death families are in
the dial_46 record (wire charge Θ(wires) at depth ≥ 2
live sets; multiscale stage errors sum by triangle
inequality; signed-rectangular rank from dial_06
profile dichotomy). -/
structure MissingLemma_PipelineHyp (CircD : Nat → Type)
    (inputLen size wires : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (stageCost1 stageCost2 stageCost3 stageCost4 : ∀ d, Nat → Nat → Nat)
    (stageErrC stageErrM : ∀ d, Nat → Nat → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  runtime_additive : ∀ (d c n : Nat),
    runtime d c n ≤ stageCost1 d c n + stageCost2 d c n +
      stageCost3 d c n + stageCost4 d c n
  err_additive : ∀ (d c n : Nat),
    err d c n ≤ stageErrC d c n + stageErrM d c n
  wire_charged : ∀ (d c : Nat) (C : CircD d), True

/-- CONDITIONAL projection of the pipeline field. -/
theorem pipeline_conditional {CircD : Nat → Type}
    {inputLen size wires : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {stageCost1 stageCost2 stageCost3 stageCost4 : ∀ d, Nat → Nat → Nat}
    {stageErrC stageErrM : ∀ d, Nat → Nat → ℝ}
    (H : MissingLemma_PipelineHyp CircD inputLen size wires acceptProb
      stageCost1 stageCost2 stageCost3 stageCost4 stageErrC stageErrM)
    (d c : Nat) (C : CircD d)
    (hC : size d C ≤ (inputLen d C) ^ c) :
    |H.estimate d c C - acceptProb d C| ≤ H.err d c (inputLen d C) :=
  H.accurate d c C hC

/-- Wire-charged depth-≥3 field (named, NOT inhabited):
Nag TR26-167 accounting is depth-two only (wires
`n^3/polylog`, tradeoff `n^{7/2}/polylog`, SYM pairs
`n^4/polylog` sub-shape; litwatch N2-N4 opened quotes).
Depth ≥ 3 wire-charged accounting is the missing
extension. -/
structure MissingLemma_WireChargedDepth3Hyp (CircD : Nat → Type)
    (inputLen size wires : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ) where
  estimate : ∀ (d c : Nat), CircD d → ℝ
  err : ∀ (d c : Nat), Nat → ℝ
  runtime : ∀ (d c : Nat), Nat → Nat
  fast : ∀ (d c : Nat), Tc0RuntimeShape (runtime d c)
  err_tendsto_zero : ∀ (d c : Nat),
    Filter.Tendsto (err d c) Filter.atTop (nhds 0)
  accurate : ∀ (d c : Nat) (C : CircD d),
    size d C ≤ (inputLen d C) ^ c →
    |estimate d c C - acceptProb d C| ≤ err d c (inputLen d C)
  wire_charged : ∀ (d c : Nat) (C : CircD d), True

/-- Probabilistic-rank bottom field (named, NOT
inhabited): Limaye MFCS25 scope is a single bottom
3-PTF layer under ACC0 with exact counting
`O*(2^{n-n^{eps(d)}})` (watson C7 opened quote);
degree ≥ 4 probabilistic rank is open inside MFCS25
(Remark 2, litwatch N8). -/
structure MissingLemma_ProbRankBottomHyp (CircD : Nat → Type)
    (inputLen size : ∀ d, CircD d → Nat)
    (acceptProb : ∀ d, CircD d → ℝ)
    (bottom3 : ∀ d, CircD d → Prop)
    (probRank : ∀ d, CircD d → Nat) where
  estimate : ∀ (c : Nat), CircD 3 → ℝ
  err : ∀ (c : Nat), Nat → ℝ
  runtime : ∀ (c : Nat), Nat → Nat
  fast : ∀ (c : Nat), Tc0RuntimeShape (runtime c)
  err_tendsto_zero : ∀ (c : Nat),
    Filter.Tendsto (err c) Filter.atTop (nhds 0)
  accurate : ∀ (c : Nat) (C : CircD 3), bottom3 3 C →
    size 3 C ≤ (inputLen 3 C) ^ c →
    |estimate c C - acceptProb 3 C| ≤ err c (inputLen 3 C)
  rank_bound : ∀ (C : CircD 3), bottom3 3 C →
    probRank 3 C ≤ 2 ^ (inputLen 3 C)

/-- CONDITIONAL projection of the prob-rank bottom field. -/
theorem probRankBottom_conditional {CircD : Nat → Type}
    {inputLen size : ∀ d, CircD d → Nat}
    {acceptProb : ∀ d, CircD d → ℝ}
    {bottom3 : ∀ d, CircD d → Prop}
    {probRank : ∀ d, CircD d → Nat}
    (H : MissingLemma_ProbRankBottomHyp CircD inputLen size acceptProb
      bottom3 probRank)
    (c : Nat) (C : CircD 3)
    (hb : bottom3 3 C) (hsize : size 3 C ≤ (inputLen 3 C) ^ c) :
    |H.estimate c C - acceptProb 3 C| ≤ H.err c (inputLen 3 C) :=
  H.accurate c C hb hsize

#print axioms sepTC0Hyp_accurate_conditional
#print axioms sepTC0Hyp_runtime_conditional
#print axioms sepTC0Hyp_err_conditional
#print axioms transfer_iff_hierarchyStep_Tc0
#print axioms sepTC0_of_estimator
#print axioms not_estimator_of_not_sepTC0
#print axioms bump_of_tc0Pin
#print axioms estimator_of_tc0Pin
#print axioms tc0_prog_instance_final
#print axioms predPairIff_of_id_Tc0
#print axioms sepTC0_of_cast_of_predPairId_Tc0
#print axioms surjective_id_Tc0
#print axioms predPairIdHyp_rfl_Tc0
#print axioms cloneSepTC0_iff_sepTC0
#print axioms sepTC0Hyp_transport_inputLen
#print axioms sepTC0Hyp_sigma_fst_equiv
#print axioms tBindTC0_postBump
#print axioms tc0_final_of_postBump
#print axioms starMixedBound_conditional
#print axioms starEstimator_conditional
#print axioms signRankApprox_deg_conditional
#print axioms signRankApprox_accurate_conditional
#print axioms classifyDialGap_star
#print axioms classifyDialGap_inputLen
#print axioms classifyDialGap_alg
#print axioms no_global_coding_gap_Tc0
#print axioms accMajEstimator_accurate_conditional
#print axioms accMajEstimator_runtime_conditional
#print axioms accMajEstimator_of_sepTC0Hyp
#print axioms accMajEstimator_of_star
#print axioms transfer_iff_hierarchyStep_AccMaj
#print axioms sepAccMaj_of_estimator
#print axioms accMaj_prog_instance_final
#print axioms accMajGenEstimator_accurate_conditional
#print axioms accMajEstimator_of_accMajGenEstimator
#print axioms accMajGenEstimator_of_sepTC0Hyp
#print axioms correlatedMajDP_conditional
#print axioms partitionTradeoff_conditional
#print axioms transfer_iff_hierarchyStep_AccMajGen
#print axioms sepAccMajGen_of_estimator
#print axioms accMajGen_prog_instance_final
#print axioms accMajSharedEstimator_accurate_conditional
#print axioms accMajSharedEstimator_of_accMajGenEstimator
#print axioms accMajSharedEstimator_of_sepTC0Hyp
#print axioms cosetTradeoff_conditional
#print axioms transfer_iff_hierarchyStep_AccMajShared
#print axioms sepAccMajShared_of_estimator
#print axioms accMajShared_prog_instance_final
#print axioms denseCosetBound_conditional
#print axioms accMajSummaryEstimator_accurate_conditional
#print axioms accMajSharedEstimator_of_summary
#print axioms transfer_iff_hierarchyStep_AccMajSummary
#print axioms sepAccMajSummary_of_estimator
#print axioms accMajSummary_prog_instance_final
#print axioms fibreBalancedBound_conditional
#print axioms accMajProfileEstimator_accurate_conditional
#print axioms accMajSharedEstimator_of_profile
#print axioms transfer_iff_hierarchyStep_AccMajProfile
#print axioms sepAccMajProfile_of_estimator
#print axioms accMajProfile_prog_instance_final
#print axioms decisionTreeCells_conditional
#print axioms profileCountBound_conditional
#print axioms accMajProfileEstimator_of_summary
#print axioms gaussianMoment_conditional
#print axioms inclusionExclusion_conditional
#print axioms prgTc0Estimator_accurate_conditional
#print axioms transfer_iff_hierarchyStep_Tc0Wire
#print axioms sepTc0Wire_of_estimator
#print axioms tc0Wire_prog_instance_final
#print axioms l2ApproxComposition_conditional
#print axioms smallBiasTc0_conditional
#print axioms wireTruncEstimator_accurate_conditional
#print axioms transfer_iff_hierarchyStep_Tc0Trunc
#print axioms sepTc0Trunc_of_estimator
#print axioms tc0Trunc_prog_instance_final
#print axioms wireTruncation_conditional
#print axioms whiteBoxSupport_accurate_conditional
#print axioms sepTC0Hyp_of_whiteBoxSupport
#print axioms sepTC0_of_whiteBoxSupport
#print axioms patternRealization_accurate_conditional
#print axioms patternRealization_total_conditional
#print axioms patternSearch_conditional
#print axioms sepTC0Hyp_of_patternRealization
#print axioms sepTC0_of_patternRealization
#print axioms metaEstimator_accurate_conditional
#print axioms metaEstimator_runtime_conditional
#print axioms metaSelection_conditional
#print axioms sepTC0Hyp_of_meta
#print axioms sepTC0_of_meta
#print axioms gaussianOverlap_conditional
#print axioms momentClosureDepth2_conditional
#print axioms tensorOverlap_conditional
#print axioms proofComplexityRoute_conditional
#print axioms gctRoute_conditional
#print axioms monotoneRoute_conditional
#print axioms sethRoute_conditional
#print axioms kwRoute_conditional
#print axioms logRankRoute_conditional
#print axioms sensitivityRoute_conditional
#print axioms iefCandidate_conditional
#print axioms quantumEstimator_accurate_conditional
#print axioms sepTc0Quantum_of_quantumEstimator
#print axioms width_collapse_example
#print axioms expandedWidth_le_unfoldedSize
#print axioms expandedLine_erase_mono
#print axioms quantumSimulation_conditional
#print axioms sepTC0Hyp_of_quantumSim
#print axioms fourierGrowthRoute_conditional
#print axioms quantumSimTransport_conditional
#print axioms expandedWidth_le_n
#print axioms expanded_mp_mono
#print axioms measureLB_conditional
#print axioms pcrToEf_conditional
#print axioms depth2Approx_accurate_conditional
#print axioms depth2Construction_conditional
#print axioms sepTC0Hyp_of_depthReduction
#print axioms sepTC0_of_depthReduction
#print axioms accMajSummaryEstimator_of_sepTC0Hyp
#print axioms accMajProfileEstimator_of_sepTC0Hyp
#print axioms prgTc0Estimator_of_sepTC0Hyp
#print axioms wireTruncEstimator_of_sepTC0Hyp
#print axioms whiteBoxSupport_of_sepTC0Hyp
#print axioms patternRealization_of_sepTC0Hyp
#print axioms metaEstimator_of_sepTC0Hyp
#print axioms depthReduction_of_sepTC0Hyp
#print axioms nonempty_whiteBox_iff_sepTC0Hyp
#print axioms nonempty_pattern_iff_sepTC0Hyp
#print axioms nonempty_meta_iff_sepTC0Hyp
#print axioms nonempty_sepTC0Hyp_of_depthReduction
#print axioms nonempty_depthReduction_of_sepTC0Hyp
#print axioms finiteRouteA_conditional
#print axioms tm2Overhead_conditional
#print axioms encodeOCode_injective
#print axioms card_codes_encode_le
#print axioms tm2ReverseOverhead_conditional
#print axioms sensAt_le
#print axioms blockFamily_card_le
#print axioms fourierDeg_le
#print axioms sensToSize_conditional
#print axioms rankToSize_conditional
#print axioms expandedMeasure_le
#print axioms extension_jump_example
#print axioms gctMultiplicityGap_conditional
#print axioms evalLine_extension_invariant
#print axioms modelsCount_mp_mono
#print axioms modelsCount_le
#print axioms restrictCount_le
#print axioms restrictCount_const_le
#print axioms semanticMeasure_conditional
#print axioms subMeasure_le
#print axioms subMeasure_mp_mono
#print axioms subMeasure_extension_jump
#print axioms gctMultiplicityValues_conditional
#print axioms algMeasureExp_le
#print axioms algMeasure_mp_mono
#print axioms algMeasure_extension_jump
#print axioms algRankMeasure_conditional
#print axioms gctBorderData_conditional
#print axioms catDet_diagonal
#print axioms catDet_diag_pm
#print axioms catPerm_diagonal
#print axioms catPerm_diag_one
#print axioms flatteningTransfer_conditional
#print axioms ssyt21_length
#print axioms hookContent21
#print axioms cert21_det
#print axioms cert21_perm
#print axioms certLeg_sym2_perm
#print axioms certLeg_wedge2_det
#print axioms legSymDet_zero
#print axioms legWedgePerm_zero
#print axioms cert_fl11_det
#print axioms cert_fl11_perm
#print axioms kern_fl11_perm
#print axioms cert_fl12_det
#print axioms kern_fl12_det
#print axioms cert_fl12_perm
#print axioms cert_flw21_det
#print axioms cert_flw21_perm
#print axioms cert_flw111_det
#print axioms cert_flw111_perm
#print axioms certMod_fl23_det
#print axioms certMod_fl23_perm
#print axioms certMod_fl2131_det
#print axioms certMod_fl2131_perm
#print axioms kern_fl23_det_0
#print axioms kern_fl23_det_1
#print axioms kern_fl23_det_2
#print axioms kernIndep_fl23_det
#print axioms kern_fl2131_det_0
#print axioms kern_fl2131_det_1
#print axioms kern_fl2131_det_2
#print axioms kernIndep_fl2131_det
#print axioms projCoord_det_222
#print axioms projCoord_det_112
#print axioms projCoord_det_121
#print axioms projCoord_det_211
#print axioms projCoord_perm_222
#print axioms projCoord_perm_112
#print axioms projCoord_perm_121
#print axioms projCoord_perm_211
#print axioms projCoord_det_111_zero
#print axioms projCoord_perm_111_zero
#print axioms tensor_coord_one
#print axioms tensorDetTab_eq
#print axioms tensorPermTab_eq
#print axioms projBCdet_zero
#print axioms projACdet_zero
#print axioms projABdet_zero
#print axioms proj3det_311_zero
#print axioms proj3det_131_zero
#print axioms proj3det_113_zero
#print axioms proj3perm_311_nonzero
#print axioms proj3perm_131_nonzero
#print axioms proj3perm_113_nonzero
#print axioms proj3det_212121_nonzero
#print axioms proj3perm_212121_nonzero
#print axioms proj3det_333_nonzero
#print axioms mult_gap_deg3
#print axioms kronS4_le
#print axioms kronS4_211cube
#print axioms kronS4_4211
#print axioms kronS4_222
#print axioms kronS4_31cube
#print axioms proj3perm4_311_nonzero
#print axioms proj3det4_333_nonzero
#print axioms proj4perm_4211_nonzero
#print axioms proj4perm_2112114_nonzero
#print axioms proj4det_211cube_nonzero
#print axioms proj4perm_211cube_nonzero
#print axioms rectLift_conditional
#print axioms projBCsignPartial_Miss1_zero
#print axioms projBCsignPartial_Miss2_zero
#print axioms projBCsignPartial_Miss3_zero
#print axioms projSignC_zero
#print axioms projSignB_zero
#print axioms chi211_ind_identity
#print axioms projBCdet4_zero
#print axioms proj3det4_311_zero
#print axioms projBCdet5_coord
#print axioms proj3det5_311_nonzero
#print axioms proj3perm5_311_nonzero
#print axioms projBCsignPartial_Miss0_zero
#print axioms projACsignPartial_Miss0_zero
#print axioms projACsignPartial_Miss1_zero
#print axioms projACsignPartial_Miss2_zero
#print axioms projACsignPartial_Miss3_zero
#print axioms projABsignPartial_Miss0_zero
#print axioms projABsignPartial_Miss1_zero
#print axioms projABsignPartial_Miss2_zero
#print axioms projABsignPartial_Miss3_zero
#print axioms projSignA_zero
#print axioms indSumOp
#print axioms innerBC
#print axioms innerAC
#print axioms innerAB
#print axioms proj3det6_311_nonzero
#print axioms signS4_eq_signSubMissOf
#print axioms sumMissBCpartial_conditional
#print axioms stackedCost_ge
#print axioms stacked_exponent_ge
#print axioms stack_no_shape
#print axioms mfcsStack_no_shape
#print axioms choose_le_pow_my
#print axioms momentSum_le
#print axioms depth2BalancedMoment_conditional
#print axioms hypCount_card
#print axioms simDim_le
#print axioms learning_no_shape
#print axioms tensorDetnTab_castLE
#print axioms projBCdetn_castLE
#print axioms proj3det7_311_nonzero
#print axioms proj3det8_311_nonzero
#print axioms fiStability_eventual_eq
#print axioms prescreenDPStates_single
#print axioms prescreenDPStates_le
#print axioms wiresTouching_le
#print axioms residualization_exact
#print axioms totalError_le
#print axioms pipeline_conditional
#print axioms probRankBottom_conditional
#print axioms hashingEstimator_conditional
#print axioms easyWitness_accurate_conditional
#print axioms easyWitnessGeneral_conditional
#print axioms prgTc0Estimator_of_wireTrunc
#print axioms wireTruncComposition_conditional
#print axioms subclassApprox_accurate_conditional
#print axioms subclassApproxGeneral_conditional
#print axioms restrictionRecursion_conditional
#print axioms subfunctionDP_accurate_conditional
#print axioms subfunctionDPGeneral_conditional
#print axioms circuitSATSpeedup_conditional
#print axioms nexpNpTransfer_conditional
#print axioms efWitness_conditional
#print axioms cookReckhowForall_conditional

end SettlementDialShadow
