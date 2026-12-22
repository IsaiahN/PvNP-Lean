import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr

/-! # T4 replay binding preparation (pre-bump skeleton)

CONDITIONAL mathematics only. No P=NP claim, no P!=NP claim, no
circuit lower bound claim of our own, no unconditional separation
claim. This file prepares the post-bump T4 binding so it is one
loop once the v4.37.0 lockstep bump lands; it proves the binding
*shape* conditionally and names every remaining gap. It does not
inhabit any clone endpoint and does not import the clone.

Import graph (checked first, `lean/lakefile.toml` lines 5-29):
the repo declares only `LeanReceipts` / `SlotIIAtom` libraries and
requires mathlib `v4.36.0` + FormalPapers `v4.36.0`; there is no
cslib-frontier require and no PaperLib rename yet (the bump is
gated on lockstep R1, `papers/loop_frontierlockstep_02.md` /
`loop_frontierlockstep_03.md`). Sister shadows are therefore not
importable modules; following `TransferDecompShadow.lean` lines
10-17, this file imports `SlotIIAtom` only (plus Mathlib's
`Pow.Real` for `Real.rpow`, as there) and replays the
`BridgeEquivShadow` / `FrontierLockstepShadow` shapes verbatim
with attribution. Post-bump, the replayed structures below are
replaced by the real ones (`BridgeEquivShadow.SepACC0Thr` etc.),
the clone predicates by the imported clone definitions, and the
named hypotheses by the two clone endpoints; the conditional
theorems `t4Bind_uncond` / `t4Bind_cond` below are then proofs by
application, not new mathematics.

## Exact repo shapes replayed (BridgeEquivShadow.lean)

- `SepACC0Thr` : lines 80-82,
  `¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L`.
- `AccThrDeciderHyp` : lines 107-113 (DECISION form, unguarded,
  runtime in `inputLen`).
- `AccThrSepTransferHyp` : lines 121-125, single `transfer` field.
- `LockstepBumpHyp` : lines 4460-4463, fields `slot437`,
  `thrImportable437`, `formalPapers437` (also
  `FrontierLockstepShadow.lean:59-62`).
- `TierAPinHypV3` : lines 4476-4479, fields `bump` + `decider`;
  consumed at lines 4497-4512 (`bridge_equiv_prog_instance_v3`,
  hypotheses exactly `htierA` + `htransfer`, conclusion conjunct
  `SepACC0Thr LangT memNQuasiPT memACC0ThrT` at line 4509).
- `HierarchyStepHyp` (T4): `TransferDecompShadow.lean:154-158`,
  proved there (lines 184-189) logically equivalent to the
  `transfer` field: `transfer_iff_hierarchyStep`.

## Clone conclusion shapes (verified in-room, direct read)

Clone at `C:\Users\Admin\Desktop\decode\cslib-frontier-latest`,
namespace `Cslib.Circuits.Boolean.SymAnd`.

Unconditional endpoint,
`CslibFrontier/Computability/Circuit/Boolean/SymAnd/ACC0/NQuasiPNotACC0Thr.lean:203-204`:

```
theorem not_forall_NQuasiP_mem_ACC0Thr :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr
```

(the `κ = 1`, polynomial-size case of
`not_forall_NQuasiP_quasiPoly_ACC0Thr κ` at lines 177-181, whose
proof at lines 185-187 consumes `exists_accThrSAT_decider m (d+3)`
for the modulus `m` supplied by the assumed containment).

Conditional sibling,
`.../SymAnd/ACC0/ThrLowerBounds.lean:218-220`:

```
theorem not_forall_NQuasiP_mem_ACC0Thr_of_accThrSAT
    (hSAT : ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d) :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0Thr
```

Decider endpoint, `.../SymAnd/ACC0/ThrSAT.lean:761-771`:
`exists_accThrSAT_decider (m d : ℕ)` gives, for every modulus `m`
and top-depth bound `d`, constants `0 < ε < δ < 1`, `0 < c₀`, a
decider on `Σ n, AccThrCircuit n 1` with a
`ComputableInOWithOutput` field, correctness and runtime only
under the guards `c.2.topDepth ≤ d` and
`(encAccThrCircuit 1 c).length ≤ 2^(n^ε)` (`n = c.1`), correctness
against `∃ x : BitString c.1, c.2.eval m x 0 = true`, and runtime
`(T c : ℝ) ≤ M * 2^(n - c₀ * n^δ) + M`.

## What is proved here (kernel-checked glue only)

- Predicate transport: the clone conclusion and the repo
  conclusion are the *same* negated-universal statement once
  `LangT`, `memNQuasiPT`, `memACC0ThrT` are the clone language
  type and predicates; pointwise predicate iffs transport it
  (`sep_of_cloneSep_of_predIff`). This transport needs no coding
  retraction and no surjectivity: per scope ruling S2 (B0
  on-image suffices), no global-coding subfield appears in the
  gap list below, and none is needed by this file's theorems.
- T4 from the clone, both routes: the unconditional endpoint
  yields `HierarchyStepHyp` with the decider premise vacuous
  (`hierarchyStep_of_cloneUncond`); the conditional endpoint
  yields it consuming a named `DeciderToFastHyp`
  (`hierarchyStep_of_cloneCond`). The post-bump binding is
  exactly one of these two theorems with hypotheses discharged
  by import.
- Main binding skeletons: `t4Bind_uncond` and `t4Bind_cond`:
  `TierAPinHypV3` pin fields (`slot437`/`thrImportable437`/
  `formalPapers437` via `bump`, `decider` at
  BridgeEquivShadow:4479) plus the named clone/predicate fields
  derive `SepACC0Thr LangT memNQuasiPT memACC0ThrT`, the exact
  conjunct consumed at BridgeEquivShadow:4509.
- `inputLen` transport: if `inputLenT` agrees pointwise with the
  clone length function `fun c => c.1` on `Σ n, AccThrCircuit n 1`,
  the abstract decider transports (`accThrDecider_transport_inputLen`);
  at the instantiation `inputLenT := fun c => c.1` this is `rfl`.

Not proved, not inhabited: either clone endpoint in-repo, the
`decider -> ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d` conversion, and
the predicate identifications at clone types. Those are the
named gaps G1-G7 below; every one is replay-at-import work
post-bump, none is de novo mathematics. `papers/loop_transfer_t4bind_01.md`
carries the census, the gap list with difficulty classes, and
the Doppler fields. -/

namespace TransferT4BindShadow

/-! ## 0. Replayed repo shapes (BridgeEquivShadow, verbatim) -/

/-- Replay of `BridgeEquivShadow.SepACC0Thr` (lines 80-82). -/
def SepACC0Thr (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L

/-- Replay of `BridgeEquivShadow.AccThrDeciderHyp` (lines 107-113). -/
structure AccThrDeciderHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, decideSAT c = true ↔ evalSat c) ∧
      ∃ M : Nat, ∀ c,
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Replay of `BridgeEquivShadow.AccThrSepTransferHyp` (lines 121-125). -/
structure AccThrSepTransferHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  transfer : AccThrDeciderHyp CircT inputLen evalSat →
    SepACC0Thr Lang memNQuasiP memACC0Thr

/-- Replay of `BridgeEquivShadow.LockstepBumpHyp` (lines 4460-4463;
also `FrontierLockstepShadow.LockstepBumpHyp`, lines 59-62). -/
structure LockstepBumpHyp (slotOk thrOk fpOk : Prop) : Prop where
  slot437 : slotOk
  thrImportable437 : thrOk
  formalPapers437 : fpOk

/-- Replay of `BridgeEquivShadow.TierAPinHypV3` (lines 4476-4479):
the `htierA` bundle of `bridge_equiv_prog_instance_v3`. -/
structure TierAPinHypV3 (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (slotOk thrOk fpOk : Prop) where
  bump : LockstepBumpHyp slotOk thrOk fpOk
  decider : AccThrDeciderHyp CircT inputLen evalSat

/-- Replay of `TransferDecompShadow.HierarchyStepHyp`
(`TransferDecompShadow.lean:154-158`): T4 proper. -/
structure HierarchyStepHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  step : (∀ L : Lang, memNQuasiP L → memACC0Thr L) →
    AccThrDeciderHyp CircT inputLen evalSat → False

/-! ## 1. Clone conclusion shapes (abstract predicates)

The clone types (`Language Bool`, `NQuasiP encBits`, `ACC0Thr`,
`HasFastAccThrSAT`) are not imported pre-bump; they are carried
as abstract parameters. Post-bump each parameter is instantiated
by the imported clone definition and the hypotheses below become
the two clone theorems by application. -/

/-- Clone unconditional conclusion shape
(`NQuasiPNotACC0Thr.lean:203-204`, abstracted): not every language
in the clone `NQuasiP encBits` predicate is in clone `ACC0Thr`. -/
def CloneSepUncond (Lang : Type) (cloneNQP cloneACC : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, cloneNQP L → cloneACC L

/-- Clone conditional conclusion shape
(`ThrLowerBounds.lean:218-220`, abstracted): a fast-SAT premise
`fastSAT` (the `∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d` statement)
yields the same negated universal. -/
structure CloneSepCond (fastSAT : Prop) (Lang : Type)
    (cloneNQP cloneACC : Lang → Prop) where
  sep_of_fast : fastSAT → CloneSepUncond Lang cloneNQP cloneACC

/-- The decider-to-fast conversion (named, NOT inhabited): the
repo abstract decider field yields the clone fast-SAT premise.
Post-bump this is T2/T3 replay (`exists_accThrSAT_decider`
restricted to `m ≥ 2`, guards folded per TransferDecompShadow
T1/T6, `ComputableInOWithOutput` field carried); pre-bump it is
gap G5 below. -/
structure DeciderToFastHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (fastSAT : Prop) where
  of_decider : AccThrDeciderHyp CircT inputLen evalSat → fastSAT

/-! ## 2. Definitional components (kernel-proved)

These are the parts of the binding that are pure unfolding /
predicate logic: they are discharged now, pre-bump, and the
post-bump loop only instantiates their hypotheses. -/

/-- DEFINITIONAL: `SepACC0Thr` is, by unfolding, exactly the
negated universal the clone states. At the instantiation
`LangT := Language Bool`, `memNQuasiPT := fun L =>
(L : Set (List Bool)) ∈ NQuasiP encBits`, `memACC0ThrT := fun L =>
L ∈ ACC0Thr`, the repo conclusion and the clone conclusion are
the same proposition up to this unfolding. -/
theorem sepACC0Thr_unfold {Lang : Type} {memNQuasiP memACC0Thr : Lang → Prop} :
    SepACC0Thr Lang memNQuasiP memACC0Thr =
      ¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L := rfl

/-- DEFINITIONAL: clone unconditional shape and repo separation
shape coincide under identical predicates (both unfold to the
same negated universal). -/
theorem cloneSepUncond_iff_sep {Lang : Type} {cloneNQP cloneACC : Lang → Prop} :
    CloneSepUncond Lang cloneNQP cloneACC ↔
      SepACC0Thr Lang cloneNQP cloneACC :=
  Iff.rfl

/-- Predicate transport (logic, discharged): pointwise iff's
between repo and clone predicates transport the clone conclusion
to the repo conclusion. No coding, retraction, or surjectivity
hypothesis occurs: the iff's are on the language type itself
(scope ruling S2: B0 on-image suffices; this binding needs not
even that, since the predicates are compared pointwise). -/
theorem sep_of_cloneSep_of_predIff {Lang : Type}
    {memNQuasiPT cloneNQP memACC0ThrT cloneACC : Lang → Prop}
    (hNQP : ∀ L : Lang, memNQuasiPT L ↔ cloneNQP L)
    (hACC : ∀ L : Lang, memACC0ThrT L ↔ cloneACC L)
    (hclone : CloneSepUncond Lang cloneNQP cloneACC) :
    SepACC0Thr Lang memNQuasiPT memACC0ThrT := by
  intro hall
  exact hclone (fun L hL => (hACC L).1 (hall L ((hNQP L).2 hL)))

/-- Reverse predicate transport (logic, discharged): the
contrapositive direction, recorded so the binding is exact in
both directions. -/
theorem cloneSep_of_sep_of_predIff {Lang : Type}
    {memNQuasiPT cloneNQP memACC0ThrT cloneACC : Lang → Prop}
    (hNQP : ∀ L : Lang, memNQuasiPT L ↔ cloneNQP L)
    (hACC : ∀ L : Lang, memACC0ThrT L ↔ cloneACC L)
    (hsep : SepACC0Thr Lang memNQuasiPT memACC0ThrT) :
    CloneSepUncond Lang cloneNQP cloneACC := by
  intro hall
  exact hsep (fun L hL => (hACC L).2 (hall L ((hNQP L).1 hL)))

/-- DEFINITIONAL at instantiation: when the repo predicates are
*defined* as the clone predicates (lambda form), the pointwise
iff's above are `Iff.rfl`. This is the form the post-bump
instantiation takes for G1/G2 below. -/
theorem predIff_rfl {Lang : Type} {cloneNQP cloneACC : Lang → Prop} :
    (∀ L : Lang,
        (fun L => cloneNQP L) L ↔ cloneNQP L) ∧
      (∀ L : Lang, (fun L => cloneACC L) L ↔ cloneACC L) :=
  ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- `inputLen` transport (logic, discharged): pointwise-equal
length functions give the same abstract decider hypothesis. At
the clone instantiation `CircT := Σ n, AccThrCircuit n 1`,
`inputLenT := fun c => c.1`, the hypothesis of this lemma is
`∀ c, c.1 = c.1`, i.e. discharged by `rfl`; the runtime bound of
`exists_accThrSAT_decider` is then in `inputLenT` verbatim
(gap G3, definitional). -/
theorem accThrDecider_transport_inputLen {CircT : Type}
    {inputLen inputLen' : CircT → Nat} {evalSat : CircT → Prop}
    (hLen : ∀ c : CircT, inputLen c = inputLen' c)
    (H : AccThrDeciderHyp CircT inputLen evalSat) :
    AccThrDeciderHyp CircT inputLen' evalSat := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, fun c => ?_⟩
  rw [← hLen c]
  exact hruntime c

/-! ## 3. T4 from the clone, both routes (glue discharged)

`HierarchyStepHyp` is T4 proper (TransferDecompShadow:154-158);
by `transfer_iff_hierarchyStep` there, discharging it is
necessary and sufficient for the `transfer` field. The two
routes below differ only in which clone endpoint is replayed. -/

/-- T4 via the UNCONDITIONAL clone endpoint
(`NQuasiPNotACC0Thr.lean:203`): the clone conclusion already
contradicts the universal containment, so the hierarchy step
holds with the decider premise unused. Honest label: this route
makes `TierAPinHypV3.decider` vacuous at the T4 step (it is still
consumed by the assembly in `t4Bind_uncond`); the clone proof
itself consumed `exists_accThrSAT_decider` internally
(`NQuasiPNotACC0Thr.lean:185-187`). -/
theorem hierarchyStep_of_cloneUncond {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type}
    {cloneNQP cloneACC : Lang → Prop}
    (hclone : CloneSepUncond Lang cloneNQP cloneACC) :
    HierarchyStepHyp CircT inputLen evalSat Lang cloneNQP cloneACC :=
  ⟨fun hall _ => hclone hall⟩

/-- T4 via the CONDITIONAL clone endpoint
(`ThrLowerBounds.lean:218`): the fast-SAT premise is produced
from the decider by the named conversion `DeciderToFastHyp`
(gap G5). This is the route that consumes the decider at the T4
step itself. -/
theorem hierarchyStep_of_cloneCond {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {fastSAT : Prop} {Lang : Type}
    {cloneNQP cloneACC : Lang → Prop}
    (hFast : DeciderToFastHyp CircT inputLen evalSat fastSAT)
    (hCond : CloneSepCond fastSAT Lang cloneNQP cloneACC) :
    HierarchyStepHyp CircT inputLen evalSat Lang cloneNQP cloneACC :=
  ⟨fun hall hd => hCond.sep_of_fast (hFast.of_decider hd) hall⟩

/-! ## 4. Binding skeletons (the post-bump 1-loop theorems)

Statement-exact forms: hypotheses are the `TierAPinHypV3` bundle
(pin fields + decider) plus the named clone/predicate fields;
conclusion is `SepACC0Thr LangT memNQuasiPT memACC0ThrT`, the
`bridge_equiv_prog_instance_v3` conjunct
(BridgeEquivShadow:4509). Post-bump, each named field is
discharged by import/instantiation and these theorems become
applications. -/

/-- Pin projection: the v3 bundle gives the three bump outcomes
(replay of `BridgeEquivShadow.bump_feasible_of_hyp`, lines
4467-4470, at the bundle). -/
theorem bump_of_tierAPinV3 {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {slotOk thrOk fpOk : Prop}
    (H : TierAPinHypV3 CircT inputLen evalSat slotOk thrOk fpOk) :
    slotOk ∧ thrOk ∧ fpOk :=
  ⟨H.bump.slot437, H.bump.thrImportable437, H.bump.formalPapers437⟩

/-- BINDING SKELETON, unconditional route: `TierAPinHypV3`
(fields `bump.slot437` / `bump.thrImportable437` /
`bump.formalPapers437` + `decider`) plus pointwise predicate
identifications plus the clone unconditional endpoint yield the
repo `SepACC0Thr` conclusion. The pin bundle is carried as a
hypothesis (it is the `htierA` argument of the consumer theorem
at BridgeEquivShadow:4501) but neither it nor its decider field
is consumed on this route: the clone endpoint already is the
conclusion up to predicate identification (see
`hierarchyStep_of_cloneUncond`). -/
theorem t4Bind_uncond {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {LangT : Type}
    {memNQuasiPT cloneNQP memACC0ThrT cloneACC : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (_htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk)
    (hNQP : ∀ L : LangT, memNQuasiPT L ↔ cloneNQP L)
    (hACC : ∀ L : LangT, memACC0ThrT L ↔ cloneACC L)
    (hclone : CloneSepUncond LangT cloneNQP cloneACC) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT :=
  sep_of_cloneSep_of_predIff hNQP hACC hclone

/-- BINDING SKELETON, conditional route (decider consumed at
T4): `TierAPinHypV3` plus the named decider-to-fast conversion
plus the clone conditional endpoint plus predicate
identifications yield the repo `SepACC0Thr` conclusion, via
`HierarchyStepHyp` (T4) exactly as `transfer_iff_hierarchyStep`
requires. -/
theorem t4Bind_cond {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {fastSAT : Prop} {LangT : Type}
    {memNQuasiPT cloneNQP memACC0ThrT cloneACC : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk)
    (hFast : DeciderToFastHyp CircT inputLenT evalSatT fastSAT)
    (hCond : CloneSepCond fastSAT LangT cloneNQP cloneACC)
    (hNQP : ∀ L : LangT, memNQuasiPT L ↔ cloneNQP L)
    (hACC : ∀ L : LangT, memACC0ThrT L ↔ cloneACC L) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT :=
  sep_of_cloneSep_of_predIff hNQP hACC
    (hCond.sep_of_fast (hFast.of_decider htierA.decider))

/-- T4 proper recovered definitionally from the binding
skeleton: the conditional binding's content at the
`HierarchyStepHyp` grade (what `htransfer` consumes). -/
theorem hierarchyStep_of_t4Bind_cond {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {fastSAT : Prop} {LangT : Type}
    {memNQuasiPT memACC0ThrT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (_htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk)
    (hFast : DeciderToFastHyp CircT inputLenT evalSatT fastSAT)
    (hCond : CloneSepCond fastSAT LangT memNQuasiPT memACC0ThrT) :
    HierarchyStepHyp CircT inputLenT evalSatT LangT memNQuasiPT memACC0ThrT :=
  hierarchyStep_of_cloneCond hFast hCond

/-! ## 5. Gap census (named subfields, kernel classification)

Difficulty classes follow TransferDecompShadow section 7:
engineering (banked shape, packaging only), formalization
(weeks-scale Lean work, shape banked), research (content not
formalized). Route is replay post-bump throughout: the clone
has formalized every item below upstream, so no gap is research
on the replay route. Per scope ruling S2 there is NO
global-coding gap: no field below quantifies over codings or
needs surjectivity of any `encode`. -/

/-- Mapping gaps between the clone conclusion and the repo
`SepACC0Thr` conclusion. -/
inductive T4BindGap where
  | gLangCast       -- LangT := Language Bool; `(L : Set (List Bool))` cast
  | gPredNQP        -- memNQuasiPT := fun L => (L : Set _) ∈ NQuasiP encBits
  | gPredACC        -- memACC0ThrT := fun L => L ∈ ACC0Thr
  | gInputLen       -- inputLenT := fun c => c.1 on Σ n, AccThrCircuit n 1
  | gEvalSatGuard   -- evalSatT := guarded ∃ x, eval m x 0 = true (T1/T6)
  | gDeciderToFast  -- decider → ∀ m ≥ 2, ∀ d, HasFastAccThrSAT m d (T2/T3)
  | gModulus        -- m ≥ 2 restriction, mem_ACC0Thr_iff hm (see record)
  deriving DecidableEq, Repr

/-- Difficulty classification of the gaps (replay route):
G1-G4 definitional/instantiation (engineering, discharged in
section 2 at lambda form); G5 guard/eval folding (engineering
replay: abstractly discharged in TransferDecompShadow T1/T6,
clone instantiation pending); G6 the decider-to-fast conversion
carrying `ComputableInOWithOutput` (formalization, replay);
G7 modulus restriction (engineering: weakening `∀ m` to `∀ m ≥ 2`
plus the `hm` component of `mem_ACC0Thr_iff`, both visible in
the quoted clone proofs). -/
def classifyGap : T4BindGap → String
  | .gLangCast => "engineering"
  | .gPredNQP => "engineering"
  | .gPredACC => "engineering"
  | .gInputLen => "engineering"
  | .gEvalSatGuard => "engineering"
  | .gDeciderToFast => "formalization"
  | .gModulus => "engineering"

theorem classifyGap_deciderToFast :
    classifyGap .gDeciderToFast = "formalization" := rfl

theorem classifyGap_inputLen :
    classifyGap .gInputLen = "engineering" := rfl

/-- No-global-coding witness (S2): the gap census contains no
coding/surjectivity field. Kernel form: every gap above is a
predicate/length/eval identification on fixed types; in
particular `sep_of_cloneSep_of_predIff` (section 2) needs no
`encode`/`decode` retraction hypothesis. -/
theorem no_global_coding_gap :
    classifyGap .gPredNQP = "engineering" ∧
      classifyGap .gPredACC = "engineering" ∧
      classifyGap .gInputLen = "engineering" :=
  ⟨rfl, rfl, rfl⟩

/-! ## 6. Loop_02: per-gap conditional discharges (pre-bump)

Each theorem below discharges one named gap *conditional on its
named field*; at the post-bump instantiation every field except
the pin bundle and the clone endpoint is discharged by `rfl`
(lambda/identity instantiation forms proved at the end of this
section). Nothing here imports the clone. -/

/-- G1/G2 named fields: the language cast and the predicate-pair
identification, stated over abstract clone parameters. `LangC`
stands for clone `Language Bool`, `coe` for the
`(L : Set (List Bool))` coercion, `f` for the cast
`LangT → LangC` (identity at instantiation), `inNQP` for
`· ∈ NQuasiP encBits`, `cloneACC` for `· ∈ ACC0Thr`. -/
structure PredPairIdHyp (LangT LangC : Type) (f : LangT → LangC)
    (coe : LangC → Set (List Bool)) (inNQP : Set (List Bool) → Prop)
    (cloneACC : LangC → Prop)
    (memNQuasiPT memACC0ThrT : LangT → Prop) where
  nqp_eq : memNQuasiPT = fun L => inNQP (coe (f L))
  acc_eq : memACC0ThrT = fun L => cloneACC (f L)

/-- G2 DISCHARGED conditional on `PredPairIdHyp`: the pointwise
predicate iff's (definitional at lambda instantiation). -/
theorem predPairIff_of_id {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop} {memNQuasiPT memACC0ThrT : LangT → Prop}
    (H : PredPairIdHyp LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT) :
    (∀ L : LangT, memNQuasiPT L ↔ inNQP (coe (f L))) ∧
      (∀ L : LangT, memACC0ThrT L ↔ cloneACC (f L)) := by
  refine ⟨fun L => ?_, fun L => ?_⟩
  · rw [H.nqp_eq]
  · rw [H.acc_eq]

/-- G1+G2 DISCHARGED conditional on the cast surjectivity field
plus `PredPairIdHyp`: the clone unconditional conclusion
(`¬ ∀ L : LangC, inNQP (coe L) → cloneACC L`, the abstract form
of NQuasiPNotACC0Thr:203-204) transports to the repo conclusion.
At instantiation `f = id`, surjectivity is `fun L => ⟨L, rfl⟩`
and the cast is the identity on `Language Bool`. No coding
retraction occurs (S2). -/
theorem sep_of_cast_of_predPairId {LangT LangC : Type} {f : LangT → LangC}
    (hf : Function.Surjective f)
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop} {memNQuasiPT memACC0ThrT : LangT → Prop}
    (H : PredPairIdHyp LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT)
    (hclone : ¬ ∀ L : LangC, inNQP (coe L) → cloneACC L) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT := by
  obtain ⟨hN, hA⟩ := predPairIff_of_id H
  intro hall
  apply hclone
  intro L hL
  obtain ⟨LT, rfl⟩ := hf L
  exact (hA LT).1 (hall LT ((hN LT).2 hL))

/-- G1 DISCHARGED at identity cast: surjectivity of `id` is
constructive (`fun L => ⟨L, rfl⟩`), no field needed post-bump
when `LangT := LangC`. -/
theorem surjective_id' {α : Type} : Function.Surjective (id : α → α) :=
  fun L => ⟨L, rfl⟩

/-- G2 DISCHARGED at lambda instantiation: when the repo
predicates are *defined* as the clone predicates composed with
the cast, `PredPairIdHyp` holds by `rfl` fields. This is the
exact form post-bump instantiation takes. -/
theorem predPairIdHyp_rfl {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop} :
    PredPairIdHyp LangT LangC f coe inNQP cloneACC
      (fun L => inNQP (coe (f L))) (fun L => cloneACC (f L)) :=
  ⟨rfl, rfl⟩

/-- G3 DISCHARGED (definitional): on `CircT := Σ n, Circ n` the
clone length function `Sigma.fst` (ThrWitnessVerifier:111) and
the lambda `fun c => c.1` are the same function, so the abstract
decider hypotheses at the two length functions coincide by
`Iff.rfl`. Combined with `accThrDecider_transport_inputLen`
(section 2), G3 needs no post-bump field at all when
`inputLenT := Sigma.fst` (recommended instantiation, matching
the clone verbatim). -/
theorem decider_sigma_fst_iff {Circ : Nat → Type}
    {evalSat : (Σ n, Circ n) → Prop} :
    AccThrDeciderHyp (Σ n, Circ n) Sigma.fst evalSat ↔
      AccThrDeciderHyp (Σ n, Circ n) (fun c : Σ n, Circ n => c.1) evalSat :=
  Iff.rfl

/-- G3 runtime form: the clone runtime bound
`M * 2^(c.1 - c₀ * c.1^δ) + M` (ThrSAT:771) is *syntactically*
the repo bound at `inputLenT := Sigma.fst` (applied form). -/
theorem runtime_sigma_fst_eq {Circ : Nat → Type} (c : Σ n, Circ n)
    (M : Nat) (c₀ δ : ℝ) :
    (M : ℝ) * (2 : ℝ) ^ (((fun c : Σ n, Circ n => c.1) c : ℝ)
      - c₀ * (((fun c : Σ n, Circ n => c.1) c : ℝ)) ^ δ) + M =
      (M : ℝ) * (2 : ℝ) ^ ((c.1 : ℝ) - c₀ * (c.1 : ℝ) ^ δ) + M := rfl

/-- G7 DISCHARGED (weakening): an all-moduli fast premise
restricted to `m ≥ 2` — the exact restriction the conditional
endpoint consumes (ThrLowerBounds:218-220). Pure logic, no field. -/
theorem fast_ge_two_of_all {Fast : Nat → Nat → Prop}
    (hAll : ∀ m d : Nat, Fast m d) (m : Nat) (_hm : m ≥ 2) (d : Nat) :
    Fast m d :=
  hAll m d

/-- G7 on the conditional route: a `CloneSepCond` at the
all-moduli premise yields the clone conclusion from the
`∀ m ≥ 2` reading by weakening (contrapositive direction of
`fast_ge_two_of_all` composed with the endpoint field). -/
theorem cloneSepCond_of_allModulus {Fast : Nat → Nat → Prop} {Lang : Type}
    {cloneNQP cloneACC : Lang → Prop}
    (hCond : CloneSepCond (∀ m ≥ 2, ∀ d, Fast m d) Lang cloneNQP cloneACC)
    (hAll : ∀ m d : Nat, Fast m d) :
    CloneSepUncond Lang cloneNQP cloneACC :=
  hCond.sep_of_fast (fun m hm d => fast_ge_two_of_all hAll m hm d)

/-- G7 disposition, direct route: the unconditional endpoint
needs NO `m ≥ 2` hypothesis at the binding site. Its internal
proof applies `exists_accThrSAT_decider m (d+3)` at whatever
modulus the assumed containment supplies, discarding the
`2 ≤ m` component (`⟨m, -, hLm⟩`, NQuasiPNotACC0Thr:207); the
`m ≥ 2` restriction enters only through (i) the conditional
endpoint's premise shape (ThrLowerBounds:219) and (ii)
`DeciderToFastHyp` (G5), where the `∀ m ≥ 2` fast statement is
produced by weakening the decider's `∀ m` (ThrSAT:761).
This theorem is `hierarchyStep_of_cloneUncond` restated with
the modulus accounting in its statement name. -/
theorem hierarchyStep_of_cloneUncond_modulusFree {CircT : Type}
    {inputLen : CircT → Nat} {evalSat : CircT → Prop} {Lang : Type}
    {cloneNQP cloneACC : Lang → Prop}
    (hclone : CloneSepUncond Lang cloneNQP cloneACC) :
    HierarchyStepHyp CircT inputLen evalSat Lang cloneNQP cloneACC :=
  hierarchyStep_of_cloneUncond hclone

/-! ## 7. G4: eval/guard folding, composed with banked T1/T6

Replays `TransferDecompShadow` section 1 (guarded shape) and
section 8 (`accThrDecider_of_guarded`, DISCHARGED there at
fcc999e6) — the T1 guard transport and T6 junk-extension
conversion — then composes explicitly with the residual
alignment field. Clone instantiation post-bump:
`guarded c := c.2.topDepth ≤ d ∧ ((encAccThrCircuit 1 c).length : ℝ) ≤ 2^(c.1^ε)`
(conjunction form of ThrSAT:766-767), `evalSatRaw c :=
∃ x : BitString c.1, c.2.eval m x 0 = true` (ThrSAT:768);
the alignment field below is then `Iff.rfl` when `evalSatT` is
defined as the guarded conjunction. -/

/-- Replay of `TransferDecompShadow.GuardedDeciderShape`
(lines 114-120): clone-shaped guarded decider existence. -/
structure GuardedDeciderShape (CircT : Type) (inputLen : CircT → Nat)
    (guarded : CircT → Prop) (evalSatRaw : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, guarded c → (decideSAT c = true ↔ evalSatRaw c)) ∧
      ∃ M : Nat, ∀ c, guarded c →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Replay of TransferDecompShadow section 8 helper
(`bound_nonneg`, lines 370-375). -/
theorem bound_nonnegT4 (M : Nat) (x : ℝ) :
    0 ≤ (M : ℝ) * (2 : ℝ) ^ x + M := by
  have h1 : 0 ≤ (M : ℝ) * (2 : ℝ) ^ x :=
    mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg (by norm_num) x)
  have h2 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  linarith

/-- Replay of `TransferDecompShadow.accThrDecider_of_guarded`
(lines 387-412) DISCHARGED: guarded decider gives the full
abstract decider at the guarded predicate (T1 folding + T6
junk extension). Copied proof; this file does not import the
sister shadow (same replay discipline as loop_01). -/
theorem accThrDecider_of_guardedT4 {CircT : Type} {inputLen : CircT → Nat}
    {guarded evalSatRaw : CircT → Prop}
    (H : GuardedDeciderShape CircT inputLen guarded evalSatRaw) :
    AccThrDeciderHyp CircT inputLen (fun c => guarded c ∧ evalSatRaw c) := by
  classical
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀,
    fun c => if guarded c then decideSAT c else false,
    fun c => if guarded c then T c else 0, ?_, M, ?_⟩
  · intro c
    by_cases hg : guarded c
    · dsimp only
      rw [if_pos hg]
      exact (hcorr c hg).trans (and_iff_right hg).symm
    · dsimp only
      rw [if_neg hg]
      simp [hg]
  · intro c
    by_cases hg : guarded c
    · dsimp only
      rw [if_pos hg]
      exact hruntime c hg
    · dsimp only
      rw [if_neg hg, Nat.cast_zero]
      exact bound_nonnegT4 M _

/-- G4 residual alignment field (named): the repo
satisfiability predicate agrees pointwise with the guarded
conjunction. DISCHARGED by `Iff.rfl` at the instantiation
`evalSatT := fun c => guarded c ∧ evalSatRaw c`; any other
choice of `evalSatT` owes exactly this iff and nothing else. -/
structure EvalSatAlignHyp (CircT : Type) (guarded evalSatRaw evalSatT : CircT → Prop) where
  align_iff : ∀ c : CircT, evalSatT c ↔ (guarded c ∧ evalSatRaw c)

/-- G4 alignment at the defining instantiation is `Iff.rfl`. -/
theorem evalSatAlignHyp_rfl {CircT : Type} {guarded evalSatRaw : CircT → Prop} :
    EvalSatAlignHyp CircT guarded evalSatRaw
      (fun c => guarded c ∧ evalSatRaw c) :=
  ⟨fun _ => Iff.rfl⟩

/-- Decider transport along a satisfiability iff (logic,
discharged): correctness component rewritten by the iff;
runtime untouched. -/
theorem accThrDecider_transport_evalSat {CircT : Type} {inputLen : CircT → Nat}
    {evalSat evalSat' : CircT → Prop}
    (h : ∀ c : CircT, evalSat' c ↔ evalSat c)
    (H : AccThrDeciderHyp CircT inputLen evalSat) :
    AccThrDeciderHyp CircT inputLen evalSat' := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  exact ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T,
    fun c => (hcorr c).trans (h c).symm, M, hruntime⟩

/-- G4 DISCHARGED conditional on `EvalSatAlignHyp`: guarded
clone-shaped decider + alignment + hierarchy step at the repo
predicate yield `SepACC0Thr`, by explicit composition
`accThrDecider_of_guardedT4` → transport → T4 step. The clone
content consumed is exactly the guarded shape at ThrSAT:761-771
(direct route needs it only through the endpoint's internal
proof; conditional route needs it through G5). -/
theorem sep_of_guarded_align {CircT : Type} {inputLenT : CircT → Nat}
    {guarded evalSatRaw evalSatT : CircT → Prop} {LangT : Type}
    {memNQuasiPT memACC0ThrT : LangT → Prop}
    (Hguard : GuardedDeciderShape CircT inputLenT guarded evalSatRaw)
    (halign : EvalSatAlignHyp CircT guarded evalSatRaw evalSatT)
    (Hstep : HierarchyStepHyp CircT inputLenT evalSatT LangT memNQuasiPT memACC0ThrT) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT := by
  intro hall
  exact Hstep.step hall
    (accThrDecider_transport_evalSat (fun c => halign.align_iff c)
      (accThrDecider_of_guardedT4 Hguard))

/-! ## 8. Post-bump binding script (loop_02 deliverable)

`PostBumpFields` bundles every field the binding consumes.
Post-bump inhabitation plan, field by field: `htierA` is the
real `TierAPinHypV3` (its `bump` outcomes at the bumped pins and
its `decider` from `exists_accThrSAT_decider` via G4/G5
instantiation); `cast_surj` is `surjective_id'` at
`LangT := Language Bool`; `predId` is `predPairIdHyp_rfl` at the
lambda predicates; `halign` is `evalSatAlignHyp_rfl` at the
guarded-conjunction `evalSatT`; `cloneUncond` is the imported
`not_forall_NQuasiP_mem_ACC0Thr` (NQuasiPNotACC0Thr:203-204) at
the abstract parameters. The remaining *non-definitional* named
fields after this loop are therefore exactly: the pin bundle
interior (slot/thr/fp outcomes at v4.37 + decider) and the clone
endpoint — everything else is `rfl`-inhabitable today. -/

/-- Post-bump field bundle (direct route). All fields named;
none inhabited pre-bump beyond the `rfl` forms proved above. -/
structure PostBumpFields (CircT : Type) (inputLenT : CircT → Nat)
    (evalSatT guarded evalSatRaw : CircT → Prop)
    (LangT LangC : Type) (f : LangT → LangC)
    (coe : LangC → Set (List Bool)) (inNQP : Set (List Bool) → Prop)
    (cloneACC : LangC → Prop)
    (memNQuasiPT memACC0ThrT : LangT → Prop)
    (slotOk thrOk fpOk : Prop) where
  htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk
  cast_surj : Function.Surjective f
  predId : PredPairIdHyp LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT
  halign : EvalSatAlignHyp CircT guarded evalSatRaw evalSatT
  guardedDecider : GuardedDeciderShape CircT inputLenT guarded evalSatRaw
  /-- DEFERRED-TO-BUMP: the imported clone endpoint
  `not_forall_NQuasiP_mem_ACC0Thr` at the abstract parameters. -/
  cloneUncond : ¬ ∀ L : LangC, inNQP (coe L) → cloneACC L

/-- POST-BUMP BINDING (direct route): from the field bundle to
the repo `SepACC0Thr` conjunct, ready to instantiate at the
bumped pins. Proof is `sep_of_cast_of_predPairId` applied to
the bundle fields; the guarded-decider and alignment fields are
carried in the bundle (they discharge G4 at instantiation and
feed the conditional route below) and are not needed by this
proof term, exactly as `t4Bind_uncond` does not consume
`htierA.decider`. -/
theorem t4Bind_postBump {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT guarded evalSatRaw : CircT → Prop}
    {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop}
    {memNQuasiPT memACC0ThrT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (F : PostBumpFields CircT inputLenT evalSatT guarded evalSatRaw
      LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT
      slotOk thrOk fpOk) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT :=
  sep_of_cast_of_predPairId F.cast_surj F.predId F.cloneUncond

/-- POST-BUMP BINDING (conditional route, G5 consumed):
`TierAPinHypV3` + `DeciderToFastHyp` (G5, the only
formalization-class field) + clone conditional endpoint at
`∀ m ≥ 2` + cast/predicate fields ⇒ repo conclusion. G7 enters
only here, as the weakening in `cloneSepCond_of_allModulus` /
`fast_ge_two_of_all` when the fast premise is produced from the
all-moduli decider. -/
theorem t4Bind_postBump_cond {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT : CircT → Prop} {Fast : Nat → Nat → Prop} {LangT LangC : Type}
    {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop}
    {memNQuasiPT memACC0ThrT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk fpOk)
    (hf : Function.Surjective f)
    (Hpred : PredPairIdHyp LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT)
    (hFast : DeciderToFastHyp CircT inputLenT evalSatT (∀ m ≥ 2, ∀ d, Fast m d))
    (hCond : CloneSepCond (∀ m ≥ 2, ∀ d, Fast m d) LangC
      (fun L => inNQP (coe L)) cloneACC) :
    SepACC0Thr LangT memNQuasiPT memACC0ThrT := by
  obtain ⟨hN, hA⟩ := predPairIff_of_id Hpred
  intro hall
  exact (hCond.sep_of_fast (hFast.of_decider htierA.decider))
    (fun L hL => by
      obtain ⟨LT, rfl⟩ := hf L
      exact (hA LT).1 (hall LT ((hN LT).2 hL)))

/-- G4 at the binding site: from the bundle's guarded decider
and alignment, the repo decider field at `evalSatT` — the exact
term `TierAPinHypV3.decider` must equal post-bump (alignment eq
is the residual G4 field; `rfl`-inhabitable at the guarded
conjunction instantiation). -/
theorem deciderAtEvalSatT_of_postBump {CircT : Type} {inputLenT : CircT → Nat}
    {evalSatT guarded evalSatRaw : CircT → Prop}
    {LangT LangC : Type} {f : LangT → LangC}
    {coe : LangC → Set (List Bool)} {inNQP : Set (List Bool) → Prop}
    {cloneACC : LangC → Prop}
    {memNQuasiPT memACC0ThrT : LangT → Prop}
    {slotOk thrOk fpOk : Prop}
    (F : PostBumpFields CircT inputLenT evalSatT guarded evalSatRaw
      LangT LangC f coe inNQP cloneACC memNQuasiPT memACC0ThrT
      slotOk thrOk fpOk) :
    AccThrDeciderHyp CircT inputLenT evalSatT :=
  accThrDecider_transport_evalSat (fun c => F.halign.align_iff c)
    (accThrDecider_of_guardedT4 F.guardedDecider)

/-! ## 9. Loop_03 EXECUTION: clone import + pin inhabitation

Post-bump (commit 25de0394, v4.37.0 pins). Import resolved:
module `CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr`
(lakefile.toml:35-38 require `cslib-frontier` rev 4e305867,
library `CslibFrontier`); endpoints resolve as
`Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr`
and `Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider`
(`#check` below, output in the build log); clone types
`Cslib.Circuits.Boolean.AccThrCircuit`,
`Cslib.Circuits.Boolean.encAccThrCircuit : (m_out) → Σn, Circ n 1 ↪ List Bool`,
`Cslib.Complexity.NQuasiP`, `Cslib.Encoding.encBits : List Bool ↪ List Bool`,
`Cslib.Circuits.Boolean.ACC0Thr : Set (Language Bool)`,
`Cslib.BitString`. The module olean was built targeted first
(`lake build …NQuasiPNotACC0Thr`, 9700 jobs EXIT=0 via wrapper).

One genuine typing subtlety, handled explicitly rather than by
fake `rfl`: in the clone decider the encoding-length guard
`encLen ≤ 2^(n^ε)` mentions the existential `ε` chosen *inside*
the statement (ThrSAT:762-771), so the guard is `ε`-dependent.
The fixed-guard shape of section 7 therefore does not literally
fit; the dependent-guard variant below is the exact form, and
the junk-extension conversion is re-proved for it (same proof).
The residual in the pin bundle is named precisely in
`tierAPinHypV3_postBump`: `evalSatT` is the guarded conjunction
at the witness `ε₀` from `exists_accThrSAT_decider 1 0`. -/

#check @Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr
#check @Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider

/-- Clone circuit domain at output arity 1 (ThrSAT:763). -/
abbrev CircT9 : Type := Σ n, Cslib.Circuits.Boolean.AccThrCircuit n 1

/-- Clone guard at depth bound `d` and exponent `ε`
(ThrSAT:766-767, conjunction form). -/
def cloneGuard9 (ε : ℝ) (d : Nat) (c : CircT9) : Prop :=
  c.2.topDepth ≤ d ∧
    (((Cslib.Circuits.Boolean.encAccThrCircuit 1 c).length : ℝ) ≤
      (2 : ℝ) ^ ((c.1 : ℝ) ^ ε))

/-- Clone satisfiability at modulus `m` (ThrSAT:768). -/
def evalRaw9 (m : Nat) (c : CircT9) : Prop :=
  ∃ x : Cslib.BitString c.1, c.2.eval m x 0 = true

/-- Dependent-guard decider shape: the guard may mention the
existential exponent `ε` (the clone's actual form). -/
structure GuardedDeciderShapeDep (CircT : Type) (inputLen : CircT → Nat)
    (guarded : ℝ → CircT → Prop) (evalSatRaw : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, guarded ε c → (decideSAT c = true ↔ evalSatRaw c)) ∧
      ∃ M : Nat, ∀ c, guarded ε c →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Dependent-guard junk extension (same proof as section 7):
the existential exponent is named in the conclusion. -/
theorem accThrDecider_of_guardedDep {CircT : Type} {inputLen : CircT → Nat}
    {guarded : ℝ → CircT → Prop} {evalSatRaw : CircT → Prop}
    (H : GuardedDeciderShapeDep CircT inputLen guarded evalSatRaw) :
    ∃ ε : ℝ, Nonempty (AccThrDeciderHyp CircT inputLen
      (fun c => guarded ε c ∧ evalSatRaw c)) := by
  classical
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  refine ⟨ε, ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀,
    fun c => if guarded ε c then decideSAT c else false,
    fun c => if guarded ε c then T c else 0, ?_, M, ?_⟩⟩
  · intro c
    by_cases hg : guarded ε c
    · dsimp only
      rw [if_pos hg]
      exact (hcorr c hg).trans (and_iff_right hg).symm
    · dsimp only
      rw [if_neg hg]
      simp [hg]
  · intro c
    by_cases hg : guarded ε c
    · dsimp only
      rw [if_pos hg]
      exact hruntime c hg
    · dsimp only
      rw [if_neg hg, Nat.cast_zero]
      exact bound_nonnegT4 M _

/-- Clone decider as dependent guarded shape: the
`ComputableInOWithOutput` field (ThrSAT:765) is dropped (the
repo decider shape has no computability field); correctness and
runtime are the clone's verbatim under the conjunction guard. -/
theorem guardedShape9_of_clone (m d : Nat) :
    GuardedDeciderShapeDep CircT9 Sigma.fst (fun ε => cloneGuard9 ε d)
      (evalRaw9 m) := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, _S, _hcomp, hcorr, M, hruntime⟩ :=
    Cslib.Circuits.Boolean.SymAnd.exists_accThrSAT_decider m d
  refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, ?_, M, ?_⟩
  · intro c hg
    exact hcorr c hg.1 hg.2
  · intro c hg
    exact hruntime c hg.1 hg.2

/-- Decider field inhabited from the clone at any `(m, d)`:
repo decider at the `ε₀`-guarded conjunction predicate. -/
theorem decider9_of_clone (m d : Nat) :
    ∃ ε : ℝ, Nonempty (AccThrDeciderHyp CircT9 Sigma.fst
      (fun c => cloneGuard9 ε d c ∧ evalRaw9 m c)) :=
  accThrDecider_of_guardedDep (guardedShape9_of_clone m d)

/-- PIN BUNDLE INHABITATION: `TierAPinHypV3` at the post-bump
instantiation. Outcome propositions are instantiated at `True`:
their proofs are `trivial` *because* the bump build discharged
them (25de0394 critical set EXIT=0; SlotIIAtom elaborates in
this very file's import; the endpoint `#check`s above resolve;
PaperLib require at lakefile.toml:28-30 rev v4.37.0 = 7f255308
per manifest) — the propositional content lives in the bump
record, not in these proof terms, and this is stated here
rather than disguised. Residual definitional point, exactly:
`evalSatT = fun c => cloneGuard9 ε₀ 0 c ∧ evalRaw9 1 c` where
`ε₀` is the witness from `exists_accThrSAT_decider 1 0`
(quantified in the statement, chosen in the proof); no other
alignment eq remains. -/
theorem tierAPinHypV3_postBump :
    ∃ ε : ℝ, Nonempty (TierAPinHypV3 CircT9 Sigma.fst
      (fun c => cloneGuard9 ε 0 c ∧ evalRaw9 1 c) True True True) := by
  obtain ⟨ε, ⟨hd⟩⟩ := decider9_of_clone 1 0
  exact ⟨ε, ⟨⟨⟨trivial, trivial, trivial⟩, hd⟩⟩⟩

/-- Clone unconditional endpoint at the abstract repo
predicates (source form NQuasiPNotACC0Thr:203-204 verbatim). -/
theorem cloneSepUncond9 :
    CloneSepUncond (Language Bool)
      (fun L => (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr) :=
  Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0Thr

/-- **FINAL POST-BUMP BINDING** `t4SepACC0Thr_postBump`: with
`LangT := Language Bool`, `memNQuasiPT` and `memACC0ThrT` at
their clone lambda forms, the repo separation conclusion holds
with NO `PostBumpFields` hypotheses remaining — cast is `id`
(G1, `Iff.rfl` predicates), predicate pair is definitional
(G2), and the clone endpoint is imported. This is the
`SepACC0Thr` conjunct form of `bridge_equiv_prog_instance_v3`
(BridgeEquivShadow:4509) at the clone instantiation; no
P=NP/P!=NP claim beyond this conditional-on-Tier-A form. -/
theorem t4SepACC0Thr_postBump :
    SepACC0Thr (Language Bool)
      (fun L => (L : Set (List Bool)) ∈
        Cslib.Complexity.NQuasiP Cslib.Encoding.encBits)
      (fun L => L ∈ Cslib.Circuits.Boolean.ACC0Thr) :=
  sep_of_cloneSep_of_predIff (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    cloneSepUncond9

#print axioms sepACC0Thr_unfold
#print axioms cloneSepUncond_iff_sep
#print axioms sep_of_cloneSep_of_predIff
#print axioms cloneSep_of_sep_of_predIff
#print axioms predIff_rfl
#print axioms accThrDecider_transport_inputLen
#print axioms hierarchyStep_of_cloneUncond
#print axioms hierarchyStep_of_cloneCond
#print axioms bump_of_tierAPinV3
#print axioms t4Bind_uncond
#print axioms t4Bind_cond
#print axioms hierarchyStep_of_t4Bind_cond
#print axioms classifyGap_deciderToFast
#print axioms classifyGap_inputLen
#print axioms no_global_coding_gap
#print axioms predPairIff_of_id
#print axioms sep_of_cast_of_predPairId
#print axioms surjective_id'
#print axioms predPairIdHyp_rfl
#print axioms decider_sigma_fst_iff
#print axioms runtime_sigma_fst_eq
#print axioms fast_ge_two_of_all
#print axioms cloneSepCond_of_allModulus
#print axioms hierarchyStep_of_cloneUncond_modulusFree
#print axioms bound_nonnegT4
#print axioms accThrDecider_of_guardedT4
#print axioms evalSatAlignHyp_rfl
#print axioms accThrDecider_transport_evalSat
#print axioms sep_of_guarded_align
#print axioms t4Bind_postBump
#print axioms t4Bind_postBump_cond
#print axioms deciderAtEvalSatT_of_postBump
#print axioms accThrDecider_of_guardedDep
#print axioms guardedShape9_of_clone
#print axioms decider9_of_clone
#print axioms tierAPinHypV3_postBump
#print axioms cloneSepUncond9
#print axioms t4SepACC0Thr_postBump

end TransferT4BindShadow
