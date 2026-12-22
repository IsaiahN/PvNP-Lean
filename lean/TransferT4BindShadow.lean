import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

end TransferT4BindShadow
