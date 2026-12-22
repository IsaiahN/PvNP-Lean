import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Transfer decomposition shadow (loop_transfer_decomp_01)

Conditional decomposition only. No P=NP claim, no P!=NP claim, no
circuit lower bound claim, no unconditional separation claim.

This file imports `SlotIIAtom` (the shared atom module every
sister shadow imports; its olean is built) plus one Mathlib
module, `Mathlib.Analysis.SpecialFunctions.Pow.Real`, for
`Real.rpow`. No other project-local shadow module is imported:
`BridgeEquivShadow`/`FrontierPortShadow` shapes are replayed
with attribution, not imported, so no shadow-module import graph
is assumed. `SlotIIAtom` contents are not used below except that
the import keeps this file on the sisters' proven build lane.
It replays, verbatim in shape, the two hypothesis shapes of
`lean/BridgeEquivShadow.lean` lines 80-125 (`SepACC0Thr`,
`AccThrDeciderHyp`, `AccThrSepTransferHyp`) and decomposes the
single `transfer` field of `AccThrSepTransferHyp` into named
subterms. Source lines are cited in docstrings; sister files are
read-only and not edited.

What is proved here (kernel-checked glue only):

- T1 guard transport: a guarded clone-shaped decider (correctness
  and runtime only under a guard predicate, FrontierPortShadow
  form) yields at statement level the guarded form of the abstract
  decider shape (correctness for the guarded satisfiability
  predicate `guarded c ∧ evalSatRaw c`, runtime on-guard). No
  unconditional off-guard bound and no clone type binding
  (`AccThrCircuit` etc.) is claimed.
- T5 separation-witness extraction: `SepACC0Thr` iff some language
  is in `memNQuasiP` and outside `memACC0Thr` (classical logic,
  replaying FrontierPortShadow lines 194-202 in this file's shapes).
- Transfer equivalence: `AccThrSepTransferHyp` holds iff the named
  hierarchy-step field T4 holds (under the abstract decider
  hypothesis). The transfer implication is therefore exactly the
  hierarchy step modulo the unfolding of `SepACC0Thr`; no hidden
  extra content is discharged and none is claimed.
- T6 arithmetic fragment: the runtime exponent saving
  `n - c₀ * n^δ ≤ n` (statement-level, `Real.rpow` nonnegativity).
- T6 remainder (loop_transfer_decomp_02, section 8 below):
  DISCHARGED by classical junk extension off-guard
  (`accThrDecider_of_guarded`): guarded decider yields the full
  unconditional `AccThrDeciderHyp` for the guarded predicate at
  the exact abstract runtime form.
- T7 coding-glue: composition of a decider hypothesis with a named
  checker-coding field (the abstract shape of
  `AccThrDeciderToCheckerCoding`, FrontierPortShadow lines
  235-241, with `CheckerOf Qb` abstracted as a Prop parameter here
  because this standalone file does not import `SlotIIAtom`).
  Glue only; the coding field itself is NOT inhabited here.
- T7 decomposition (loop_transfer_decomp_02, section 9 below):
  over the real `CheckerOf Qb` shape this file decomposes the
  coding lemma into encoding / simulation / fuel-bound /
  agreement subfields with exactness (`checkerCoding_iff_decomp`).

Not proved, not inhabited: the clone decider binding (T2), the
simulation content inside the clone decider (T3), the hierarchy
contradiction step (T4), and the checker coding subfields
T7-sim / T7-fuel-instantiation / T7-agree (T7-enc discharged).
`progAll` results
(`progAll_tmCost_at_fuelOf` at `beta = fuelOf`, BridgeEquivShadow
lines 4331-4366) concern OCode evaluation of progAll-coded Circ
at input 0; they are not used in this file and do not discharge
T7 (simulation of the clone multi-tape decider by an OCode
checker on `Nat.pair c.1 c.2` inputs with polynomial fuel in
`c.1 + c.2`): the machine model, input encoding, and conclusion
all differ. See `papers/loop_transfer_decomp_01.md`.
-/

namespace TransferDecompShadow

/-! ## 0. Replayed shapes (BridgeEquivShadow lines 80-125) -/

/-- Replay of `BridgeEquivShadow.SepACC0Thr` (line 80):
`¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L`. -/
def SepACC0Thr (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) : Prop :=
  ¬ ∀ L : Lang, memNQuasiP L → memACC0Thr L

/-- Replay of `BridgeEquivShadow.AccThrDeciderHyp` (line 107),
DECISION form only, no counting field. -/
structure AccThrDeciderHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, decideSAT c = true ↔ evalSat c) ∧
      ∃ M : Nat, ∀ c,
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Replay of `BridgeEquivShadow.AccThrSepTransferHyp` (line 121):
the single `transfer` field decomposed in this file. -/
structure AccThrSepTransferHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  transfer : AccThrDeciderHyp CircT inputLen evalSat →
    SepACC0Thr Lang memNQuasiP memACC0Thr

/-! ## 1. T1: guard transport (discharged at statement level)

Clone-shaped decider: correctness and runtime are asserted only
under a guard predicate `guarded c` (the abstract form of the
clone's `c.2.topDepth ≤ d` and encoding-length
`≤ 2^(n^ε)` guards, FrontierPortShadow lines 146-151). Folding the
guard into the satisfiability predicate is the exact statement
level transport; discharging the guard logic is provable now. -/

/-- Guarded clone-shaped decider existence (abstract parameters:
`guarded` stands for the depth + encoding-length guards;
`evalSatRaw` for raw satisfiability). -/
structure GuardedDeciderShape (CircT : Type) (inputLen : CircT → Nat)
    (guarded : CircT → Prop) (evalSatRaw : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, guarded c → (decideSAT c = true ↔ evalSatRaw c)) ∧
      ∃ M : Nat, ∀ c, guarded c →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- T1 DISCHARGED (guard logic only), honest form: the guarded
decider transports to the guarded satisfiability predicate
`fun c => guarded c ∧ evalSatRaw c`, with correctness and runtime
both conditional on the guard. No unconditional abstract bound
off-guard is claimed (a guarded decider does not provide one);
the clone type binding of `guarded`/`evalSatRaw` to
`AccThrCircuit` data is T2, not here. This guard-restricted form
is exactly why T1 is engineering, not free: the guard condition
must be carried into the abstract satisfiability predicate. -/
theorem guarded_runtime_on_guard {CircT : Type} {inputLen : CircT → Nat}
    {guarded evalSatRaw : CircT → Prop}
    (H : GuardedDeciderShape CircT inputLen guarded evalSatRaw) :
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
        (∀ c, guarded c → (decideSAT c = true ↔ guarded c ∧ evalSatRaw c)) ∧
        ∃ M : Nat, ∀ c, guarded c →
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  refine ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, ?_, M, hruntime⟩
  intro c hg
  exact (hcorr c hg).trans (and_iff_right hg).symm

/-! ## 2. T4: the hierarchy step, and the exact transfer equivalence -/

/-- T4 named field (OPEN content, not inhabited here): under the
abstract Tier A decider hypothesis, the universal containment
`∀ L, memNQuasiP L → memACC0Thr L` is contradictory. This is the
Williams-method hierarchy step in predicate form (fast SAT plus
containment would give subexponential nondeterministic decisions
contradicting the nondeterministic time hierarchy); the step
itself is not modelled or proved in this file. -/
structure HierarchyStepHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (Lang : Type) (memNQuasiP : Lang → Prop)
    (memACC0Thr : Lang → Prop) where
  step : (∀ L : Lang, memNQuasiP L → memACC0Thr L) →
    AccThrDeciderHyp CircT inputLen evalSat → False

/-- T4 ⇒ transfer (glue, discharged): the named hierarchy step
gives the full `AccThrSepTransferHyp` field. -/
theorem transfer_of_hierarchyStep {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (H : HierarchyStepHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) :
    AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr :=
  ⟨fun hd hall => H.step hall hd⟩

/-- Transfer ⇒ T4 (glue, discharged): the single `transfer` field
is logically equivalent to the hierarchy step over the abstract
decider hypothesis. This is the exactness statement of the
decomposition: htransfer's content, after unfolding `SepACC0Thr`,
is T4 and nothing else. -/
theorem hierarchyStep_of_transfer {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (H : AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) :
    HierarchyStepHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr :=
  ⟨fun hall hd => H.transfer hd hall⟩

/-- Exactness of the decomposition (kernel): the transfer field
and the hierarchy step are inter-derivable; discharging T4 is
necessary and sufficient for htransfer at this abstraction level. -/
theorem transfer_iff_hierarchyStep {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop} :
    Nonempty (AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) ↔
    Nonempty (HierarchyStepHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr) :=
  ⟨fun ⟨H⟩ => ⟨hierarchyStep_of_transfer H⟩, fun ⟨H⟩ => ⟨transfer_of_hierarchyStep H⟩⟩

/-- Contrapositive glue (discharge replayed from
BridgeEquivShadow lines 147-154, in this file's shapes): failure
of the separation shape rules out the decider hypothesis together
with the transfer field. -/
theorem not_decider_of_not_sep {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {Lang : Type} {memNQuasiP : Lang → Prop}
    {memACC0Thr : Lang → Prop}
    (H : AccThrSepTransferHyp CircT inputLen evalSat Lang memNQuasiP memACC0Thr)
    (hnotsep : ¬ SepACC0Thr Lang memNQuasiP memACC0Thr) :
    ¬ AccThrDeciderHyp CircT inputLen evalSat :=
  fun hd => hnotsep (H.transfer hd)

/-! ## 3. T5: separation-witness extraction (discharged logic) -/

/-- T5 DISCHARGED (pure logic): `SepACC0Thr` iff some language is
in the quasi-polynomial predicate and outside the ACC0Thr
predicate. Replays FrontierPortShadow lines 194-202. This
discharges only the extraction; constructing the hard language
is part of T4, not of T5. -/
theorem sep_iff_exists {Lang : Type} {memNQuasiP memACC0Thr : Lang → Prop} :
    SepACC0Thr Lang memNQuasiP memACC0Thr ↔
      ∃ L : Lang, memNQuasiP L ∧ ¬ memACC0Thr L := by
  unfold SepACC0Thr
  constructor
  · intro hnot
    by_contra hcon
    apply hnot
    intro L hL
    by_contra hnotL
    exact hcon ⟨L, hL, hnotL⟩
  · rintro ⟨L, hL, hnotL⟩ hall
    exact hnotL (hall L hL)

/-! ## 4. T6 arithmetic fragment (discharged; full conversion open) -/

/-- T6 fragment DISCHARGED (statement level): the saved exponent
`n - c₀ * n^δ` is at most `n` whenever `c₀ ≥ 0` and `n^δ ≥ 0`
(`Real.rpow` of a nonneg base is nonneg). This is only the
saving-sign step of the runtime conversion; the full conversion
clone-bound → abstract-bound under the encoding-length guard is
the remaining part of T6 and is not claimed here. -/
theorem saved_exponent_le {n : Nat} {c₀ δ : ℝ} (hc₀ : 0 ≤ c₀) :
    (n : ℝ) - c₀ * (n : ℝ) ^ δ ≤ (n : ℝ) := by
  have hnonneg : 0 ≤ (n : ℝ) ^ δ :=
    Real.rpow_nonneg (Nat.cast_nonneg n) δ
  have hsub : 0 ≤ c₀ * (n : ℝ) ^ δ := mul_nonneg hc₀ hnonneg
  exact sub_le_self _ hsub

/-! ## 5. T7: checker-coding sibling (glue discharged, field open)

Overlap statement (exact): `AccThrSepTransferHyp` does not mention
any checker, `OCode`, polynomial fuel, or `Qb`. The coding lemma
of FrontierPortShadow (lines 235-241) concludes a checker shape
from the same decider premise. The two fields therefore share the
decider premise and differ in conclusion: `SepACC0Thr` (htransfer)
versus a checker predicate (B3). T7 is a sibling subterm of the
bridge chain, not a sub-field of htransfer; it is counted
separately in the record. Here `CheckerOfQb` is an abstract Prop
parameter (this standalone file does not import `SlotIIAtom`). -/

/-- T7 named field shape (abstract checker predicate): from the
decider hypothesis, a checker-shaped conclusion. No instance is
claimed; `progAll_tmCost_at_fuelOf` does not inhabit this field
(different machine model, input encoding `Nat.pair c.1 c.2`, and
polynomial-fuel requirement; see the file header). -/
structure CheckerCodingHyp (CircT : Type) (inputLen : CircT → Nat)
    (evalSat : CircT → Prop) (CheckerOfQb : Prop) where
  code : AccThrDeciderHyp CircT inputLen evalSat → CheckerOfQb

/-- T7 glue DISCHARGED (composition only): decider hypothesis plus
the named coding field give the checker conclusion. -/
theorem checker_of_coding {CircT : Type} {inputLen : CircT → Nat}
    {evalSat : CircT → Prop} {CheckerOfQb : Prop}
    (H : AccThrDeciderHyp CircT inputLen evalSat)
    (K : CheckerCodingHyp CircT inputLen evalSat CheckerOfQb) :
    CheckerOfQb :=
  K.code H

/-! ## 6. Assembly: what remains, exactly

Given a guarded decider (statement-level clone shape) and the
hierarchy step at the guarded predicate, the separation shape
follows. The two hypotheses of this assembly theorem are the
exact remaining terms T2/T3 (clone binding and simulation content
behind the guarded shape) and T4 (hierarchy step); T1 and T5 are
discharged above and T6's conversion remainder is inside T2. -/

/-- Assembly (glue): guarded decider + hierarchy step at the
guarded predicate ⇒ `SepACC0Thr`, via the guarded runtime form
(section 1) packaged with the correctness transport. The runtime
component of the abstract decider is used by T4's step field as
stated; this theorem claims no inhabitation of either hypothesis. -/
theorem sep_of_guarded_and_hierarchy {CircT : Type} {inputLen : CircT → Nat}
    {guarded evalSatRaw : CircT → Prop} {Lang : Type}
    {memNQuasiP memACC0Thr : Lang → Prop}
    (hd : AccThrDeciderHyp CircT inputLen (fun c => guarded c ∧ evalSatRaw c))
    (Hstep : HierarchyStepHyp CircT inputLen
      (fun c => guarded c ∧ evalSatRaw c) Lang memNQuasiP memACC0Thr) :
    SepACC0Thr Lang memNQuasiP memACC0Thr :=
  (transfer_of_hierarchyStep Hstep).transfer hd

/-! ## 7. Subterm census as a kernel-checked classification -/

/-- Subterms of the decomposition: T1 guard transport, T2 clone
decider binding, T3 simulation content, T4 hierarchy step, T5
witness extraction, T6 runtime/guard conversion, T7 checker
coding sibling (not a sub-field of htransfer). -/
inductive Subterm where
  | t1GuardTransport
  | t2CloneBinding
  | t3SimulationContent
  | t4HierarchyStep
  | t5WitnessExtraction
  | t6RuntimeConversion
  | t7CheckerCodingSibling
deriving DecidableEq, Repr

/-- Difficulty classes used in the record: engineering (banked
shape, packaging only), formalization (weeks-scale Lean work,
shape banked), research (content not yet formalized in-repo). -/
inductive TermClass where
  | engineering
  | formalization
  | research
deriving DecidableEq, Repr

/-- Classification of the subterms (replay route: clone imported
under the lockstep bump for T2/T3/T4; de novo route would move
T3/T4 to research-heavy formalization, see the record). -/
def classify : Subterm → TermClass
  | .t1GuardTransport => .engineering
  | .t2CloneBinding => .engineering
  | .t3SimulationContent => .formalization
  | .t4HierarchyStep => .research
  | .t5WitnessExtraction => .engineering
  | .t6RuntimeConversion => .formalization
  | .t7CheckerCodingSibling => .formalization

theorem classify_t1 : classify .t1GuardTransport = .engineering := rfl
theorem classify_t2 : classify .t2CloneBinding = .engineering := rfl
theorem classify_t3 : classify .t3SimulationContent = .formalization := rfl
theorem classify_t4 : classify .t4HierarchyStep = .research := rfl
theorem classify_t5 : classify .t5WitnessExtraction = .engineering := rfl
theorem classify_t6 : classify .t6RuntimeConversion = .formalization := rfl
theorem classify_t7 : classify .t7CheckerCodingSibling = .formalization := rfl

/-- T1 and T5 are the engineering subterms discharged at statement
level in this file (guard transport on-guard form, witness
extraction); T2 is engineering-replayable (scratch-verified
resolution in the merged graph, frontierlockstep_01) but its
in-repo landing is a separate scheduled term, not discharged here. -/
theorem engineering_subterms :
    classify .t1GuardTransport = .engineering ∧
    classify .t5WitnessExtraction = .engineering ∧
    classify .t2CloneBinding = .engineering := ⟨rfl, rfl, rfl⟩

/-! ## 8. T6 remainder DISCHARGED (loop_transfer_decomp_02)

The remaining runtime conversion: a guarded decider (runtime
asserted only on the guard) yields the full unconditional
`AccThrDeciderHyp` for the guarded satisfiability predicate.
The conversion is by classical junk extension off-guard:
correctness is forced false off-guard (matching
`guarded c ∧ evalSatRaw c`), and the runtime function is forced
to `0` off-guard, where the abstract bound is nonneg. No
off-guard content of the guarded hypothesis is used. The clone
bound is already in `inputLen` form in `GuardedDeciderShape`
(section 1), so no further exponent arithmetic is needed beyond
loop_01's `saved_exponent_le` (the bound is carried verbatim
on-guard). Conversion to the UNGUARDED satisfiability predicate
would fail off-guard for arbitrary `T`/`decideSAT` there (the
guarded hypothesis imposes nothing at `¬guarded c`); that is
exactly why the guard is folded into `evalSat` (T1), and with
that folding T6 has no residual inequality. -/

open SlotIIAtom

/-- Nonnegativity of the abstract runtime bound shape
`M * 2^x + M` (the off-guard junk-extension bound). -/
theorem bound_nonneg (M : Nat) (x : ℝ) :
    0 ≤ (M : ℝ) * (2 : ℝ) ^ x + M := by
  have h1 : 0 ≤ (M : ℝ) * (2 : ℝ) ^ x :=
    mul_nonneg (Nat.cast_nonneg M) (Real.rpow_nonneg (by norm_num) x)
  have h2 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  linarith

/-- T6 DISCHARGED (runtime/guard conversion, full form): a
guarded decider transports to the unconditional abstract
decider hypothesis for the guarded satisfiability predicate,
runtime in the exact form
`M * 2^(inputLen c - c₀ * inputLen c ^δ) + M` for all `c`.
Strengthens loop_01's on-guard form
(`guarded_runtime_on_guard`) to the structure the bridge chain
consumes; the guard folding is T1, the junk extension is the
conversion. Clone type binding of `guarded`/`evalSatRaw`
remains T2 and is not claimed. -/
theorem accThrDecider_of_guarded {CircT : Type} {inputLen : CircT → Nat}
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
      exact bound_nonneg M _

/-! ## 9. T7 decomposition (loop_transfer_decomp_02)

`AccThrDeciderToCheckerCoding` (FrontierPortShadow lines
235-241) decomposes into four subfields over the real checker
shape `CheckerOf Qb` (replayed below from FrontierPortShadow
lines 211-216, now that `SlotIIAtom` is open):

- T7-enc encoding of cost-pair inputs by `Nat.pair`:
  DISCHARGED (banked core lemmas `Nat.unpair_pair`,
  `Nat.pair_unpair`, used throughout SlotIIAtom).
- T7-sim evaluator simulation: an `OCode` checker `chk` and
  fuel/output functions with `OEvalnQ` runs at `fuel c` on
  `Nat.pair c.1 c.2`: OPEN, formalization (see record for the
  TM2 route and the progAll mismatch).
- T7-fuel polynomial fuel bound `fuel c ≤ p.eval (c.1 + c.2)`:
  statement discharged (fuel-form lemmas below: identity,
  constant, transitivity); instantiating it for the clone
  decider's runtime is part of T7-sim/T6-boundary, OPEN.
- T7-agree agreement `out c = 0 ↔ Qb c = true`: OPEN,
  formalization (needs decoded-circuit/SAT agreement, T2 data).

Assembly and exactness (glue, discharged): the three named
fields assemble to `CheckerOf Qb` via the replayed fuel
monotonicity `OEvalnQ_mono` (replayed verbatim from
BridgeTransferShadow lines 1700-1842 below), and conversely
`CheckerOf Qb` yields the decomposition (choice), so the
decomposition is exact: T7's content is precisely
sim + fuelBound + agree over the discharged encoding. -/

/-- Fuel monotonicity of `OEvalnQ` (success transfers upward).
Replayed verbatim from `BridgeTransferShadow.OEvalnQ_mono`
(lines 1700-1842; sister read-only, not imported). -/
theorem OEvalnQ_mono : ∀ (F₁ F₂ : Nat), F₁ ≤ F₂ →
    ∀ (code : OCode) (x : Nat) (O : Nat → Bool) (r : Nat × Nat),
      OEvalnQ O F₁ code x = some r → OEvalnQ O F₂ code x = some r := by
  intro F₁
  induction F₁ with
  | zero =>
    intro F₂ _ code x O r h
    simp [OEvalnQ] at h
  | succ F₁ ihk =>
    intro F₂ hF code
    cases F₂ with
    | zero => omega
    | succ F₂ =>
      have hF' : F₁ ≤ F₂ := by omega
      induction code with
      | zero =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | succ =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | left =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | right =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | query =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · simp [OEvalnQ, hx, show x ≤ F₂ by omega] at h ⊢
          exact h
        · simp [OEvalnQ, hx] at h
      | pair cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · cases hcf : OEvalnQ O (F₁ + 1) cf x with
          | none => simp [OEvalnQ, hx, hcf] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            cases hcg : OEvalnQ O (F₁ + 1) cg x with
            | none => simp [OEvalnQ, hx, hcf, hcg] at h
            | some p2 =>
              obtain ⟨v, qv⟩ := p2
              simp [OEvalnQ, hx, hcf, hcg,
                ihf x O (u, qu) hcf, ihg x O (v, qv) hcg,
                show x ≤ F₂ by omega] at h ⊢
              exact h
        · simp [OEvalnQ, hx] at h
      | comp cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · cases hcg : OEvalnQ O (F₁ + 1) cg x with
          | none => simp [OEvalnQ, hx, hcg] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            cases hcf : OEvalnQ O (F₁ + 1) cf u with
            | none => simp [OEvalnQ, hx, hcg, hcf] at h
            | some p2 =>
              obtain ⟨v, qv⟩ := p2
              have hcg' := ihg x O (u, qu) hcg
              have hcf' := ihf u O (v, qv) hcf
              simp [OEvalnQ, hx, hcg, hcf] at h
              simp [OEvalnQ, show x ≤ F₂ by omega, hcg', hcf']
              exact h
        · simp [OEvalnQ, hx] at h
      | prec cf cg ihf ihg =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          simp only [OEvalnQ, hx, show Nat.pair a m ≤ F₂ by omega,
            Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind]
          cases hcf : OEvalnQ O (F₁ + 1) cf a with
          | none =>
            cases m with
            | zero => simp [hcf] at h
            | succ y => dsimp only at h; simp [hcf] at h
          | some p =>
            obtain ⟨base, qb⟩ := p
            have hcf' := ihf a O (base, qb) hcf
            cases m with
            | zero => simp [hcf, hcf'] at h ⊢; exact h
            | succ y =>
              cases hprec : OEvalnQ O F₁ (.prec cf cg) (Nat.pair a y) with
              | none => simp [hcf, hprec] at h
              | some pp =>
                obtain ⟨i, qi⟩ := pp
                have hprec' := ihk (F₂) hF' (.prec cf cg) (Nat.pair a y) O (i, qi)
                  hprec
                cases hcg : OEvalnQ O (F₁ + 1) cg (Nat.pair a (Nat.pair y i)) with
                | none => simp [hcf, hprec, hcg] at h
                | some p3 =>
                  obtain ⟨z, qz⟩ := p3
                  have hcg' := ihg (Nat.pair a (Nat.pair y i)) O (z, qz) hcg
                  simp [hcf, hprec, hcg] at h
                  simp [hcf', hprec', hcg']
                  exact h
        · simp [OEvalnQ, hx] at h
      | rfind' cf ihf =>
        intro x O r h
        by_cases hx : x ≤ F₁
        · obtain ⟨a, m, rfl⟩ : ∃ a m, Nat.pair a m = x :=
            ⟨x.unpair.1, x.unpair.2, Nat.pair_unpair x⟩
          simp only [OEvalnQ, hx, Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind] at h
          simp only [OEvalnQ, hx, show Nat.pair a m ≤ F₂ by omega,
            Option.bind_some, Nat.unpaired, Nat.unpair_pair,
            Option.map_bind]
          cases hcf : OEvalnQ O (F₁ + 1) cf (Nat.pair a m) with
          | none => simp [hcf] at h
          | some p =>
            obtain ⟨u, qu⟩ := p
            have hcf' := ihf (Nat.pair a m) O (u, qu) hcf
            cases u with
            | zero => simp [hcf, hcf'] at h ⊢; exact h
            | succ u' =>
              cases hrec : OEvalnQ O F₁ (.rfind' cf) (Nat.pair a (m + 1)) with
              | none => simp [hcf, hrec] at h
              | some p3 =>
                obtain ⟨res, qr⟩ := p3
                have hrec' := ihk (F₂) hF' (.rfind' cf) (Nat.pair a (m + 1)) O
                  (res, qr) hrec
                simp [hcf, hrec] at h
                simp [hcf', hrec']
                exact h
        · simp [OEvalnQ, hx] at h

/-- B3 checker shape, replayed verbatim from
`FrontierPortShadow.CheckerOf` (lines 211-216). -/
def CheckerOf (Qb : Cost → Bool) : Prop :=
  ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)

/-- B3 into `TMConstructivePoly` (replay of
FrontierPortShadow lines 220-223, glue discharged). -/
theorem tmConstructivePoly_of_checkerOf (S : SlotData)
    (h : CheckerOf S.Qb) : TMConstructivePoly S := by
  obtain ⟨chk, p, hchk⟩ := h
  exact ⟨chk, p, hchk⟩

/-- T7-enc DISCHARGED: cost-pair encoding roundtrip, forward
direction (banked core lemma). -/
theorem pair_enc_roundtrip (a b : Nat) :
    (Nat.pair a b).unpair = (a, b) :=
  Nat.unpair_pair a b

/-- T7-enc DISCHARGED: cost-pair encoding roundtrip, reverse
direction. Together: `Nat.pair` on `c.1 c.2` inputs loses no
information; decoding a pair input recovers the cost. -/
theorem pair_dec_roundtrip (n : Nat) :
    Nat.pair n.unpair.1 n.unpair.2 = n :=
  Nat.pair_unpair n

/-- T7-fuel statement (identity): fuel `c.1 + c.2` is bounded by
the identity polynomial, unconditionally. -/
theorem fuel_le_eval_id (c : Cost) :
    c.1 + c.2 ≤ (Polynomial.X).eval (c.1 + c.2) := by
  simp

/-- T7-fuel statement (constant): any constant fuel `k` is
bounded by the constant polynomial `C k`, unconditionally. -/
theorem fuel_le_eval_const (k : Nat) (c : Cost) :
    k ≤ (Polynomial.C k).eval (c.1 + c.2) := by
  simp

/-- T7-fuel transitivity: pointwise fuel domination composes.
The fuel-bound subfield is exactly the existence of such a
`p` for the simulation's fuel function; this lemma is the
composition step, discharged. -/
theorem fuel_le_eval_trans {F G : Cost → Nat} {p : Polynomial Nat}
    (hFG : ∀ c, F c ≤ G c) (hG : ∀ c, G c ≤ p.eval (c.1 + c.2)) :
    ∀ c, F c ≤ p.eval (c.1 + c.2) :=
  fun c => le_trans (hFG c) (hG c)

/-- T7 decomposed named fields: simulation runs (T7-sim, OPEN),
polynomial fuel bound (T7-fuel, OPEN for the clone simulation's
fuel; statement-level forms above), and `Qb` agreement
(T7-agree, OPEN). The encoding subfield needs no field: it is
discharged above (`pair_enc_roundtrip`, `pair_dec_roundtrip`). -/
structure CheckerCodingDecomp (Qb : Cost → Bool) where
  chk : OCode
  fuel : Cost → Nat
  out : Cost → Nat
  runs : ∀ c, ∃ q, OEvalnQ (fun _ => false) (fuel c) chk
    (Nat.pair c.1 c.2) = some (out c, q)
  fuelBound : ∃ p : Polynomial Nat, ∀ c, fuel c ≤ p.eval (c.1 + c.2)
  agree : ∀ c, out c = 0 ↔ Qb c = true

/-- T7 assembly DISCHARGED (glue): the three named fields give
`CheckerOf Qb`, via fuel monotonicity at the polynomial fuel. -/
theorem checkerOf_of_codingDecomp {Qb : Cost → Bool}
    (D : CheckerCodingDecomp Qb) : CheckerOf Qb := by
  obtain ⟨p, hp⟩ := D.fuelBound
  refine ⟨D.chk, p, fun c => ?_⟩
  obtain ⟨q, hq⟩ := D.runs c
  exact ⟨D.out c, q,
    OEvalnQ_mono (D.fuel c) (p.eval (c.1 + c.2)) (hp c) D.chk
      (Nat.pair c.1 c.2) (fun _ => false) (D.out c, q) hq, D.agree c⟩

/-- T7 exactness DISCHARGED (glue): `CheckerOf Qb` yields the
decomposition (fuel = the polynomial itself, output by choice),
so T7's content is exactly sim + fuelBound + agree over the
discharged encoding; nothing else is hidden in the field. -/
theorem codingDecomp_of_checkerOf {Qb : Cost → Bool}
    (h : CheckerOf Qb) : Nonempty (CheckerCodingDecomp Qb) := by
  obtain ⟨chk, p, hchk⟩ := h
  choose out q hq using hchk
  exact ⟨{
    chk := chk
    fuel := fun c => p.eval (c.1 + c.2)
    out := out
    runs := fun c => ⟨q c, (hq c).1⟩
    fuelBound := ⟨p, fun c => le_refl _⟩
    agree := fun c => (hq c).2 }⟩

/-- T7 exactness as an iff of nonemptiness (kernel gluing of the
two directions above). -/
theorem checkerCoding_iff_decomp {Qb : Cost → Bool} :
    Nonempty (CheckerOf Qb) ↔ Nonempty (CheckerCodingDecomp Qb) :=
  ⟨fun ⟨h⟩ => codingDecomp_of_checkerOf h,
   fun ⟨D⟩ => ⟨checkerOf_of_codingDecomp D⟩⟩

/-- T7 subfield census: encoding, simulation, fuel bound,
agreement. -/
inductive CheckerSubterm where
  | t7EncPair
  | t7Sim
  | t7Fuel
  | t7Agree
deriving DecidableEq, Repr

/-- T7 subfield classification: encoding discharged (banked
core pair lemmas); fuel statement-level forms discharged,
instantiation open; simulation and agreement open
formalization. -/
def classifyChecker : CheckerSubterm → TermClass
  | .t7EncPair => .engineering
  | .t7Sim => .formalization
  | .t7Fuel => .formalization
  | .t7Agree => .formalization

theorem classifyChecker_enc : classifyChecker .t7EncPair = .engineering := rfl
theorem classifyChecker_sim : classifyChecker .t7Sim = .formalization := rfl
theorem classifyChecker_fuel : classifyChecker .t7Fuel = .formalization := rfl
theorem classifyChecker_agree : classifyChecker .t7Agree = .formalization := rfl

/-! ## 10. T7-sim formalization (loop_transfer_t7sim_01)

Clone decider signature (quoted, clone `cslib-frontier-latest` rev
4e305867, read-only): `exists_accThrSAT_decider`
(ThrSAT.lean:761-771) gives, for every `m d : ℕ`, constants
`0 < ε < δ < 1`, `0 < c₀`, and `decideSAT T S` with
`ComputableInOWithOutput decideSAT (encAccThrCircuit 1) encBool T S`
(ThrSAT.lean:765), correctness
`decideSAT c = true ↔ ∃ x : BitString c.1, c.2.eval m x 0 = true`
under `topDepth ≤ d` and the encoding-length guard, and the runtime
bound. `ComputableInOWithOutput` is defined at
ResourceBounds.lean:117-120 (`∃ c, ComputableInTimeAndSpace ... ∧
∀ a, (encOut (f a)).length ≤ c * (S a + 1)`; machines have binary
alphabet and finitely many states, ResourceBounds.lean:18-19). The
machine interface is `MultiTapeMachine`
(Machine.lean:156-162: `initial`, transition table `tr`);
`initialConfig` is Machine.lean:170-174.

Route decision. Route (a) via `TM2SimByOCode` (SlotIIAtom:4252-4261:
`tm : Turing.BoolOracleFinTM2`, `enc : Cost → List (tm.Γ tm.k₀)`,
halting `tm2Run ... = some cfg` with `cfg.1 = none` simulated at
`q.eval (c.1 + c.2)` fuel on `Nat.pair c.1 c.2`, verdict
`cfg.stk tm.k₁ = [z]`) does NOT match the clone directly: the clone
machine is a general deterministic multi-tape machine (not
`BoolOracleFinTM2`), its input encoding is `encAccThrCircuit 1`
(not a `Cost`-indexed tape list), and its output is `encBool`
(not a `[z]` output stack). Route (a) therefore needs a named
clone→TM2 port field (stated below as `CloneToTM2Port`, OPEN); its
conditional bridge `checker_runs_of_tm2_port` is discharged glue.
Primary route taken: (b) direct simulation. The one-step fields of
`CloneStepSimFields` are NAMED hypotheses (each is one clone
transition fact: initial-config, one-step correspondence,
halt/output reading, run completeness), not discharged; the
induction lifting one step to a full run
(`cloneRun_iterCodeRun`, `t7sim_runs_of_fields`) and the fuel
composition (`t7fuel_poly_of_bounds`) are DISCHARGED conditional
on those fields and on the named `IterateToSingleField`
compilation field (OPEN). No simulation content is claimed
unconditionally. -/

/-- Abstract clone run: `k` iterations of the (deterministic)
clone step function. The step-function form is the transition-table
fact of Machine.lean:161-162 (`tr`) at the deterministic choice. -/
def cloneRun {State : Type} (step : State → Option State) :
    Nat → State → Option State
  | 0, st => some st
  | k + 1, st => (step st).bind (cloneRun step k)

/-- One external OCode step-code evaluation (output code projected
out), at fuel `B + x + 1`. -/
def stepCodeRun (chkStep : OCode) (B x : Nat) : Option Nat :=
  (OEvalnQ (fun _ => false) (B + x + 1) chkStep x).map Prod.fst

/-- External iteration of the step code, `k` times. -/
def iterCodeRun (chkStep : OCode) (B : Nat) : Nat → Nat → Option Nat
  | 0, x => some x
  | k + 1, x => (stepCodeRun chkStep B x).bind (iterCodeRun chkStep B k)

/-- NAMED clone-step hypothesis fields for T7-sim route (b). Each
field is one clone machine transition fact (quoted in the section
docstring); NONE is discharged here:
- `init_code`: initial configuration correspondence
  (`initialConfig`, Machine.lean:170-174, over the `encInput`
  encoding of ThrSAT.lean:765);
- `step_code`: one-step simulation correspondence (transition
  table `tr`, Machine.lean:161-162);
- `halt_iff`: halted-state output reading (`encBool` output of
  `ComputableInOWithOutput`, ResourceBounds.lean:117-120);
- `run_exists`: halting completeness of the decider machine
  (`ComputableInTimeAndSpace` computes `decideSAT`). -/
structure CloneStepSimFields (CircT State : Type)
    (decode : Cost → CircT) (encInput : CircT → List Bool)
    (init : List Bool → State) (step : State → Option State)
    (encode : State → Nat) (haltOut : State → Bool)
    (outOfCode : Nat → Nat) where
  chkStep : OCode
  B : Nat
  init_code : ∀ c, encode (init (encInput (decode c))) = Nat.pair c.1 c.2
  step_code : ∀ st st', step st = some st' →
    stepCodeRun chkStep B (encode st) = some (encode st')
  halt_iff : ∀ st, step st = none →
    (outOfCode (encode st) = 0 ↔ haltOut st = true)
  run_exists : ∀ c, ∃ k st',
    cloneRun step k (init (encInput (decode c))) = some st' ∧
    step st' = none

/-- NAMED bounded-iteration compilation field (OPEN, not
discharged): the externally iterated step code is a single OCode
checker at fuel `fuelOf k x`, with the per-step fuel bound. This
is the `prec`-iteration compilation owed by route (b). -/
structure IterateToSingleField (chkStep : OCode) (B : Nat)
    (outOfCode : Nat → Nat) where
  chk : OCode
  fuelOf : Nat → Nat → Nat
  agree_iter : ∀ {k x y}, iterCodeRun chkStep B k x = some y →
    ∃ q, OEvalnQ (fun _ => false) (fuelOf k x) chk x = some (outOfCode y, q)
  fuelOf_le : ∀ k x, fuelOf k x ≤ k * (B + x + 1)

/-- T7-sim statement in repo types: an OCode checker runs at the
simulation fuel on `Nat.pair c.1 c.2` inputs, agreeing with the
halted clone state's output on the SAT predicate. -/
def T7SimRuns {CircT State : Type} (decode : Cost → CircT)
    (encInput : CircT → List Bool) (init : List Bool → State)
    (step : State → Option State) (haltOut : State → Bool)
    (chk : OCode) (fuel out : Cost → Nat) : Prop :=
  ∀ c, ∃ k st',
    cloneRun step k (init (encInput (decode c))) = some st' ∧
    step st' = none ∧
    (∃ q, OEvalnQ (fun _ => false) (fuel c) chk (Nat.pair c.1 c.2)
      = some (out c, q)) ∧
    (out c = 0 ↔ haltOut st' = true)

/-- DISCHARGED (induction, OCode grade): the one-step field lifts
to full `k`-step runs. The step field is a hypothesis
(`CloneStepSimFields.step_code`); the induction is proved here. -/
theorem cloneRun_iterCodeRun {State : Type} {step : State → Option State}
    {encode : State → Nat} {chkStep : OCode} {B : Nat}
    (hstep : ∀ st st', step st = some st' →
      stepCodeRun chkStep B (encode st) = some (encode st')) :
    ∀ k st st', cloneRun step k st = some st' →
      iterCodeRun chkStep B k (encode st) = some (encode st') := by
  intro k
  induction k with
  | zero =>
    intro st st' h
    simp only [cloneRun, Option.some.injEq] at h
    subst h
    rfl
  | succ k ih =>
    intro st st' h
    cases hst : step st with
    | none => simp [cloneRun, hst] at h
    | some st1 =>
      have hrun : cloneRun step k st1 = some st' := by
        simpa only [cloneRun, hst, Option.bind_some] using h
      have h2 := ih st1 st' hrun
      simp only [iterCodeRun, hstep st st1 hst, Option.bind_some]
      exact h2

/-- T7-sim runs DISCHARGED conditional on the named fields
(`CloneStepSimFields` + `IterateToSingleField`, both OPEN as
hypotheses): the induction above plus the iteration field give
the single-checker runs statement `T7SimRuns`. The fuel function
is `fuelOf (steps c) (pair c)` for the chosen run lengths. -/
theorem t7sim_runs_of_fields {CircT State : Type}
    {decode : Cost → CircT} {encInput : CircT → List Bool}
    {init : List Bool → State} {step : State → Option State}
    {encode : State → Nat} {haltOut : State → Bool}
    {outOfCode : Nat → Nat}
    (F : CloneStepSimFields CircT State decode encInput init step
      encode haltOut outOfCode)
    (I : IterateToSingleField F.chkStep F.B outOfCode) :
    ∃ (chk : OCode) (fuel out : Cost → Nat),
      T7SimRuns decode encInput init step haltOut chk fuel out := by
  classical
  choose kOf stOf hrun hhalt using F.run_exists
  refine ⟨I.chk,
    fun c => I.fuelOf (kOf c) (Nat.pair c.1 c.2),
    fun c => outOfCode (encode (stOf c)), fun c => ?_⟩
  refine ⟨kOf c, stOf c, hrun c, hhalt c, ?_, F.halt_iff (stOf c) (hhalt c)⟩
  have hiter : iterCodeRun F.chkStep F.B (kOf c) (Nat.pair c.1 c.2)
      = some (encode (stOf c)) := by
    rw [← F.init_code c]
    exact cloneRun_iterCodeRun F.step_code (kOf c) _ _ (hrun c)
  obtain ⟨q, hq⟩ := I.agree_iter hiter
  exact ⟨q, hq⟩

/-- Pair-value bound (fuel half): `Nat.pair a b ≤ (a + b + 1)^2`
(`Nat.pair_lt_max_add_one_sq`). -/
theorem pair_le_sq (c : Cost) :
    Nat.pair c.1 c.2 ≤ (c.1 + c.2 + 1) ^ 2 := by
  have h := Nat.pair_lt_max_add_one_sq c.1 c.2
  have hmax : max c.1 c.2 + 1 ≤ c.1 + c.2 + 1 := by
    have h1 : max c.1 c.2 ≤ c.1 + c.2 :=
      max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    omega
  exact h.le.trans (Nat.pow_le_pow_left hmax 2)

/-- T7-fuel instantiation DISCHARGED conditional on the named
simulation bounds: if the simulation fuel is
`fuelOf (steps c) (pair c)` with `fuelOf k x ≤ k * (B + x + 1)`
(`IterateToSingleField.fuelOf_le`) and the run length `steps c`
is polynomially bounded in `c.1 + c.2` (NAMED hypothesis
`hsteps`, OPEN — not discharged here; the raw ThrSAT runtime
`T` of ThrSAT.lean:765 is exponential in `c.1`, so this bound is
a genuine obligation on the simulation's cost measure, not a
consequence of the clone bound as stated), then the fuel is
bounded by the explicit polynomial
`r * (C B + (X + 1)^2 + 1)`. -/
theorem t7fuel_poly_of_bounds {steps fuel : Cost → Nat} {B : Nat}
    {fuelOf : Nat → Nat → Nat}
    (hfuel : ∀ k x, fuelOf k x ≤ k * (B + x + 1))
    (hsteps : ∃ r : Polynomial Nat, ∀ c, steps c ≤ r.eval (c.1 + c.2))
    (hfeq : ∀ c, fuel c = fuelOf (steps c) (Nat.pair c.1 c.2)) :
    ∃ p : Polynomial Nat, ∀ c, fuel c ≤ p.eval (c.1 + c.2) := by
  obtain ⟨r, hr⟩ := hsteps
  refine ⟨r * (Polynomial.C B + (Polynomial.X + 1) ^ 2 + 1), fun c => ?_⟩
  have hevalp : (r * (Polynomial.C B + (Polynomial.X + 1) ^ 2 + 1)).eval
        (c.1 + c.2)
      = r.eval (c.1 + c.2) * (B + (c.1 + c.2 + 1) ^ 2 + 1) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  rw [hevalp, hfeq c]
  refine (hfuel (steps c) (Nat.pair c.1 c.2)).trans ?_
  have hpair := pair_le_sq c
  have hbound : B + Nat.pair c.1 c.2 + 1 ≤ B + (c.1 + c.2 + 1) ^ 2 + 1 := by
    omega
  exact Nat.mul_le_mul (hr c) hbound

/-! ### Route (a) comparison: TM2 port bridge (conditional) -/

/-- NAMED clone→TM2 port field (OPEN, not discharged): the clone
run halts exactly when the TM2 port machine halts with output
stack `[z]` iff the clone halt output is true. This is the field
route (a) would need on top of the banked `TM2SimByOCode`. -/
structure CloneToTM2Port (CircT State : Type)
    (decode : Cost → CircT) (encInput : CircT → List Bool)
    (init : List Bool → State) (step : State → Option State)
    (haltOut : State → Bool)
    (tm : Turing.BoolOracleFinTM2)
    (enc : Cost → List (tm.Γ tm.k₀)) (z : tm.Γ tm.k₁) where
  port_run : ∀ (c : Cost) (k : Nat) (st' : State),
    cloneRun step k (init (encInput (decode c))) = some st' →
    step st' = none →
    ∃ (t : Nat) (cfg : tm.Cfg),
      tm2Run tm (fun _ => false) t (tm.initList (enc c)) = some cfg ∧
      cfg.1 = none ∧ (cfg.stk tm.k₁ = [z] ↔ haltOut st' = true)

/-- Route (a) bridge DISCHARGED (glue): the named port field plus
the banked `TM2SimByOCode` give OCode checker runs agreeing with
the clone halt output. The port field itself is OPEN. -/
theorem checker_runs_of_tm2_port {CircT State : Type}
    {decode : Cost → CircT} {encInput : CircT → List Bool}
    {init : List Bool → State} {step : State → Option State}
    {encode : State → Nat} {haltOut : State → Bool}
    {outOfCode : Nat → Nat}
    {tm : Turing.BoolOracleFinTM2}
    {enc : Cost → List (tm.Γ tm.k₀)} {z : tm.Γ tm.k₁}
    (F : CloneStepSimFields CircT State decode encInput init step
      encode haltOut outOfCode)
    (P : CloneToTM2Port CircT State decode encInput init step haltOut
      tm enc z)
    (hsim : TM2SimByOCode tm enc z) :
    ∃ (chk : OCode) (p : Polynomial Nat),
      ∀ c, ∃ k st' out q,
        cloneRun step k (init (encInput (decode c))) = some st' ∧
        OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk
          (Nat.pair c.1 c.2) = some (out, q) ∧
        (out = 0 ↔ haltOut st' = true) := by
  obtain ⟨chk, p, hsim'⟩ := hsim
  refine ⟨chk, p, fun c => ?_⟩
  obtain ⟨k, st', hrun, hhalt⟩ := F.run_exists c
  obtain ⟨t, cfg, ht, hcfg, hiff⟩ := P.port_run c k st' hrun hhalt
  obtain ⟨out, q, heval, hout⟩ := hsim' c cfg t ht hcfg
  exact ⟨k, st', out, q, hrun, heval, hout.trans hiff⟩

/-! ### T7-agree prep (DEFERRED-TO-BUMP) -/

/-- T7-agree named fields, DEFERRED-TO-BUMP: agreement of the
checker output (`out c = 0`) with `Qb c = true`, via the decoded
circuit's decider correctness. The fields bind the real T2 data
(`decode`, `decideSAT`, `evalSat`, `Qb` at the clone types) as
abstract parameters: that binding is T2, pending the pin bump
(frontierlockstep_03: READY-TO-BUMP NO until the gating items
resolve), and is NOT discharged or faked here. The conjunction
below is exactly the residual agreement obligation. -/
structure T7AgreeFields (CircT : Type) (decode : Cost → CircT)
    (decideSAT : CircT → Bool) (evalSat : CircT → Prop)
    (Qb : Cost → Bool) (out : Cost → Nat) where
  sim_out_iff_decider : ∀ c, out c = 0 ↔ decideSAT (decode c) = true
  decider_correct : ∀ c, decideSAT (decode c) = true ↔ evalSat (decode c)
  qb_iff_evalSat : ∀ c, Qb c = true ↔ evalSat (decode c)

/-- T7-agree DISCHARGED conditional on the named fields above
(DEFERRED-TO-BUMP: the fields themselves are T2 data, not
inhabited here): `out c = 0 ↔ Qb c = true` by transitivity of
the three exact iff fields. -/
theorem agree_of_fields {CircT : Type} {decode : Cost → CircT}
    {decideSAT : CircT → Bool} {evalSat : CircT → Prop}
    {Qb : Cost → Bool} {out : Cost → Nat}
    (A : T7AgreeFields CircT decode decideSAT evalSat Qb out) :
    ∀ c, out c = 0 ↔ Qb c = true :=
  fun c => (A.sim_out_iff_decider c).trans
    ((A.decider_correct c).trans (A.qb_iff_evalSat c).symm)

#print axioms bound_nonneg
#print axioms accThrDecider_of_guarded
#print axioms OEvalnQ_mono
#print axioms tmConstructivePoly_of_checkerOf
#print axioms pair_enc_roundtrip
#print axioms pair_dec_roundtrip
#print axioms fuel_le_eval_id
#print axioms fuel_le_eval_const
#print axioms fuel_le_eval_trans
#print axioms checkerOf_of_codingDecomp
#print axioms codingDecomp_of_checkerOf
#print axioms checkerCoding_iff_decomp
#print axioms guarded_runtime_on_guard
#print axioms transfer_of_hierarchyStep
#print axioms hierarchyStep_of_transfer
#print axioms transfer_iff_hierarchyStep
#print axioms not_decider_of_not_sep
#print axioms sep_iff_exists
#print axioms saved_exponent_le
#print axioms checker_of_coding
#print axioms sep_of_guarded_and_hierarchy
#print axioms engineering_subterms

#print axioms cloneRun_iterCodeRun
#print axioms t7sim_runs_of_fields
#print axioms pair_le_sq
#print axioms t7fuel_poly_of_bounds
#print axioms checker_runs_of_tm2_port
#print axioms agree_of_fields

end TransferDecompShadow
