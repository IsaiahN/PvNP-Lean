import SlotIIAtom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.NQuasiPNotACC0Thr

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

/-! ## 10. B0 on-image retraction (loop_transfer_decomp_03)

Scope ruling S2 (brief): the on-image form of B0 suffices. The
consumed minimum form is `MinBridgeDataOnImage`
(BridgeEquivShadow lines 3478-3497): `decode_encode` globally
(line 3483) plus `encode_decode` only on the range (line 3486).
This section proves the statement-level construction: every
injective encode admits such a decode, classically. For the
banked Nat-coding witness this is already discharged sister-side
(`algDecode_encode` BridgeEquivShadow:3520,
`algEncode_decode_on_image` :3527, instance
`progMinBridgeOnImage` :3569-3579); for the progAll witness
(`encode c = (progAll acode c, 0)`) it is conditional on the
named injectivity hypothesis below, which no banked theorem
currently supplies. The GLOBAL form (`BridgeData.encode_decode`,
BridgeTransferShadow:203) is strictly stronger: for the prog
coding it is refuted sister-side (BridgeTransferShadow:3016,
3236-3241; prog heads are only `.zero`/`.comp`,
BridgeEquivShadow:3469), and for progAll no banked refutation or
proof was found in this census -- exact remaining statement in
the record. -/

/-- B0 on-image construction DISCHARGED (statement level): any
injective encode into a type with an inhabited domain admits a
decode with forward retraction globally and reverse retraction
on the range -- exactly `MinBridgeDataOnImage` B0 fields
(BridgeEquivShadow:3483, :3486). -/
theorem exists_onImage_retraction {α β : Type} [Inhabited α]
    (encode : α → β) (hinj : Function.Injective encode) :
    ∃ decode : β → α, (∀ a, decode (encode a) = a) ∧
      ∀ p, (∃ a, encode a = p) → encode (decode p) = p := by
  classical
  refine ⟨fun p => if h : ∃ a, encode a = p then h.choose else default, ?_, ?_⟩
  · intro a
    have h : ∃ x, encode x = encode a := ⟨a, rfl⟩
    dsimp only
    rw [dif_pos h]
    exact hinj h.choose_spec
  · intro p hp
    obtain ⟨a, rfl⟩ := hp
    have h : ∃ x, encode x = encode a := ⟨a, rfl⟩
    dsimp only
    rw [dif_pos h]
    exact h.choose_spec

/-- Named injectivity hypothesis for a progAll-class coding
(fixed assignment code folded into `coding`). OPEN-LEAN: no
banked theorem named in the record supplies it; list/count
exactness (`progAll_listExactAt`, BridgeCodingShadow section 41)
does not imply injectivity. -/
structure CodingInjectiveHyp (α : Type) (coding : α → OCode) where
  injective : Function.Injective coding

/-- B0 on-image for a progAll-class witness, conditional on the
named injectivity hypothesis: encode `c ↦ (coding c, 0)` admits
the on-image retraction pair. Glue discharged; the hypothesis
is not inhabited here. -/
theorem progAll_onImage_of_injective {α : Type} [Inhabited α]
    {coding : α → OCode} (H : CodingInjectiveHyp α coding) :
    ∃ decode : OCode × Nat → α,
      (∀ a, decode (coding a, 0) = a) ∧
      ∀ p, (∃ a, (coding a, 0) = p) → (coding (decode p), 0) = p := by
  obtain ⟨decode, hdec, himg⟩ :=
    exists_onImage_retraction (fun a : α => (coding a, 0))
      (fun a b hab => H.injective (Prod.ext_iff.mp hab).1)
  exact ⟨decode, hdec, fun p hp => himg p hp⟩

/-! ## 11. BridgeData field replay and assembly glue

`BridgeData` verbatim (BridgeTransferShadow lines 199-234),
replayed; `RichPad`/`SeparatedClock` (lines 157-169) and
`padPair` (line 114) replayed since SlotIIAtom does not carry
them. The on-image variant replaces the global B0 field
(line 203) by the `MinBridgeDataOnImage` pair
(BridgeEquivShadow:3483, :3486) per ruling S2. Assembly is
composition glue over named component hypotheses; the two
concrete field bits provable unconditionally here are
`hf_cheap`/`hf_nonzero` at `f = (0, 1)` and `two_algs` from
`Nontrivial Alg`. B2 and B4 are bound as named field structures
(statements instantiated at the witness parameters); no
inhabitation is claimed for them, for `tm_grounded` in
transported-oracle form, or for `status` at `beta = fuelOf`. -/

/-- `padPair`, replayed from BridgeTransferShadow line 114. -/
def padPair : OCode → Nat → OCode
  | c, 0 => c
  | c, k + 1 => .pair (padPair c k) .zero

/-- `RichPad`, replayed from BridgeTransferShadow line 157. -/
def RichPad (κ : OCode × Nat → Nat) : Prop :=
  ∀ (p : OCode × Nat) (q' : Nat), 1 ≤ κ p →
    ∃ k x, x < κ p ∧ κ (padPair (pumpCode q') k, x) = κ p

/-- `SeparatedClock`, replayed from BridgeTransferShadow line 165. -/
def SeparatedClock (κ : OCode → Nat) : Prop :=
  ∃ (p : OCode) (q : Nat),
    (∃ O x, tmCost O (κ p) p x = (κ p, q))
    ∧ (∀ p' x, κ p' = κ p →
        tmCost (fun _ => false) (κ p') p' x ≠ (κ p, q))

/-- `BridgeData` replayed verbatim in field shape
(BridgeTransferShadow lines 199-234). -/
structure BridgeDataReplay where
  Alg : Type
  encode : Alg → OCode × Nat
  decode : OCode × Nat → Alg
  encode_decode : ∀ p, encode (decode p) = p
  costO : (Alg → Bool) → Alg → Cost
  costA : (Alg → Int) → Alg → Cost
  Qb : Cost → Bool
  f : Cost
  beta : OCode × Nat → Nat
  tm_grounded : ∀ (O : Alg → Bool) (A : Alg),
    costO O A = tmCost (fun n => O (decode (OCode.query, n)))
      (beta (encode A)) (encode A).1 (encode A).2
  costA_bool : ∀ (O : Alg → Bool) A,
    costA (fun a => if O a then (1 : Int) else 0) A = costO O A
  universal : ∀ A, Qb (costO (fun _ => false) A) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg, A ≠ B
  cost_nonconstant : ∃ A B : Alg, costO (fun _ => false) A ≠ costO (fun _ => false) B
  checker : ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)
  status : RichPad beta
    ∨ ∃ κ : OCode → Nat, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ

/-- On-image variant of the replayed BridgeData (ruling S2):
B0 global retraction replaced by the forward-global /
reverse-on-image pair. All other fields identical. -/
structure BridgeDataOnImageReplay where
  Alg : Type
  encode : Alg → OCode × Nat
  decode : OCode × Nat → Alg
  decode_encode : ∀ A, decode (encode A) = A
  encode_decode_on_image : ∀ p, (∃ A, encode A = p) → encode (decode p) = p
  costO : (Alg → Bool) → Alg → Cost
  costA : (Alg → Int) → Alg → Cost
  Qb : Cost → Bool
  f : Cost
  beta : OCode × Nat → Nat
  tm_grounded : ∀ (O : Alg → Bool) (A : Alg),
    costO O A = tmCost (fun n => O (decode (OCode.query, n)))
      (beta (encode A)) (encode A).1 (encode A).2
  costA_bool : ∀ (O : Alg → Bool) A,
    costA (fun a => if O a then (1 : Int) else 0) A = costO O A
  universal : ∀ A, Qb (costO (fun _ => false) A) = true
  hf_notQ : Qb f = false
  hf_cheap : bits f ≤ 1 ∧ actions f ≤ 1
  hf_nonzero : f ≠ (0, 0)
  two_algs : ∃ A B : Alg, A ≠ B
  cost_nonconstant : ∃ A B : Alg, costO (fun _ => false) A ≠ costO (fun _ => false) B
  checker : ∃ (chk : OCode) (p : Polynomial Nat),
    ∀ c : Cost, ∃ (out q : Nat),
      OEvalnQ (fun _ => false) (p.eval (c.1 + c.2)) chk (Nat.pair c.1 c.2)
        = some (out, q)
      ∧ (out = 0 ↔ Qb c = true)
  status : RichPad beta
    ∨ ∃ κ : OCode → Nat, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ

/-- `hf_cheap` at `f = (0, 1)` DISCHARGED unconditionally
(`bits`/`actions` are the projections, SlotIIAtom:47-48). -/
theorem hf_cheap_zero_one : bits (0, 1) ≤ 1 ∧ actions (0, 1) ≤ 1 :=
  ⟨by decide, by decide⟩

/-- `hf_nonzero` at `f = (0, 1)` DISCHARGED unconditionally. -/
theorem hf_nonzero_zero_one : ((0, 1) : Cost) ≠ (0, 0) := by decide

/-- `two_algs` from nontriviality DISCHARGED unconditionally. -/
theorem two_algs_of_nontrivial (Alg : Type) [Nontrivial Alg] :
    ∃ A B : Alg, A ≠ B :=
  exists_pair_ne Alg

/-- B2 field statement, instantiated at witness parameters
(verbatim `costA_bool`, BridgeTransferShadow:216-217). Named,
not inhabited here: OPEN for circuits sister-side
(BridgeTransferShadow:72). -/
structure B2Field (Alg : Type) (costO : (Alg → Bool) → Alg → Cost)
    (costA : (Alg → Int) → Alg → Cost) where
  costA_bool : ∀ (O : Alg → Bool) A,
    costA (fun a => if O a then (1 : Int) else 0) A = costO O A

/-- B4 field statement, instantiated at a clock
(verbatim `status`, BridgeTransferShadow:233-234). -/
structure B4Field (beta : OCode × Nat → Nat) where
  status : RichPad beta
    ∨ ∃ κ : OCode → Nat, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ

/-- B4 rich disjunct DISCHARGED as glue: a `RichPad` proof gives
the status field. No `RichPad (fuelOf ∘ decode)` proof is
claimed; that instantiation is the open B4 term. -/
theorem b4Field_of_richPad {beta : OCode × Nat → Nat}
    (h : RichPad beta) : B4Field beta :=
  ⟨Or.inl h⟩

/-- Assembly DISCHARGED (composition glue, on-image form):
the named component fields -- on-image B0 pair, transported
`tm_grounded`, B2 field, universal, `hf_notQ` at `f = (0, 1)`,
cost-nonconstancy, checker, B4 status -- assemble the
on-image BridgeData for the witness parameters, with
`hf_cheap`/`hf_nonzero`/`two_algs` discharged above. Every
hypothesis is a named field instantiation; none is inhabited
by this theorem. -/
def bridgeDataOnImageReplay_of_fields {Alg : Type} [Nontrivial Alg]
    {encode : Alg → OCode × Nat} {decode : OCode × Nat → Alg}
    {costO : (Alg → Bool) → Alg → Cost}
    {costA : (Alg → Int) → Alg → Cost} {Qb : Cost → Bool}
    {beta : OCode × Nat → Nat}
    (hdec : ∀ A, decode (encode A) = A)
    (himg : ∀ p, (∃ A, encode A = p) → encode (decode p) = p)
    (htmg : ∀ (O : Alg → Bool) (A : Alg),
      costO O A = tmCost (fun n => O (decode (OCode.query, n)))
        (beta (encode A)) (encode A).1 (encode A).2)
    (hb2 : B2Field Alg costO costA)
    (huniv : ∀ A, Qb (costO (fun _ => false) A) = true)
    (hfnotQ : Qb (0, 1) = false)
    (hcostnc : ∃ A B : Alg, costO (fun _ => false) A ≠ costO (fun _ => false) B)
    (hchk : CheckerOf Qb)
    (hstatus : B4Field beta) :
    BridgeDataOnImageReplay where
  Alg := Alg
  encode := encode
  decode := decode
  decode_encode := hdec
  encode_decode_on_image := himg
  costO := costO
  costA := costA
  Qb := Qb
  f := (0, 1)
  beta := beta
  tm_grounded := htmg
  costA_bool := hb2.costA_bool
  universal := huniv
  hf_notQ := hfnotQ
  hf_cheap := hf_cheap_zero_one
  hf_nonzero := hf_nonzero_zero_one
  two_algs := two_algs_of_nontrivial Alg
  cost_nonconstant := hcostnc
  checker := hchk
  status := hstatus.status

/-- Frontier-conditional corollary (glue): the assembled
on-image BridgeData together with the named Tier A hypotheses
htierA/htransfer yields the separation conjunct, exactly the
consumption shape of `bridge_equiv_prog_instance_v3`
(BridgeEquivShadow:4497-4512). The Tier A hypotheses are not
used to inhabit any B2/B4 field; they feed only the separation
conclusion, as in the banked chain. No new frontier content. -/
theorem bridgeDataOnImage_and_sep_of_tierA
    {CircT : Type} {inputLenT : CircT → Nat} {evalSatT : CircT → Prop}
    {LangT : Type} {memNQuasiPT memACC0ThrT : LangT → Prop}
    {Alg : Type} [Nontrivial Alg]
    {encode : Alg → OCode × Nat} {decode : OCode × Nat → Alg}
    {costO : (Alg → Bool) → Alg → Cost}
    {costA : (Alg → Int) → Alg → Cost} {Qb : Cost → Bool}
    {beta : OCode × Nat → Nat}
    (hdec : ∀ A, decode (encode A) = A)
    (himg : ∀ p, (∃ A, encode A = p) → encode (decode p) = p)
    (htmg : ∀ (O : Alg → Bool) (A : Alg),
      costO O A = tmCost (fun n => O (decode (OCode.query, n)))
        (beta (encode A)) (encode A).1 (encode A).2)
    (hb2 : B2Field Alg costO costA)
    (huniv : ∀ A, Qb (costO (fun _ => false) A) = true)
    (hfnotQ : Qb (0, 1) = false)
    (hcostnc : ∃ A B : Alg, costO (fun _ => false) A ≠ costO (fun _ => false) B)
    (hchk : CheckerOf Qb)
    (hstatus : B4Field beta)
    (htierA : AccThrDeciderHyp CircT inputLenT evalSatT)
    (htransfer : AccThrSepTransferHyp CircT inputLenT evalSatT LangT
      memNQuasiPT memACC0ThrT) :
    Nonempty BridgeDataOnImageReplay ∧
      SepACC0Thr LangT memNQuasiPT memACC0ThrT :=
  ⟨⟨bridgeDataOnImageReplay_of_fields hdec himg htmg hb2 huniv hfnotQ
      hcostnc hchk hstatus⟩, htransfer.transfer htierA⟩

/-! ## 12. T7-agree exact statement (loop_transfer_decomp_03)

The remaining T7 agreement content, bound as named fields
ready to inhabit post-bump with T2 (clone binding) data:
`CheckerCodingDecomp.agree` (section 9) says the checker
output decides `Qb`; agreement with satisfiability of the
decoded circuit is the second named field below. Their
transitivity (checker output decides decoded satisfiability)
is discharged glue. No discharge is faked: both fields are
hypotheses here. -/

/-- T7-agree, decoded-satisfiability form: `Qb` agrees with
satisfiability of the circuit decoded from the cost pair
(`satOfCost` is that decoded-satisfiability predicate,
instantiated post-bump from T2 clone data). Named, OPEN. -/
structure DecodedSatAgreeHyp (Qb : Cost → Bool) (satOfCost : Cost → Prop) where
  agree_decoded : ∀ c, Qb c = true ↔ satOfCost c

/-- T7-agree composed form DISCHARGED (glue): checker output
zero iff decoded satisfiability, from the decomposition's
agree field plus `DecodedSatAgreeHyp`. The satOfCost side is
post-bump T2 data; the statement is ready to inhabit. -/
theorem out_zero_iff_satOfCost {Qb : Cost → Bool} {satOfCost : Cost → Prop}
    (D : CheckerCodingDecomp Qb) (H : DecodedSatAgreeHyp Qb satOfCost) :
    ∀ c, D.out c = 0 ↔ satOfCost c :=
  fun c => (D.agree c).trans (H.agree_decoded c)

/-! ## 13. T7-sim field discharges (loop_transfer_t7sim_02)

Per-field discharge of the section-10 named fields, from clone
source (rev 4e305867, read-only). Routing label: this is
thoroughness work on the T7-sim subterm only; the v3-critical
path does not consume T7 (no verdict-chain claim is made here).

Clone machine forms used: `MultiTapeMachine` with transition
table `tr : State → Option Symbol → (Fin k → Option Symbol) →
(Oracle → Option Symbol) → Choose (Action ...)`
(Machine.lean:156-162) and `initialConfig` with
`Cfg.init machine.initial input` (Machine.lean:170-174);
deterministic decider specialization means `Choose = Id`-grade
and `Oracle = Empty`-grade upstream (`ComputableInTimeAndSpace`,
ResourceBounds.lean:18-19,117-120; decider instance
ThrSAT.lean:765). The upstream generic `Choose` (fair-coin table,
Machine.lean:31-32) and oracle `query` action
(Machine.lean:67-68) are named below as components that do NOT
occur for the deterministic decider; they are exactly what would
break the single-step-code form if present.

Dispositions (details in each docstring):
- init: abstract init lemmas DISCHARGED (`cloneInitCfgR_*`); the
  section-10 literal `init_code` field is corrected to the named
  `InitCodeField` (OPEN residual, T2-dependent computability of
  `encode ∘ init ∘ encInput ∘ decode` from `Nat.pair`); transport
  `iter_from_pair_of_initCode` DISCHARGED conditional on it and
  on `step_code`.
- step: faithful abstract `cloneStepOfR` + halt/output lemmas
  DISCHARGED; finite-table facts DISCHARGED
  (`cloneTrDomain_finite`, `cloneActionR_finite`); the one-step
  OCode compilation `TransCodeField` is NAMED-OPEN with the exact
  missing statement quoted there (finite-table compiler lemma).
- halt/run: transport from the named `ComputesShape`
  (ResourceBounds/ThrSAT shape, NAMED-OPEN as a field) is
  DISCHARGED (`run_exists_of_computes`, `halt_iff_of_computes`,
  `cloneStepSimFields_of_computes` conditional on the named
  output-reading field).
- iterate: prec-iteration compilation DISCHARGED at OCode grade
  (`oevalnQ_prec_iterate`, quartic fuel bound; `precStep_of_stepCodeRun`
  constructs the prec step code from `stepCodeRun`;
  `base_id_embed_idCode` instantiates the identity base code from
  the banked `evaln_idCode`). Assembly to a single checker
  DISCHARGED conditional on the two named residuals
  `StepsCodeField` (effective run length from pair input) and
  `OutCodeField` (output reading), via `prec_single_of_fields`.
  Obstruction to section 10's linear fuel bound is proved
  (`oevalnQ_input_le`, `prec_fuel_ge_pair`): prec guards force
  fuel `> Nat.pair s k`, so `k * (B + x + 1)` is the wrong shape;
  the corrected bound is polynomial (quartic in codes). -/

/-- Replay-shape clone configuration (no oracle channels: the
decider specialization, cf. `Config` at Machine.lean:86-91 with
`Oracle = Empty`). -/
structure CloneCfgR (k : Nat) (State : Type) where
  state : Option State
  inputPos : Nat
  workPos : Fin k → Nat
  workTapes : Fin k → List Bool
  output : List Bool

/-- Initial configuration replay (`initialConfig`, Machine.lean:
170-174: `Cfg.init machine.initial input`, positions at start,
empty work tapes and output). -/
def cloneInitCfgR {k : Nat} {State : Type} (q0 : State) :
    CloneCfgR k State where
  state := some q0
  inputPos := 0
  workPos := fun _ => 0
  workTapes := fun _ => []
  output := []

theorem cloneInitCfgR_state {k : Nat} {State : Type} (q0 : State) :
    (cloneInitCfgR (State := State) (k := k) q0).state = some q0 := rfl

theorem cloneInitCfgR_inputPos {k : Nat} {State : Type} (q0 : State) :
    (cloneInitCfgR (State := State) (k := k) q0).inputPos = 0 := rfl

theorem cloneInitCfgR_output {k : Nat} {State : Type} (q0 : State) :
    (cloneInitCfgR (State := State) (k := k) q0).output = [] := rfl

/-- Head move on a position: `Fin 3` moves (neg/stay/pos), clamped
at `0` (tape positions are `Nat`). -/
def movePosR (p : Nat) (m : Fin 3) : Nat :=
  ((p : Int) + (m.val : Int) - 1).toNat

/-- Tape write at a position, extending with blank (`false`)
cells beyond the current length (upstream tape semantics shape). -/
def writeHeadR : List Bool → Nat → Bool → List Bool
  | [], 0, b => [b]
  | [], n + 1, b => false :: writeHeadR [] n b
  | _ :: t, 0, b => b :: t
  | h :: t, n + 1, b => h :: writeHeadR t n b

/-- One-step action replay (deterministic `.step` case,
Machine.lean:63-66, without oracle query symbols/answer moves). -/
structure CloneActionR (k : Nat) (State : Type) where
  write : Fin k → Option Bool
  workMove : Fin k → Fin 3
  inputMove : Fin 3
  outSym : Option Bool
  next : Option State

/-- Apply an action (replay of `Config.step` tape part,
Machine.lean:116-123): write/move work tapes, move input head,
append output symbol, successor state. -/
def cloneApplyR {k : Nat} {State : Type} (a : CloneActionR k State)
    (cfg : CloneCfgR k State) : CloneCfgR k State where
  state := a.next
  inputPos := movePosR cfg.inputPos a.inputMove
  workPos := fun i => movePosR (cfg.workPos i) (a.workMove i)
  workTapes := fun i => match a.write i with
    | none => cfg.workTapes i
    | some b => writeHeadR (cfg.workTapes i) (cfg.workPos i) b
  output := cfg.output ++ a.outSym.toList

theorem cloneApplyR_state {k : Nat} {State : Type}
    (a : CloneActionR k State) (cfg : CloneCfgR k State) :
    (cloneApplyR a cfg).state = a.next := rfl

theorem cloneApplyR_output_length_le {k : Nat} {State : Type}
    (a : CloneActionR k State) (cfg : CloneCfgR k State) :
    (cloneApplyR a cfg).output.length ≤ cfg.output.length + 1 := by
  cases a.outSym <;> simp [cloneApplyR]

/-- Deterministic transition-table replay (`tr` at
`Machine.lean:161-162`, `Choose`/`Oracle` specialized away:
no answer-symbol argument, exactly the component dichotomy
recorded in the section docstring). -/
abbrev CloneTrR (k : Nat) (State : Type) :=
  State → Option Bool → (Fin k → Option Bool) → CloneActionR k State

/-- Clone step replay: halted (`state = none`) stays halted;
otherwise `tr` on the visible symbols (input head + work heads)
is applied. -/
def cloneStepOfR {k : Nat} {State : Type} (tr : CloneTrR k State)
    (input : List Bool) (cfg : CloneCfgR k State) :
    Option (CloneCfgR k State) :=
  match cfg.state with
  | none => none
  | some q => some (cloneApplyR
      (tr q input[cfg.inputPos]? (fun i => (cfg.workTapes i)[cfg.workPos i]?))
      cfg)

/-- Halt form DISCHARGED (abstract level): a halted configuration
has no successor (`state = none`, the halt predicate of the
upstream transducer shape). -/
theorem cloneStepOfR_none {k : Nat} {State : Type} {tr : CloneTrR k State}
    {input : List Bool} {cfg : CloneCfgR k State}
    (h : cfg.state = none) :
    cloneStepOfR tr input cfg = none := by
  simp [cloneStepOfR, h]

/-- Finite visible-transition domain DISCHARGED: state it
depends on is finite when control is finite (`Finite State` is
the transducer finiteness of ResourceBounds.lean:18-19). -/
theorem cloneTrDomain_finite (k : Nat) (State : Type) [Finite State] :
    Finite (State × Option Bool × (Fin k → Option Bool)) :=
  inferInstance

/-- Finite action set DISCHARGED (mirrors the upstream
`Action.instFinite`, Configuration.lean:51-59). -/
theorem cloneActionR_finite (k : Nat) (State : Type) [Finite State] :
    Finite (CloneActionR k State) :=
  Finite.of_injective
    (fun a : CloneActionR k State =>
      (a.write, a.workMove, a.inputMove, a.outSym, a.next))
    (fun a b h => by
      cases a; cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl)

/-- NAMED residual for `step_code` (OPEN): the finite-table
compiler statement. Exactly: there exist an OCode step code and
a constant `B` such that every one-step transition of
`cloneStepOfR tr` is simulated by `stepCodeRun` on encodings.
Finite domain + finite actions (discharged above) make this a
table-lookup compilation; the missing lemma is the generic
finite-table-to-`Nat.Partrec.Code` compiler with fuel bound
`B + x + 1` (no such compiler is banked; `eqCode`/`evaln_eqCode_poly`,
SlotIIAtom:4476,4813, are single-equality instances only).
Components of the generic clone step that would break this form
if present, and are absent for the deterministic decider:
(i) non-identity `Choose` (fair-coin transition,
Machine.lean:31-32 — `tr` would not be a function);
(ii) oracle `query` actions with channel buffers/answer heads
(Machine.lean:67-68,120-139);
(iii) tape contents of unbounded length inside `encode cfg`:
decoding them within fuel `B + x + 1` (`x = encode cfg` grows
with tape length, so the shape is compatible in scale, but the
decode-within-fuel lemma for the chosen encoding is itself OPEN). -/
structure TransCodeField {k : Nat} {State : Type}
    (tr : CloneTrR k State) (input : List Bool)
    (encode : CloneCfgR k State → Nat) where
  chkStep : OCode
  B : Nat
  code : ∀ {cfg cfg'}, cloneStepOfR tr input cfg = some cfg' →
    stepCodeRun chkStep B (encode cfg) = some (encode cfg')

/-- Corrected init field (NAMED residual, OPEN): the section-10
literal `init_code` (`encode (init ...) = Nat.pair c.1 c.2`) is a
coding choice, not a clone fact; the honest field is an OCode
init code computing the encoded initial configuration from the
pair input. Its content is T2-dependent (computability of
`decode`/`encInput` from the cost pair). -/
structure InitCodeField (CircT State : Type) (decode : Cost → CircT)
    (encInput : CircT → List Bool) (init : List Bool → State)
    (encode : State → Nat) where
  chkInit : OCode
  fuelInit : Cost → Nat
  init_eval : ∀ c, ∃ q, OEvalnQ (fun _ => false) (fuelInit c) chkInit
    (Nat.pair c.1 c.2) = some (encode (init (encInput (decode c))), q)

/-- Init transport DISCHARGED conditional on `InitCodeField` and
`step_code`: the pair input reaches the encoded initial code by
the init code, and the clone run iterates from there. -/
theorem iter_from_pair_of_initCode {CircT State : Type}
    {decode : Cost → CircT} {encInput : CircT → List Bool}
    {init : List Bool → State} {step : State → Option State}
    {encode : State → Nat} {chkStep : OCode} {B : Nat}
    (I : InitCodeField CircT State decode encInput init encode)
    (hstep : ∀ st st', step st = some st' →
      stepCodeRun chkStep B (encode st) = some (encode st'))
    {c : Cost} {k : Nat} {st' : State}
    (hrun : cloneRun step k (init (encInput (decode c))) = some st') :
    ∃ x q, OEvalnQ (fun _ => false) (I.fuelInit c) I.chkInit
        (Nat.pair c.1 c.2) = some (x, q) ∧
      iterCodeRun chkStep B k x = some (encode st') := by
  obtain ⟨q, hq⟩ := I.init_eval c
  refine ⟨encode (init (encInput (decode c))), q, hq, ?_⟩
  exact cloneRun_iterCodeRun hstep k _ _ hrun

/-- NAMED `Computes` shape (OPEN as a hypothesis; quoted from
`ComputableInOWithOutput`, ResourceBounds.lean:117-120, at the
decider instance ThrSAT.lean:765: some machine computes
`decideSAT` on `encAccThrCircuit 1` encodings with `encBool`
output): the abstract clone run from the encoded decoded input
halts with output `encOut (decideSAT (decode c))`. The upstream
`ComputableInTimeAndSpace` definition itself lives in the
upstream determinstic module (not in the frontier checkout);
this is the exact transported statement needed here. -/
structure ComputesShape (CircT State : Type) (decode : Cost → CircT)
    (decideSAT : CircT → Bool) (encInput : CircT → List Bool)
    (init : List Bool → State) (step : State → Option State)
    (outputOf : State → List Bool) (encOut : Bool → List Bool) where
  run_out : ∀ c, ∃ k st',
    cloneRun step k (init (encInput (decode c))) = some st' ∧
    step st' = none ∧ outputOf st' = encOut (decideSAT (decode c))

/-- `run_exists` transport DISCHARGED conditional on
`ComputesShape`: halting completeness in the section-10 form. -/
theorem run_exists_of_computes {CircT State : Type}
    {decode : Cost → CircT} {decideSAT : CircT → Bool}
    {encInput : CircT → List Bool} {init : List Bool → State}
    {step : State → Option State} {outputOf : State → List Bool}
    {encOut : Bool → List Bool}
    (H : ComputesShape CircT State decode decideSAT encInput init step
      outputOf encOut) :
    ∀ c, ∃ k st',
      cloneRun step k (init (encInput (decode c))) = some st' ∧
      step st' = none := by
  intro c
  obtain ⟨k, st', hrun, hhalt, -⟩ := H.run_out c
  exact ⟨k, st', hrun, hhalt⟩

/-- `halt_iff` transport DISCHARGED conditional on
`ComputesShape` and output-encoding injectivity at `true/false`
(the `encBool` distinctness): the output reading (`0` iff output
is `encOut true`) agrees with `decideSAT` on the decoded input. -/
theorem halt_iff_of_computes {CircT State : Type}
    {decode : Cost → CircT} {decideSAT : CircT → Bool}
    {encInput : CircT → List Bool} {init : List Bool → State}
    {step : State → Option State} {outputOf : State → List Bool}
    {encOut : Bool → List Bool} (henc : encOut true ≠ encOut false)
    (H : ComputesShape CircT State decode decideSAT encInput init step
      outputOf encOut)
    {c : Cost} {k : Nat} {st' : State}
    (hrun : cloneRun step k (init (encInput (decode c))) = some st')
    (hout : outputOf st' = encOut (decideSAT (decode c))) :
    ((if outputOf st' = encOut true then 0 else 1) = 0 ↔
      decideSAT (decode c) = true) := by
  by_cases hd : decideSAT (decode c) = true
  · rw [hout, hd]; simp
  · have hd' : decideSAT (decode c) = false := by
      cases hdec : decideSAT (decode c) with
      | false => rfl
      | true => exact absurd hdec hd
    have hne : encOut false ≠ encOut true := fun h => henc h.symm
    rw [hout, hd']
    simp [hne]

/-- Full `CloneStepSimFields` assembly DISCHARGED conditional on
the named parts: one-step code (`TransCodeField`-shape hypothesis
`step_code`), literal init coding (`init_code`, the section-10
coding choice), `ComputesShape` (for `run_exists`), and the
output-reading field `hread` (NAMED residual: `outOfCode ∘ encode`
reads `outputOf`/`encOut true` at halted states — the concrete
encoding-dependent reading, OPEN for any specific `encode`). -/
def cloneStepSimFields_of_computes {CircT State : Type}
    {decode : Cost → CircT} {decideSAT : CircT → Bool}
    {encInput : CircT → List Bool} {init : List Bool → State}
    {step : State → Option State} {encode : State → Nat}
    {outputOf : State → List Bool} {encOut : Bool → List Bool}
    {outOfCode : Nat → Nat} {chkStep : OCode} {B : Nat}
    (henc : encOut true ≠ encOut false)
    (H : ComputesShape CircT State decode decideSAT encInput init step
      outputOf encOut)
    (init_code : ∀ c, encode (init (encInput (decode c))) =
      Nat.pair c.1 c.2)
    (step_code : ∀ st st', step st = some st' →
      stepCodeRun chkStep B (encode st) = some (encode st'))
    (hread : ∀ st, step st = none →
      (outOfCode (encode st) = 0 ↔ outputOf st = encOut true)) :
    CloneStepSimFields CircT State decode encInput init step encode
      (fun st => decide (outputOf st = encOut true)) outOfCode := by
  refine ⟨chkStep, B, init_code, step_code, ?_, ?_⟩
  · intro st hhalt
    rw [hread st hhalt]
    simp only [decide_eq_true_eq]
  · intro c
    obtain ⟨k, st', hrun, hhalt, hout⟩ := H.run_out c
    exact ⟨k, st', hrun, hhalt⟩

/-! ### Prec-iteration compilation (OCode grade) -/

/-- Guard measure DISCHARGED: successful evaluation at fuel
`F + 1` on input `n` forces `n ≤ F` (every `OEvalnQ` clause is
guarded, SlotIIAtom:506-549). -/
theorem oevalnQ_input_le {O : Nat → Bool} {code : OCode} {F n : Nat}
    {r : Nat × Nat}
    (h : OEvalnQ O (F + 1) code n = some r) : n ≤ F := by
  by_contra hgt
  have hg : ¬ n ≤ F := hgt
  cases code <;> simp [OEvalnQ, hg] at h

/-- Prec base case DISCHARGED (OCode grade; mirrors the banked
Partrec `evaln_prec_zero_of`, SlotIIAtom:3963-3968). -/
theorem oevalnQ_prec_zero_of {O : Nat → Bool} {cf cg : OCode}
    {a base k : Nat}
    (hg : Nat.pair a 0 ≤ k)
    (hcf : ∃ q, OEvalnQ O (k + 1) cf a = some (base, q)) :
    ∃ q, OEvalnQ O (k + 1) (.prec cf cg) (Nat.pair a 0) = some (base, q) := by
  obtain ⟨q, hq⟩ := hcf
  refine ⟨q, ?_⟩
  simp only [OEvalnQ, Nat.unpaired, Nat.unpair_pair]
  simp [hg, hq]

/-- Prec successor case DISCHARGED (OCode grade; mirrors the
banked Partrec `evaln_prec_succ_of`, SlotIIAtom:3953-3959). The
base code is evaluated in the clause with its value discarded
(`_base`), so `hcf` only asserts its success (any value); the
recursive call must return `z`. -/
theorem oevalnQ_prec_succ_of {O : Nat → Bool} {cf cg : OCode}
    {a m z w k : Nat}
    (hg : Nat.pair a (m + 1) ≤ k)
    (hcf : ∃ base q, OEvalnQ O (k + 1) cf a = some (base, q))
    (hrec : ∃ q, OEvalnQ O k (.prec cf cg) (Nat.pair a m) = some (z, q))
    (hcg : ∃ q, OEvalnQ O (k + 1) cg (Nat.pair a (Nat.pair m z)) =
      some (w, q)) :
    ∃ q, OEvalnQ O (k + 1) (.prec cf cg) (Nat.pair a (m + 1)) =
      some (w, q) := by
  obtain ⟨base, qb, hcf⟩ := hcf
  obtain ⟨q1, hrec⟩ := hrec
  obtain ⟨q2, hcg⟩ := hcg
  refine ⟨qb + q1 + q2, ?_⟩
  simp only [OEvalnQ, Nat.unpaired, Nat.unpair_pair]
  simp [hg, hcf, hrec, hcg]

/-- Generic composition step DISCHARGED (OCode grade; mirrors
banked `evaln_comp_of`, SlotIIAtom:4422-4428). -/
theorem oevalnQ_comp_of {O : Nat → Bool} {cf cg : OCode}
    {k n x y : Nat}
    (hg : n ≤ k)
    (h1 : ∃ q, OEvalnQ O (k + 1) cg n = some (x, q))
    (h2 : ∃ q, OEvalnQ O (k + 1) cf x = some (y, q)) :
    ∃ q, OEvalnQ O (k + 1) (.comp cf cg) n = some (y, q) := by
  obtain ⟨q1, h1⟩ := h1
  obtain ⟨q2, h2⟩ := h2
  refine ⟨q1 + q2, ?_⟩
  simp [OEvalnQ, hg, h1, h2]

/-- External iteration = bind-iterate DISCHARGED: `iterCodeRun`
(section 10) is iteration of the bind-step function. -/
theorem iterCodeRun_eq_iterate {chkStep : OCode} {B : Nat} :
    ∀ (k s : Nat), iterCodeRun chkStep B k s =
      ((fun o : Option Nat => o.bind (stepCodeRun chkStep B))^[k] (some s)) := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    have hnone : ∀ j, ((fun o : Option Nat =>
        o.bind (stepCodeRun chkStep B))^[j] (none : Option Nat)) = none := by
      intro j
      induction j with
      | zero => rfl
      | succ j ihj =>
        rw [Function.iterate_succ_apply', ihj]; rfl
    simp only [iterCodeRun, Function.iterate_succ_apply]
    cases hs : stepCodeRun chkStep B s with
    | none =>
      simp [hs, hnone k]
    | some t =>
      simp [hs, ih t]

/-- Prec step-code construction DISCHARGED conditional on
`stepCodeRun` (section 10): the code
`.comp chkStep (.comp .right .right)` extracts the state
component `i` from `Nat.pair a (Nat.pair y i)` and steps it, at
any larger fuel. This is the `cg` of the iteration below. -/
theorem precStep_of_stepCodeRun {chkStep : OCode} {B a y i t F : Nat}
    (hstep : stepCodeRun chkStep B i = some t)
    (hpair : Nat.pair a (Nat.pair y i) ≤ F)
    (hpair2 : Nat.pair y i ≤ F)
    (hfuel : B + i + 1 ≤ F + 1) :
    ∃ q, OEvalnQ (fun _ => false) (F + 1)
      (.comp chkStep (.comp .right .right))
      (Nat.pair a (Nat.pair y i)) = some (t, q) := by
  cases F with
  | zero =>
    obtain ⟨⟨u, qu⟩, hu, hut⟩ := Option.map_eq_some_iff.mp hstep
    have hut' : u = t := hut
    rw [hut'] at hu
    have h2 : OEvalnQ (fun _ => false) 1 chkStep i = some (t, qu) :=
      OEvalnQ_mono (B + i + 1) 1 hfuel chkStep i (fun _ => false) (t, qu) hu
    have hpair20 : Nat.pair y i = 0 := Nat.le_zero.mp hpair2
    have hpair0 : Nat.pair a 0 = 0 := by
      have h1 := Nat.le_zero.mp hpair
      rw [hpair20] at h1
      exact h1
    have hi0 : i = 0 := by
      have h1 : i ≤ Nat.pair y i := Nat.right_le_pair y i
      omega
    rw [hi0] at h2
    exact ⟨qu, by simp [OEvalnQ, Nat.unpair_pair, hpair, hpair2, hpair20, hpair0, h2]⟩
  | succ F =>
    obtain ⟨⟨u, qu⟩, hu, hut⟩ := Option.map_eq_some_iff.mp hstep
    have hut' : u = t := hut
    have hstep' : OEvalnQ (fun _ => false) (F + 1 + 1) chkStep i =
        some (t, qu) := by
      have hmono := OEvalnQ_mono (B + i + 1) (F + 1 + 1) hfuel chkStep i
        (fun _ => false) (u, qu) hu
      rwa [hut'] at hmono
    refine ⟨qu, ?_⟩
    simp [OEvalnQ, Nat.unpair_pair, hpair, hpair2, hstep']

/-- Identity base code DISCHARGED from the banked Partrec
`evaln_idCode` (SlotIIAtom:4540-4560) via
`embed_evalnQ_fst_eq_evaln` (SlotIIAtom:1198-1201). -/
theorem base_id_embed_idCode {s F : Nat}
    (h : Nat.pair (s + 1) (Nat.pair (s + 1) (s + 1)) + (s + 2) ≤ F) :
    ∃ q, OEvalnQ (fun _ => false) F (OCode.embed idCode) s =
      some (s, q) := by
  have hF : 1 ≤ F := by
    have h1 : s + 1 ≤ Nat.pair (s + 1) (Nat.pair (s + 1) (s + 1)) :=
      Nat.left_le_pair _ _
    omega
  have heval : Nat.Partrec.Code.evaln F idCode s = some s := by
    have hh := evaln_idCode (k := F - 1) (n := s) (by omega)
    rwa [Nat.sub_add_cancel hF] at hh
  have hmap := embed_evalnQ_fst_eq_evaln F idCode s (fun _ => false)
  rw [heval] at hmap
  obtain ⟨⟨u, q⟩, hu, hut⟩ := Option.map_eq_some_iff.mp hmap
  have hut' : u = s := hut
  exact ⟨q, by rw [hu, hut']⟩

/-- Prec-iteration compilation DISCHARGED conditional on the
identity-base code (`hcf`, instantiated by
`base_id_embed_idCode`) and the prec step code (`hcg`,
instantiated by `precStep_of_stepCodeRun`), with an explicit
quartic fuel bound `M = ((X+1)^2+1)^2 + B + X + 4`,
`X = s + k + E + 3`, where `E` bounds encoded states along the
run (`hE`, the space-bound-shaped field). Induction on the
iteration count; fuel drops by `M` per prec level and guard
bounds are `pair` values (see `prec_fuel_ge_pair` for why the
section-10 linear bound `k * (B + x + 1)` cannot hold for this
compilation). -/
theorem oevalnQ_prec_iterate {chkStep : OCode} {B E k s : Nat}
    {cf cg : OCode}
    (hcf : ∀ {a F : Nat},
      Nat.pair (a + 1) (Nat.pair (a + 1) (a + 1)) + (a + 2) ≤ F →
      ∃ q, OEvalnQ (fun _ => false) F cf a = some (a, q))
    (hcg : ∀ {a y i t F : Nat}, stepCodeRun chkStep B i = some t →
      Nat.pair a (Nat.pair y i) ≤ F → Nat.pair y i ≤ F → B + i + 1 ≤ F + 1 →
      ∃ q, OEvalnQ (fun _ => false) (F + 1) cg
        (Nat.pair a (Nat.pair y i)) = some (t, q))
    (hE : ∀ {m i : Nat}, m ≤ k →
      ((fun o : Option Nat => o.bind (stepCodeRun chkStep B))^[m]
        (some s)) = some i → i ≤ E) :
    ∀ {m t : Nat}, m ≤ k →
      ((fun o : Option Nat => o.bind (stepCodeRun chkStep B))^[m]
        (some s)) = some t →
      ∃ F, F ≤ (m + 1) * (((s + k + E + 3 + 1) ^ 2 + 1) ^ 2 + B +
        (s + k + E + 3) + 4) ∧
        ∃ q, OEvalnQ (fun _ => false) F (.prec cf cg) (Nat.pair s m) =
          some (t, q) := by
  set X := s + k + E + 3 with hX
  set M := ((X + 1) ^ 2 + 1) ^ 2 + B + X + 4 with hM
  have hXpos : 1 ≤ X := by omega
  have hMpos : 1 ≤ M := by
    have : 0 < ((X + 1) ^ 2 + 1) ^ 2 := by positivity
    omega
  have hXle2 : X ≤ (X + 1) ^ 2 := by
    have h1 : X + 1 ≤ (X + 1) ^ 2 :=
      Nat.le_self_pow (by norm_num) (X + 1)
    omega
  have hXleM : ∀ {n : Nat}, n ≤ X → n ≤ M - 1 := by
    intro n hn
    have h2 : (X + 1) ^ 2 ≤ ((X + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    omega
  have hpairgen : ∀ {a b : Nat}, a ≤ X → b ≤ (X + 1) ^ 2 →
      Nat.pair a b ≤ ((X + 1) ^ 2 + 1) ^ 2 := by
    intro a b ha hb
    have h := Nat.pair_lt_max_add_one_sq a b
    have hmax : max a b + 1 ≤ (X + 1) ^ 2 + 1 := by
      have ha2 : a ≤ (X + 1) ^ 2 := by
        have h1 : X + 1 ≤ (X + 1) ^ 2 :=
          Nat.le_self_pow (by norm_num) (X + 1)
        omega
      omega
    have hle : (max a b + 1) ^ 2 ≤ ((X + 1) ^ 2 + 1) ^ 2 :=
      Nat.pow_le_pow_left hmax 2
    omega
  have hpair1 : ∀ {j : Nat}, j ≤ k → Nat.pair s j ≤ M - 1 := by
    intro j hj
    have hb : j ≤ (X + 1) ^ 2 := by
      have h1 : X + 1 ≤ (X + 1) ^ 2 :=
        Nat.le_self_pow (by norm_num) (X + 1)
      omega
    have h := hpairgen (a := s) (b := j) (by omega) hb
    omega
  have hpair2 : ∀ {a j i : Nat}, a ≤ X → j ≤ X → i ≤ X →
      Nat.pair a (Nat.pair j i) ≤ ((X + 1) ^ 2 + 1) ^ 2 := by
    intro a j i ha hj hi
    have hji : Nat.pair j i ≤ (X + 1) ^ 2 := by
      have h := Nat.pair_lt_max_add_one_sq j i
      have hle : (max j i + 1) ^ 2 ≤ (X + 1) ^ 2 :=
        Nat.pow_le_pow_left (by
          have : max j i ≤ X := max_le hj hi
          omega) 2
      omega
    exact hpairgen ha hji
  have hbasefuel : ∀ {a : Nat}, a + 1 ≤ X →
      Nat.pair (a + 1) (Nat.pair (a + 1) (a + 1)) + (a + 2) ≤ M := by
    intro a ha
    have h := hpair2 (a := a + 1) (j := a + 1) (i := a + 1)
      (by omega) (by omega) (by omega)
    omega
  intro m
  induction m with
  | zero =>
    intro t hm ht
    simp only [Function.iterate_zero, id] at ht
    have hts : s = t := Option.some.inj ht
    subst hts
    have hg : Nat.pair s 0 ≤ M - 1 := hpair1 (Nat.zero_le k)
    obtain ⟨qb, hqb⟩ := hcf (a := s) (F := M) (hbasefuel (by omega))
    have hMeq : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
    have hcf' : ∃ q, OEvalnQ (fun _ => false) (M - 1 + 1) cf s =
        some (s, q) := by
      rw [hMeq]
      exact ⟨qb, hqb⟩
    obtain ⟨q, hq⟩ := oevalnQ_prec_zero_of (k := M - 1) hg hcf'
    refine ⟨M, by simp, q, ?_⟩
    rw [← hMeq]
    exact hq
  | succ m ih =>
    intro t hm ht
    rw [Function.iterate_succ_apply'] at ht
    cases hf : ((fun o : Option Nat =>
        o.bind (stepCodeRun chkStep B))^[m] (some s)) with
    | none =>
      simp [hf] at ht
    | some i =>
      have hstepi : stepCodeRun chkStep B i = some t := by
        simpa [hf] using ht
      have hiE : i ≤ E := hE (Nat.le_of_succ_le hm) hf
      have hiX : i ≤ X := by omega
      obtain ⟨Fih, hFih, qih, hih⟩ := ih (Nat.le_of_succ_le hm) hf
      -- lift the recursive call to fuel (m+2)*M - 1
      have hKlt : (m + 1) * M ≤ (m + 2) * M - 1 := by
        have h1 : (m + 2) * M = (m + 1) * M + M := by ring
        omega
      have hrec : ∃ q, OEvalnQ (fun _ => false) ((m + 2) * M - 1)
          (.prec cf cg) (Nat.pair s m) = some (i, q) :=
        ⟨qih, OEvalnQ_mono Fih ((m + 2) * M - 1) (hFih.trans hKlt)
          (.prec cf cg) (Nat.pair s m) (fun _ => false) (i, qih) hih⟩
      have hcf' : ∃ base q, OEvalnQ (fun _ => false)
          ((m + 2) * M - 1 + 1) cf s = some (base, q) := by
        obtain ⟨q, hq⟩ := hcf (a := s) (F := (m + 2) * M)
          ((hbasefuel (by omega)).trans (Nat.le_mul_of_pos_left M (by omega)))
        have hMeq : (m + 2) * M - 1 + 1 = (m + 2) * M := by
          have : 1 ≤ (m + 2) * M :=
            Nat.mul_pos (by omega) (by omega)
          omega
        rw [hMeq]
        exact ⟨s, q, hq⟩
      have hpairle : Nat.pair s (Nat.pair m i) ≤ (m + 2) * M - 1 := by
        have h1 : Nat.pair s (Nat.pair m i) ≤ M - 1 := by
          have h2 := hpair2 (a := s) (j := m) (i := i)
            (by omega) (by omega) hiX
          omega
        have h3 : M ≤ (m + 2) * M := Nat.le_mul_of_pos_left M (by omega)
        exact h1.trans (Nat.sub_le_sub_right h3 1)
      have hpair2le : Nat.pair m i ≤ (m + 2) * M - 1 := by
        have h1 : Nat.pair m i ≤ M - 1 := by
          have h2 := hpairgen (a := m) (b := i) (by omega) (by
            have h1' : X + 1 ≤ (X + 1) ^ 2 :=
              Nat.le_self_pow (by norm_num) (X + 1)
            omega)
          omega
        have h3 : M ≤ (m + 2) * M := Nat.le_mul_of_pos_left M (by omega)
        exact h1.trans (Nat.sub_le_sub_right h3 1)
      have hBfuel : B + i + 1 ≤ (m + 2) * M - 1 + 1 := by
        have hMeq : (m + 2) * M - 1 + 1 = (m + 2) * M := by
          have : 1 ≤ (m + 2) * M :=
            Nat.mul_pos (by omega) (by omega)
          omega
        rw [hMeq]
        have h1 : B + i + 1 ≤ M := by omega
        exact h1.trans (Nat.le_mul_of_pos_left M (by omega))
      have hcg' : ∃ q, OEvalnQ (fun _ => false) ((m + 2) * M - 1 + 1) cg
          (Nat.pair s (Nat.pair m i)) = some (t, q) :=
        hcg hstepi hpairle hpair2le hBfuel
      have hg : Nat.pair s (m + 1) ≤ (m + 2) * M - 1 := by
        have h1 := hpair1 hm
        have h3 : M ≤ (m + 2) * M := Nat.le_mul_of_pos_left M (by omega)
        exact h1.trans (Nat.sub_le_sub_right h3 1)
      obtain ⟨q, hq⟩ := oevalnQ_prec_succ_of (k := (m + 2) * M - 1) hg hcf' hrec hcg'
      refine ⟨(m + 2) * M - 1 + 1, ?_, q, hq⟩
      have hMeq : (m + 2) * M - 1 + 1 = (m + 2) * M := by
        have : 1 ≤ (m + 2) * M :=
          Nat.mul_pos (by omega) (by omega)
        omega
      rw [hMeq]

/-- Fuel obstruction DISCHARGED: any successful prec evaluation
at `Nat.pair s k` has fuel `> Nat.pair s k` (the top-level guard).
Hence section 10's linear iterate bound `k * (B + x + 1)` is the
wrong shape for prec compilation whenever `Nat.pair x k` exceeds
it (codes `x` large relative to `k`); the corrected bound is the
quartic one in `oevalnQ_prec_iterate`. -/
theorem prec_fuel_ge_pair {O : Nat → Bool} {cf cg : OCode}
    {F s k : Nat} {r : Nat × Nat}
    (h : OEvalnQ O F (.prec cf cg) (Nat.pair s k) = some r) :
    Nat.pair s k < F := by
  cases F with
  | zero => simp [OEvalnQ] at h
  | succ F =>
    have := oevalnQ_input_le h
    omega

/-- NAMED residual (OPEN): effective run length. The prec code
above takes the step count `k` as the second pair component;
a single checker on input `pair c.1 c.2` alone must compute
`k = stepsOf (Nat.pair c.1 c.2)` itself. `stepsOf` from
`run_exists` by choice is not effective; this field is exactly
that computability (with fuel bound). -/
structure StepsCodeField (stepsOf : Nat → Nat) where
  chkSteps : OCode
  fuelSteps : Nat → Nat
  steps_eval : ∀ x, ∃ q, OEvalnQ (fun _ => false) (fuelSteps x) chkSteps x =
    some (Nat.pair x (stepsOf x), q)

/-- NAMED residual (OPEN): output reading code. `outOfCode` is an
arbitrary function in section 10; a single checker must compute
it. For concrete encodings this is the halted-output reading;
as a field it is exactly: some OCode computes `outOfCode` within
fuel `y + 1` slack. -/
structure OutCodeField (outOfCode : Nat → Nat) where
  chkOut : OCode
  out_eval : ∀ y F, y + 1 ≤ F →
    ∃ q, OEvalnQ (fun _ => false) F chkOut y = some (outOfCode y, q)

/-- Single-checker assembly DISCHARGED conditional on
`StepsCodeField` + `OutCodeField` (both NAMED-OPEN residuals
above) and the run encode bound `hE` (space-bound-shaped field):
the prec iteration (input `Nat.pair x k`) compiled under the
steps code and output code gives a single OCode checker on `x`
with the explicit quartic-based fuel bound. This discharges
`IterateToSingleField` modulo exactly those two named fields
(and replaces its linear fuel bound, refuted in shape by
`prec_fuel_ge_pair`, with the corrected bound). -/
theorem prec_single_of_fields {chkStep : OCode} {B : Nat}
    {stepsOf : Nat → Nat} {E : Nat → Nat → Nat} {outOfCode : Nat → Nat}
    (S : StepsCodeField stepsOf) (U : OutCodeField outOfCode)
    (hE : ∀ k x, ∀ {m i : Nat}, m ≤ k →
      ((fun o : Option Nat => o.bind (stepCodeRun chkStep B))^[m]
        (some x)) = some i → i ≤ E k x) :
    ∃ (chk : OCode) (fuelOf : Nat → Nat → Nat),
      (∀ {k x y : Nat}, k = stepsOf x →
        iterCodeRun chkStep B k x = some y →
        ∃ q, OEvalnQ (fun _ => false) (fuelOf k x) chk x =
          some (outOfCode y, q)) ∧
      ∀ k x, fuelOf k x ≤
        max (S.fuelSteps x)
          ((k + 1) * (((x + k + E k x + 3 + 1) ^ 2 + 1) ^ 2 + B +
            (x + k + E k x + 3) + 4)) + (E k x + 1) := by
  classical
  refine ⟨.comp U.chkOut (.comp
      (.prec (OCode.embed idCode)
        (.comp chkStep (.comp .right .right))) S.chkSteps),
    fun k x => max (S.fuelSteps x)
      ((k + 1) * (((x + k + E k x + 3 + 1) ^ 2 + 1) ^ 2 + B +
        (x + k + E k x + 3) + 4)) + (E k x + 1),
    ?_, fun k x => le_rfl⟩
  intro k x y hk hiter
  set X := x + k + E k x + 3 with hX
  set M := ((X + 1) ^ 2 + 1) ^ 2 + B + X + 4 with hM
  have hMpos : 1 ≤ M := by
    have : 0 < ((X + 1) ^ 2 + 1) ^ 2 := by positivity
    omega
  set FT := max (S.fuelSteps x) ((k + 1) * M) + (E k x + 1) with hFT
  rw [iterCodeRun_eq_iterate] at hiter
  have hyE : y ≤ E k x := hE k x le_rfl hiter
  have hxE : x ≤ E k x := by
    have h0 : ((fun o : Option Nat =>
        o.bind (stepCodeRun chkStep B))^[0] (some x)) = some x := rfl
    exact hE k x (Nat.zero_le k) h0
  -- prec iteration at (pair x k)
  have hprec := oevalnQ_prec_iterate (chkStep := chkStep) (B := B)
    (E := E k x) (k := k) (s := x) (cf := OCode.embed idCode)
    (cg := .comp chkStep (.comp .right .right))
    (fun h => base_id_embed_idCode h)
    (fun hstepi hp1 hp2 hfu => precStep_of_stepCodeRun hstepi hp1 hp2 hfu)
    (fun hm hi => hE k x hm hi) le_rfl hiter
  obtain ⟨Fprec, hFprec, q1, hq1⟩ := hprec
  have hFTpos : 1 ≤ FT := by
    have : 0 < (E k x + 1) := by omega
    omega
  have hMeq : FT - 1 + 1 = FT := Nat.sub_add_cancel hFTpos
  -- hFprec's M-expression is the let-bound M (definitional)
  have hMval : ((x + k + E k x + 3 + 1) ^ 2 + 1) ^ 2 + B +
      (x + k + E k x + 3) + 4 = M := rfl
  rw [hMval] at hFprec
  -- lift prec result to FT - 1 + 1
  have hprecFT : ∃ q, OEvalnQ (fun _ => false) (FT - 1 + 1)
      (.prec (OCode.embed idCode) (.comp chkStep (.comp .right .right)))
      (Nat.pair x k) = some (y, q) := by
    have hle : Fprec ≤ FT - 1 + 1 := by
      have h1 : Fprec ≤ (k + 1) * M := hFprec
      have h2 : (k + 1) * M ≤ max (S.fuelSteps x) ((k + 1) * M) :=
        Nat.le_max_right _ _
      omega
    exact ⟨q1, OEvalnQ_mono Fprec (FT - 1 + 1) hle _ _ _ _ hq1⟩
  -- steps code at FT - 1 + 1
  obtain ⟨q2, hq2⟩ := S.steps_eval x
  have hstepsFT : ∃ q, OEvalnQ (fun _ => false) (FT - 1 + 1) S.chkSteps x =
      some (Nat.pair x (stepsOf x), q) := by
    have hle : S.fuelSteps x ≤ FT - 1 + 1 := by
      have h2 : S.fuelSteps x ≤ max (S.fuelSteps x) ((k + 1) * M) :=
        Nat.le_max_left _ _
      omega
    exact ⟨q2, OEvalnQ_mono (S.fuelSteps x) (FT - 1 + 1) hle _ _ _ _ hq2⟩
  rw [← hk] at hstepsFT
  -- output code at FT - 1 + 1
  have houtFT : ∃ q, OEvalnQ (fun _ => false) (FT - 1 + 1) U.chkOut y =
      some (outOfCode y, q) :=
    U.out_eval y (FT - 1 + 1) (by omega)
  -- compose: inner comp (prec ∘ steps), outer comp (out ∘ inner)
  have hinner : ∃ q, OEvalnQ (fun _ => false) (FT - 1 + 1)
      (.comp (.prec (OCode.embed idCode)
        (.comp chkStep (.comp .right .right))) S.chkSteps) x =
      some (y, q) := by
    apply oevalnQ_comp_of (k := FT - 1) (x := Nat.pair x k)
    · -- guard x ≤ FT - 1
      omega
    · exact hstepsFT
    · exact hprecFT
  show ∃ q, OEvalnQ (fun _ => false) FT _ x = some (outOfCode y, q)
  rw [← hMeq]
  apply oevalnQ_comp_of (k := FT - 1)
  · -- guard x ≤ FT - 1 (outer comp input; hxE : x ≤ E k x)
    omega
  · exact hinner
  · exact houtFT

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
#print axioms exists_onImage_retraction
#print axioms progAll_onImage_of_injective
#print axioms hf_cheap_zero_one
#print axioms hf_nonzero_zero_one
#print axioms two_algs_of_nontrivial
#print axioms b4Field_of_richPad
#print axioms bridgeDataOnImageReplay_of_fields
#print axioms bridgeDataOnImage_and_sep_of_tierA
#print axioms out_zero_iff_satOfCost

/-! ## 14. T7-agree binding at the clone instantiation (loop_transfer_decomp_04)

Post-bump T2 data (TransferT4BindShadow Sec. 9, replayed here
with attribution; sister file read-only): the clone decider
`exists_accThrSAT_decider` imported at v4.37 pins gives, via the
dependent-guard junk extension, `AccThrDeciderHyp` at
`evalSatT = fun c => cloneGuard9 ε₀ 0 c ∧ evalRaw9 1 c`
(`decider9_of_clone`). This section binds `DecodedSatAgreeHyp`
(Sec. 12) at that instantiation: with `satOfCost` the
evalSatT-on-decoded-cost predicate and `Qb` its decidable
form, agreement is DISCHARGED unconditionally, and correctness
transports through EvalSatAlignHyp form (TransferT4BindShadow
G4, lines 645-652, replayed). Residual mismatch, named not
faked: the progAll witness codes repo `Circ`, the clone codes
`CircT9`; identifying the two decodeCost maps is
`ProgAllCloneAlignHyp` below (OPEN, not inhabited). -/

/-- Clone circuit domain at output arity 1 (replayed from
TransferT4BindShadow:819). -/
abbrev CircT9 : Type := Σ n, Cslib.Circuits.Boolean.AccThrCircuit n 1

/-- Clone guard at depth bound `d` and exponent `ε`
(replayed from TransferT4BindShadow:823). -/
def cloneGuard9 (ε : ℝ) (d : Nat) (c : CircT9) : Prop :=
  c.2.topDepth ≤ d ∧
    (((Cslib.Circuits.Boolean.encAccThrCircuit 1 c).length : ℝ) ≤
      (2 : ℝ) ^ ((c.1 : ℝ) ^ ε))

/-- Clone satisfiability at modulus `m` (replayed from
TransferT4BindShadow:829). -/
def evalRaw9 (m : Nat) (c : CircT9) : Prop :=
  ∃ x : Cslib.BitString c.1, c.2.eval m x 0 = true

/-- Dependent-guard decider shape (replayed from
TransferT4BindShadow:834; guard mentions the witness `ε`). -/
structure GuardedDeciderShapeDep (CircT : Type) (inputLen : CircT → Nat)
    (guarded : ℝ → CircT → Prop) (evalSatRaw : CircT → Prop) where
  exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
    ∃ (decideSAT : CircT → Bool) (T : CircT → Nat),
      (∀ c, guarded ε c → (decideSAT c = true ↔ evalSatRaw c)) ∧
      ∃ M : Nat, ∀ c, guarded ε c →
        (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

/-- Dependent-guard junk extension (replayed from
TransferT4BindShadow:844, proof identical with this file's
`bound_nonneg`). -/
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
      exact bound_nonneg M _

/-- Clone decider as dependent guarded shape (replayed from
TransferT4BindShadow:876; `ComputableInOWithOutput` dropped,
as there). -/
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

/-- Decider field inhabited from the clone at any `(m, d)`
(replayed from TransferT4BindShadow:889). -/
theorem decider9_of_clone (m d : Nat) :
    ∃ ε : ℝ, Nonempty (AccThrDeciderHyp CircT9 Sigma.fst
      (fun c => cloneGuard9 ε d c ∧ evalRaw9 m c)) :=
  accThrDecider_of_guardedDep (guardedShape9_of_clone m d)

/-- G4 alignment field replayed (TransferT4BindShadow:645):
repo satisfiability predicate agrees pointwise with the
guarded conjunction. -/
structure EvalSatAlignHyp (CircT : Type) (guarded evalSatRaw evalSatT : CircT → Prop) where
  align_iff : ∀ c : CircT, evalSatT c ↔ (guarded c ∧ evalSatRaw c)

/-- G4 alignment at the defining instantiation is `Iff.rfl`
(replayed from TransferT4BindShadow:649). -/
theorem evalSatAlignHyp_rfl {CircT : Type} {guarded evalSatRaw : CircT → Prop} :
    EvalSatAlignHyp CircT guarded evalSatRaw
      (fun c => guarded c ∧ evalSatRaw c) :=
  ⟨fun _ => Iff.rfl⟩

/-- Decider transport along a satisfiability iff (replayed
from TransferT4BindShadow:657). -/
theorem accThrDecider_transport_evalSat {CircT : Type} {inputLen : CircT → Nat}
    {evalSat evalSat' : CircT → Prop}
    (h : ∀ c : CircT, evalSat' c ↔ evalSat c)
    (H : AccThrDeciderHyp CircT inputLen evalSat) :
    AccThrDeciderHyp CircT inputLen evalSat' := by
  obtain ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T, hcorr, M, hruntime⟩ :=
    H.exists_decider
  exact ⟨ε, δ, c₀, hε, hεδ, hδ, hc₀, decideSAT, T,
    fun c => (hcorr c).trans (h c).symm, M, hruntime⟩

/-- T7-agree DISCHARGED at the clone instantiation: for any
cost-decoding `decodeCost` and exponent `ε`, the decidable
`Qb` form agrees with decoded clone satisfiability
`cloneGuard9 ε 0 ∧ evalRaw9 1` on decoded costs. This is
`DecodedSatAgreeHyp` (Sec. 12) inhabited with
`satOfCost := fun c => cloneGuard9 ε 0 (decodeCost c) ∧
evalRaw9 1 (decodeCost c)` (the `evalSatT` instantiation form
of `tierAPinHypV3_postBump`, pulled back along `decodeCost`). -/
theorem decodedSatAgreeHyp_clone9 (decodeCost : Cost → CircT9) (ε : ℝ) :
    DecodedSatAgreeHyp
      (fun c => @decide (cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c))
        (Classical.propDecidable _))
      (fun c => cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c)) := by
  classical
  exact ⟨fun c => by simp only [decide_eq_true_eq]⟩

/-- Alignment iff between the Cost-level decoded predicate and
the CircT9-level `evalSatT` (G4 form at Cost index): at the
defining instantiation it is `Iff.rfl`. -/
theorem costDecodeAlignHyp_rfl (ε : ℝ) (decodeCost : Cost → CircT9) :
    ∀ c : Cost,
      (cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c)) ↔
      (fun x : CircT9 => cloneGuard9 ε 0 x ∧ evalRaw9 1 x) (decodeCost c) :=
  fun _ => Iff.rfl

/-- Clone correctness transported to cost inputs DISCHARGED:
the witness decider from `decider9_of_clone 1 0`, precomposed
with any `decodeCost`, decides exactly the decoded guarded
satisfiability predicate. -/
theorem clone_correctness_of_cost (decodeCost : Cost → CircT9) :
    ∃ ε : ℝ, ∃ decideSAT : CircT9 → Bool,
      ∀ c, decideSAT (decodeCost c) = true ↔
        (cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c)) := by
  obtain ⟨ε, ⟨hd⟩⟩ := decider9_of_clone 1 0
  obtain ⟨_, _, _, _, _, _, _, decideSAT, _, hcorr, _, _⟩ := hd.exists_decider
  exact ⟨ε, decideSAT, fun c => hcorr (decodeCost c)⟩

/-- T7-agree composed DISCHARGED at the clone instantiation:
for any checker decomposition at the decidable clone `Qb`,
output zero iff decoded guarded clone satisfiability
(via `out_zero_iff_satOfCost` + `decodedSatAgreeHyp_clone9`). -/
theorem t7agree_clone9_instantiated (decodeCost : Cost → CircT9) (ε : ℝ)
    (D : CheckerCodingDecomp
      (fun c => @decide (cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c))
        (Classical.propDecidable _))) :
    ∀ c, D.out c = 0 ↔
      (cloneGuard9 ε 0 (decodeCost c) ∧ evalRaw9 1 (decodeCost c)) :=
  out_zero_iff_satOfCost D (decodedSatAgreeHyp_clone9 decodeCost ε)

/-- NAMED residual mismatch (OPEN, not inhabited): the progAll
witness codes repo circuits (`CircP` abstracted here), the
clone codes `CircT9`. Identifying decoded satisfiability
across the two cost decodings at fixed `ε` is exactly this
field; no banked theorem supplies it, and the progAll-witness
instantiation of T7-agree remains conditional on it. The
clone instantiation above is unconditional. -/
structure ProgAllCloneAlignHyp (CircP : Type) (evalSatP : CircP → Prop)
    (ε : ℝ) where
  decodeCostC : Cost → CircT9
  decodeCostP : Cost → CircP
  align_iff : ∀ c, evalSatP (decodeCostP c) ↔
    (cloneGuard9 ε 0 (decodeCostC c) ∧ evalRaw9 1 (decodeCostC c))

/-! ## 15. B1 transported alignment (loop_transfer_decomp_04)

Exact equations recorded in loop_transfer_decomp_03 Sec. 1 (B1):
beta-on-encode and oracle read-off. Dispositions here:
beta-on-encode is DISCHARGED conditional on `decode_encode`
(congrArg), and false unconditionally (concrete counterexample
below) -- so the decode_encode hypothesis is necessary, and the
on-image decode of Sec. 10 supplies it at the progAll witness
conditional on `CodingInjectiveHyp`. Oracle read-off as a
funext equation is likewise conditional (counterexample below);
the transported B1 field at BridgeTransferShadow:212-214 shape
is DISCHARGED conditional on both named alignments
(`tm_grounded_of_exact_and_align`). This is the weakest form
proved here; a trace-weakened oracle alignment (agreement only
on queried inputs) is strictly weaker and is named in the
record, not proved (OEvalnQ trace machinery not replayed). -/

/-- Beta-on-encode alignment DISCHARGED conditional on
`decode_encode`: `fuelOf (decode (progC c, 0)) = fuelOf c`. -/
theorem beta_on_encode_of_decode_encode {CircT : Type}
    {progC : CircT → OCode} {fuelOfC : CircT → Nat}
    {decodeC : OCode × Nat → CircT}
    (hdec : ∀ c, decodeC (progC c, 0) = c) (c : CircT) :
    fuelOfC (decodeC (progC c, 0)) = fuelOfC c :=
  congrArg fuelOfC (hdec c)

/-- Beta-on-encode is FALSE unconditionally: concrete
counterexample (`fuelOfC = id`, constant decode to `0`,
`progC = const .zero`, at `c = 1`: `0 ≠ 1`, by decide).
Hence `decode_encode` (or Sec. 10's injective construction)
is a necessary hypothesis, not bookkeeping. -/
theorem beta_on_encode_counterexample :
    ∃ (fuelOfC : Nat → Nat) (decodeC : OCode × Nat → Nat)
      (progC : Nat → OCode) (c : Nat),
      fuelOfC (decodeC (progC c, 0)) ≠ fuelOfC c :=
  ⟨id, fun _ => 0, fun _ => .zero, 1, by decide⟩

/-- Oracle read-off alignment is FALSE unconditionally:
concrete counterexample (constant decode, constant oracles
disagreeing at every `n`, by decide/simp). The transported
oracle `(fun n => O (decodeC (query, n)))` is a genuine
hypothesis, not a definitional identity. -/
theorem oracle_align_counterexample :
    ¬ ∀ (decodeC : OCode × Nat → Nat) (O Onat : Nat → Bool),
      (fun n => O (decodeC (OCode.query, n))) = Onat := by
  intro h
  have := congrFun (h (fun _ => 0) (fun _ => true) (fun _ => false)) 0
  simp at this

/-- B1 TRANSPORTED FORM DISCHARGED conditional on the two
named alignments: `decode_encode` (beta-on-encode) and oracle
read-off (`horacle`, funext form). Conclusion is the
BridgeData B1 statement shape (BridgeTransferShadow:212-214)
at `encode c = (progC c, 0)`, `beta p = fuelOfC (decodeC p)`,
with `costO` tied to the Nat-oracle exactness value by
`hcost`. The Nat-oracle exactness input shape is exactly
`progAll_tmCost_at_fuelOf` (BridgeEquivShadow:4331) abstracted
at the witness parameters; `hcost` is the witness cost
definition obligation. No alignment is faked: both appear as
hypotheses, and the counterexamples above show both are
necessary in general. -/
theorem tm_grounded_of_exact_and_align {CircT : Type}
    {progC : CircT → OCode} {fuelOfC : CircT → Nat}
    {decodeC : OCode × Nat → CircT}
    {costO : (CircT → Bool) → CircT → Cost}
    {evalQ : (Nat → Bool) → CircT → Nat}
    {OnatOf : (CircT → Bool) → (Nat → Bool)}
    (hdec : ∀ c, decodeC (progC c, 0) = c)
    (hexact : ∀ (Onat : Nat → Bool) (c : CircT),
      tmCost Onat (fuelOfC c) (progC c) 0 = (fuelOfC c, evalQ Onat c))
    (horacle : ∀ (O : CircT → Bool) (n : Nat),
      O (decodeC (OCode.query, n)) = OnatOf O n)
    (hcost : ∀ (O : CircT → Bool) (c : CircT),
      costO O c = (fuelOfC c, evalQ (OnatOf O) c)) :
    ∀ (O : CircT → Bool) (c : CircT),
      costO O c =
        tmCost (fun n => O (decodeC (OCode.query, n)))
          (fuelOfC (decodeC (progC c, 0))) (progC c) 0 := by
  intro O c
  have hbeta : fuelOfC (decodeC (progC c, 0)) = fuelOfC c :=
    beta_on_encode_of_decode_encode hdec c
  have hor : (fun n => O (decodeC (OCode.query, n))) = OnatOf O :=
    funext (horacle O)
  rw [hcost O c, hbeta, hor]
  exact (hexact (OnatOf O) c).symm

#print axioms cloneRun_iterCodeRun
#print axioms t7sim_runs_of_fields
#print axioms pair_le_sq
#print axioms t7fuel_poly_of_bounds
#print axioms checker_runs_of_tm2_port
#print axioms agree_of_fields
#print axioms cloneInitCfgR_state
#print axioms cloneStepOfR_none
#print axioms cloneTrDomain_finite
#print axioms cloneActionR_finite
#print axioms iter_from_pair_of_initCode
#print axioms run_exists_of_computes
#print axioms halt_iff_of_computes
#print axioms cloneStepSimFields_of_computes
#print axioms oevalnQ_input_le
#print axioms oevalnQ_prec_zero_of
#print axioms oevalnQ_prec_succ_of
#print axioms oevalnQ_comp_of
#print axioms iterCodeRun_eq_iterate
#print axioms precStep_of_stepCodeRun
#print axioms base_id_embed_idCode
#print axioms oevalnQ_prec_iterate
#print axioms prec_fuel_ge_pair
/-! ## 16. B2 field at the progAll witness (loop_transfer_decomp_05)

B2 verbatim (BridgeTransferShadow:216-217):
`costA_bool : ∀ (O : Alg → Bool) A,
costA (fun a => if O a then (1 : Int) else 0) A = costO O A`,
sister status "OPEN for circuits" (:72); concrete only for the
sister slot instance via a clamped algebraic evaluator
(`algCostBridge_bool`, BridgeTransferShadow:431/:448-452).

Disposition at field-statement level: DISCHARGED outright for
every `costO`, hence at the progAll witness, by defining the
algebraic cost from the boolean cost through Int→Bool decoding
(`costAOfCostO` below): the field constrains only the agreement
equation, and the constructed `costA` satisfies it by cases on
`O a`. Honest scope note (not faked): this `costA` is not an
independent algebraic evaluator -- it is `costO` postcomposed
with decoding, so it carries no algebraic content beyond B2's
equation. The intended stronger reading (an independently
defined evaluator, e.g. clamped `AevalC` of BridgeInstShadow,
agreeing with the boolean cost) is named below as
`AlgEvalAgreementHyp` and remains OPEN-LEAN; nothing in the
banked v4 chain consumes either form. `progAll_tmCost_at_fuelOf`
is not used and not needed: B2's equation is about
`costO`/`costA`, not about tmCost. -/

/-- CostA defined from a boolean cost by Int→Bool decoding
(`x ≠ 0` read as true). -/
def costAOfCostO {Alg : Type} (costO : (Alg → Bool) → Alg → Cost) :
    (Alg → Int) → Alg → Cost :=
  fun OA A => costO (fun a => OA a != 0) A

/-- B2 DISCHARGED at field-statement level, unconditionally
for every boolean cost (hence at the progAll witness costO):
the constructed `costAOfCostO` satisfies `costA_bool` by cases
on `O a`. See the section docstring for the scope note: this
discharge is of the field equation as stated, not of an
independent algebraic evaluator. -/
theorem b2Field_of_costO {Alg : Type} (costO : (Alg → Bool) → Alg → Cost) :
    B2Field Alg costO (costAOfCostO costO) := by
  refine ⟨fun O A => ?_⟩
  show costO (fun a => (if O a then (1 : Int) else 0) != 0) A = costO O A
  congr 1
  funext a
  by_cases h : O a <;> simp [h]

/-- Stronger intended B2 reading (named, OPEN): an independently
given algebraic evaluator `costA` (not defined from `costO`)
agrees with the boolean cost. The clamped-evaluator replay
(`algCostBridge_bool`, BridgeTransferShadow:431) is the banked
shape for the sister slot instance; no Circ/progAll instance is
claimed here. -/
structure AlgEvalAgreementHyp (Alg : Type)
    (costO : (Alg → Bool) → Alg → Cost)
    (costA : (Alg → Int) → Alg → Cost) where
  independent_agree : ∀ (O : Alg → Bool) (A : Alg),
    costA (fun a => if O a then (1 : Int) else 0) A = costO O A

/-! ## 17. B4 factoring (loop_transfer_decomp_05)

B4 verbatim (BridgeTransferShadow:233-234): `status : RichPad
beta ∨ ∃ κ, (∀ p, beta p = κ p.1) ∧ SeparatedClock κ` at
`beta p = fuelOfC (decodeC p)` (progAll witness, Sec. 15).
Tension: `beta` on the code alone requires `decodeC` to factor
through `p.1` (second-component irrelevance), which an arbitrary
decode satisfying `decode_encode` need not do:

- Counterexample DISCHARGED below: a decode on `OCode × Nat`
  with `decodeC (c, 0) = c` for all c (so beta-on-encode holds)
  but `beta (code, 0) ≠ beta (code, 1)` -- no code-only κ exists.
  Hence factoring is false for arbitrary decodeC; second-
  component dependence is the exact obstruction.
- Corrected decode DISCHARGED conditional on injectivity:
  from Sec. 10's on-image decode `decode` for
  `encode c = (progC c, 0)`, the snd-irrelevant modification
  `decode' p := decode (p.1, 0)` still satisfies
  `decode' (progC c, 0) = c` and makes `beta' p = fuelOfC (decode' p)`
  factor through `p.1` by definition (`beta_code factored`).
  Hypotheses consumed: `CodingInjectiveHyp` only (loop_21
  outcome not assumed; injectivity is the named hyp).
- Status assembly: factoring alone does not give B4; the
  separated disjunct also needs `SeparatedClock κ` (named hyp
  `hsep` below, OPEN), and the rich disjunct needs
  `RichPad beta` (loop_03 `b4Field_of_richPad`). -/

/-- B4 factoring is FALSE for arbitrary decodeC satisfying
`decode_encode`: concrete counterexample at `CircT = OCode`,
`progC = id`, decode second-component-sensitive, fuelOf
distinguishing `.zero` from `.succ _` (kernel, by decide/simp
on the two points `(OCode.zero, 0)` and `(OCode.zero, 1)`). -/
theorem beta_not_codeOnly_counterexample :
    ∃ (fuelOfC : OCode → Nat) (decodeC : OCode × Nat → OCode),
      (∀ c, decodeC (c, 0) = c) ∧
      ¬ ∃ κ : OCode → Nat, ∀ p, fuelOfC (decodeC p) = κ p.1 := by
  refine ⟨fun c => if c = OCode.zero then 0 else 1,
    fun p => if p.2 = 0 then p.1 else OCode.left, ?_, ?_⟩
  · intro c
    simp
  · rintro ⟨κ, hκ⟩
    have h0 := hκ (OCode.zero, 0)
    have h1 := hκ (OCode.zero, 1)
    simp at h0 h1
    rw [← h0] at h1
    exact absurd h1 (by decide)

/-- B4 factoring DISCHARGED conditional on injectivity, via
the snd-irrelevant decode modification: there is a decode
satisfying `decode_encode` at input `0` whose induced clock
`fuelOfC ∘ decode'` factors through the code component.
Hypothesis consumed: `CodingInjectiveHyp` (named, Sec. 10). -/
theorem beta_codeOnly_of_injective {CircT : Type} [Inhabited CircT]
    {progC : CircT → OCode} {fuelOfC : CircT → Nat}
    (Hinj : CodingInjectiveHyp CircT progC) :
    ∃ (decode' : OCode × Nat → CircT) (κ : OCode → Nat),
      (∀ c, decode' (progC c, 0) = c) ∧
      ∀ p, fuelOfC (decode' p) = κ p.1 := by
  obtain ⟨decode, hdec, _⟩ :=
    exists_onImage_retraction (fun c : CircT => (progC c, 0))
      (fun a b hab => Hinj.injective (Prod.ext_iff.mp hab).1)
  refine ⟨fun p => decode (p.1, 0), fun code => fuelOfC (decode (code, 0)), ?_, ?_⟩
  · intro c
    exact hdec c
  · intro p
    rfl

/-- B4 separated disjunct DISCHARGED as glue: factoring at `κ`
plus a separated-clock witness at the same `κ` gives the
status field. `SeparatedClock κ` remains a named hypothesis
(OPEN); factoring alone is insufficient (Sec. 17 docstring). -/
theorem b4Field_of_factored_separated {beta : OCode × Nat → Nat}
    {κ : OCode → Nat} (hfac : ∀ p, beta p = κ p.1)
    (hsep : SeparatedClock κ) : B4Field beta :=
  ⟨Or.inr ⟨κ, hfac, hsep⟩⟩

/-! ## 18. Assembly attempt: progAll-witness on-image BridgeData

Instantiation of `bridgeDataOnImageReplay_of_fields` (Sec. 11)
at the progAll witness parameters, with B2 discharged outright
(Sec. 16, constructed costA) and B4 conditional on the factored
separated form (Sec. 17). Conclusion is conditional on exactly
the named hypotheses in the theorem binder list: injectivity,
oracle alignment, exactness (banked progAll_tmCost shape),
cost definition, universal, hf_notQ, cost_nonconstant,
checker (T7), separated-clock witness. No field is faked;
this is the updated disposition table in theorem form. -/

/-- ProgAll-witness on-image BridgeData assembly (conditional):
Nonempty on-image BridgeData at `Alg = CircT`,
`encode c = (progC c, 0)`, decode `decode'`,
`beta = fuelOfC ∘ decode'`, constructed `costAOfCostO`.
B2 discharged outright (Sec. 16); B4 via factored-separated
(`hfac` + named `hsep`, Sec. 17); B1 via Sec. 15 transported
theorem on `decode'`. The decode'/κ pair is supplied by
`beta_codeOnly_of_injective` (Sec. 17) conditional on
`CodingInjectiveHyp`; threading that existential through
`horacle`/`hsep` is the composition recorded in
loop_transfer_decomp_05 Sec. 3 (hypotheses here are stated at
the supplied decode'/κ, no definitional matching faked). -/
theorem progAllBridgeDataOnImage_of_namedFields {CircT : Type}
    [Nontrivial CircT]
    {progC : CircT → OCode} {fuelOfC : CircT → Nat}
    {decode' : OCode × Nat → CircT} {κ : OCode → Nat}
    {costO : (CircT → Bool) → CircT → Cost}
    {evalQ : (Nat → Bool) → CircT → Nat}
    {OnatOf : (CircT → Bool) → (Nat → Bool)}
    {Qb : Cost → Bool}
    (hdec' : ∀ c, decode' (progC c, 0) = c)
    (hfac : ∀ p, fuelOfC (decode' p) = κ p.1)
    (hexact : ∀ (Onat : Nat → Bool) (c : CircT),
      tmCost Onat (fuelOfC c) (progC c) 0 = (fuelOfC c, evalQ Onat c))
    (horacle : ∀ (O : CircT → Bool) (n : Nat),
      O (decode' (OCode.query, n)) = OnatOf O n)
    (hcost : ∀ (O : CircT → Bool) (c : CircT),
      costO O c = (fuelOfC c, evalQ (OnatOf O) c))
    (huniv : ∀ A, Qb (costO (fun _ => false) A) = true)
    (hfnotQ : Qb (0, 1) = false)
    (hcostnc : ∃ A B : CircT, costO (fun _ => false) A ≠ costO (fun _ => false) B)
    (hchk : CheckerOf Qb)
    (hsep : SeparatedClock κ) :
    Nonempty BridgeDataOnImageReplay := by
  have htmg : ∀ (O : CircT → Bool) (c : CircT),
      costO O c =
        tmCost (fun n => O (decode' (OCode.query, n)))
          ((fun p => fuelOfC (decode' p)) ((progC c, 0)))
          ((progC c, 0)).1 ((progC c, 0)).2 := by
    intro O c
    have h := tm_grounded_of_exact_and_align (decodeC := decode')
      (progC := progC) (fuelOfC := fuelOfC) (costO := costO)
      (evalQ := evalQ) (OnatOf := OnatOf) hdec' hexact
      (fun O n => horacle O n) hcost O c
    exact h
  have hb4 : B4Field (fun p => fuelOfC (decode' p)) :=
    b4Field_of_factored_separated hfac hsep
  exact ⟨bridgeDataOnImageReplay_of_fields (encode := fun c => (progC c, 0))
    (decode := decode') (costO := costO)
    (costA := costAOfCostO costO) (Qb := Qb)
    (beta := fun p => fuelOfC (decode' p))
    hdec' (fun p hp => by
      obtain ⟨c, rfl⟩ := hp
      show (progC (decode' (progC c, 0)), 0) = (progC c, 0)
      rw [hdec'])
    htmg (b2Field_of_costO costO) huniv hfnotQ hcostnc hchk
    hb4⟩

#print axioms prec_single_of_fields
#print axioms costAOfCostO
#print axioms b2Field_of_costO
#print axioms beta_not_codeOnly_counterexample
#print axioms beta_codeOnly_of_injective
#print axioms b4Field_of_factored_separated
#print axioms progAllBridgeDataOnImage_of_namedFields
#print axioms accThrDecider_of_guardedDep
#print axioms guardedShape9_of_clone
#print axioms decider9_of_clone
#print axioms evalSatAlignHyp_rfl
#print axioms accThrDecider_transport_evalSat
#print axioms decodedSatAgreeHyp_clone9
#print axioms clone_correctness_of_cost
#print axioms t7agree_clone9_instantiated
#print axioms beta_on_encode_of_decode_encode
#print axioms beta_on_encode_counterexample
#print axioms oracle_align_counterexample
#print axioms tm_grounded_of_exact_and_align

end TransferDecompShadow
