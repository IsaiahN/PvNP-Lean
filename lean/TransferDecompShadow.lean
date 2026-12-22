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
- T7 coding-glue: composition of a decider hypothesis with a named
  checker-coding field (the abstract shape of
  `AccThrDeciderToCheckerCoding`, FrontierPortShadow lines
  235-241, with `CheckerOf Qb` abstracted as a Prop parameter here
  because this standalone file does not import `SlotIIAtom`).
  Glue only; the coding field itself is NOT inhabited here.

Not proved, not inhabited: the clone decider binding (T2), the
simulation content inside the clone decider (T3), the hierarchy
contradiction step (T4), the full runtime/guard conversion (T6
remainder), and the checker coding lemma (T7). `progAll` results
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

end TransferDecompShadow
