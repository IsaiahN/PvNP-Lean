# Loop synthesis_verdict_01: final verdict section draft, CONDITIONAL (records only, no verdict)

DECIDES: the exact conditional text of the final verdict section
(P VS NP scope and CLASSIFICATION scope kept separate), the
P-series grep-able landing triggers that flip each conditional
clause to asserted, and refreshed P2 baselines for the extended
file list. Draft only; nothing below is asserted.
HOURS: one draft pass over landed records and HEAD grep baselines;
no build run (sisters running), no Lean edit.
PRIOR CASE: papers/loop_synthesis_prep_02.md (branch fills, P2
baselines, T-SQ/T-PROD triggers); papers/loop_pathmap_01.md Tree P
nodes H, X, S and Tree C nodes A1-A6; REMAINING_TASKS.md PRIORITY
note and SCOPE RULINGS S1-S4 (outside repo, lines 23-40) and BUILD
RULE (lines 18-22).
ANALOGUE: n/a (draft of a synthesis section; world sources enter
only through landed records).
LIMIT: htierA and htransfer are still HYPOTHESES at HEAD (verified
section 1). No verdict is claimed. Every clause below is conditional
until its P-series trigger lands and P2 passes. No P=NP or P!=NP
claim is made in this record.

## WATSON framing

QUESTION: can the final verdict section be written now, in exact
conditional form, so that integration after the pin bump and the T4
binding is mechanical (fill names, run P2, promote)?

DOMAIN CENSUS (actors, before any clause is chosen):
- Synthesis record: actor papers/final_verdict_synthesis.md with
  PRE-DRAFTED APPENDIX P0-P3 and the prep_02 PREP section; currency:
  landed-commit citations.
- Bridge chain (P-critical per PRIORITY note): actors
  BridgeEquivShadow (bridge_equiv_prog_instance_v3),
  TransferDecompShadow (transfer_iff_hierarchyStep),
  TransferT4BindShadow (t4Bind_uncond, t4Bind_cond),
  FrontierLockstep2Shadow (bump measurement, R1); currency: kernel
  theorems and named hypotheses.
- Frontier tiers: actors FrontierTierShadow (Tc0OpenHyp),
  FrontierB3bShadow (CappThrThr12Hyp), FrontierB3bMint (MintHyp,
  Claim611Hyp, capp12OfMint conditional); currency: named
  hypothesis fields.
- Classification rooms: actors SquaredBoundShadow,
  BothCollapseShadow; currency: kernel receipts; status unchanged
  by this draft (prep_02 section 1 applies; sq34/collapse35 are
  Milestone-1 only per the PRIORITY note).

TETHER (primary, verbatim):
- Fig 6 :32 "An instrument is not built from a description. It is
  improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions.
  Underivable: go outside. Unreachable-at-budget: the term is already
  in the closure and was not found, so the remedy is more search, not
  another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make
  the sought-for shape an ORDINARY TERM. Write down what an answer
  would look like, bind it, and let it accrue a residual like anything
  else. Then the preference is refusable by the same test as
  everything else."
Triangulation: Fig 5 :65-66 with Fig 6 :32 and Fig 8 :40-42.
TRIANGULATED. Use, per line: Fig 6 :32 classifies this draft as
improving the returning synthesis instrument, not building a
verdict from description. Fig 8 :40-42 separates the two remaining
hypotheses (htierA: unreachable-at-budget, pin bump machinery
owed; htransfer: unreachable-at-budget, T4 binding owed) from the
proved impossibilities and from the carried frontier items
(Tc0OpenHyp, CappThrThr12Hyp: named outside-closure residues, not
search terms). Fig 5 :65-66 licenses binding each clause,
hypothesis and trigger below as an ordinary named term with a grep
test, refusable at integration by the same test.
WORLD: none opened this pass.

## 1. Head verification (hypotheses still open) and scope rulings

- HEAD at draft time: b87bb7e9 (sqbound_34 record). Working-tree
  sister edits (BothCollapseShadow, ClockFreePhiShadow modified;
  loop_collapse_35 untracked) are in flight and used as fact
  nowhere below. All citations are HEAD grep/read results.
- htierA and htransfer still hypotheses: lean/BridgeEquivShadow.lean
  at HEAD, theorem bridge_equiv_prog_instance_v3 (line 4498) takes
  `(htierA : TierAPinHypV3 CircT inputLenT evalSatT slotOk thrOk
  fpOk)` (line 4502) and `(htransfer : AccThrSepTransferHyp CircT
  inputLenT evalSatT LangT memNQuasiPT memACC0ThrT)` (lines
  4503-4504) as explicit hypotheses. Header (lines 4492-4496):
  "Remaining hypotheses, exactly: htierA ... and htransfer (named
  Tier A transfer field, unchanged)." TierAPinHypV3 fields (lines
  4477-4480): `bump : LockstepBumpHyp slotOk thrOk fpOk` and
  `decider : AccThrDeciderHyp CircT inputLen evalSat`, where
  LockstepBumpHyp fields (lines 4461-4464) are `slot437 : slotOk`,
  `thrImportable437 : thrOk`, `formalPapers437 : fpOk`. No inhabited
  TierAPinHypV3 instance exists at HEAD (grep: structure and
  projections only, no instance construction).
- Transfer shape at HEAD: AccThrSepTransferHyp (lines 121-125) is
  the single field `transfer : AccThrDeciderHyp CircT inputLen
  evalSat -> SepACC0Thr Lang memNQuasiP memACC0Thr`.
  transfer_iff_hierarchyStep (lean/TransferDecompShadow.lean line
  184) proves htransfer holds iff the hierarchy step T4 holds, so
  htransfer is exactly T4 at this abstraction level. T4 binding
  prep landed at 02eaee3d (loop_transfer_t4bind_01):
  t4Bind_uncond (TransferT4BindShadow line 343) and t4Bind_cond
  (line 360) are binding skeletons from TierAPinHypV3 to
  SepACC0Thr; gaps G1-G5/G7 named there (G5 decider-to-fast
  formalization; rest engineering/definitional). Lockstep bump is
  gated by R1 (HillAssemblySpec PaperLib imports;
  lean/FrontierLockstep2Shadow.lean lines 21, 37, 89).
- Scope rulings (REMAINING_TASKS.md lines 28-37, verbatim substance):
  (S1) "Tier A (ACC0-THR clone replay) suffices for P VS NP
  done-when; Tier B rides as named CappThrThr12Hyp, in-repo
  algorithm formalization NOT required." (S2) "B0 on-image reversal
  suffices (global prog surjectivity refuted, permanent); no new
  global coding class required." (S3) "TC0 carried as Tc0OpenHyp;
  BLOCKED-ON-FRONTIER (all Lean leaves discharged) is acceptable
  endpoint." (S4) "GAP_LAZY_GENERAL_V3 OPTIONAL-SCOPE, no consumer;
  progAll class suffices for B1 as consumed." P-critical path
  (lines 35-37): "lockstep R1 -> pin bump (htierA+T2) -> T4 binding
  -> T7-sim/agree -> synthesis". PRIORITY (lines 23-27): P VS NP
  VERDICT on the sole critical path; classification and
  TierB-strengthening fill in after. Terminology (lines 38-40):
  CLASSIFICATION VERDICT and P VS NP VERDICT are distinct and
  never conflated; the draft below keeps them in separate
  subsections for exactly this reason.

## 2. Verdict document draft (exact conditional text)

The text between the markers is the draft final verdict section.
It is CONDITIONAL: each clause carries its trigger from section 3,
and no clause is asserted until that trigger lands and P2 passes.

--- BEGIN CONDITIONAL VERDICT DRAFT ---

### P VS NP scope (conditional)

Final theorem name: bridge_equiv_prog_instance_v3
(lean/BridgeEquivShadow.lean line 4498 at HEAD), in discharged
form: the same five-conjunct conclusion with the two hypotheses
replaced by landed instances (triggers T-PIN-BUMP, T-T4BIND,
T-SYNTH, section 3 of loop_synthesis_verdict_01). Proof-term
citation at integration: the final instance theorem named by
trigger T-SYNTH, applied to the v3 theorem term.

Conclusion conjuncts (exact forms at HEAD, lines 4505-4512):
(1) not exists (O : Nat -> Bool) (p : CircReplay.Obj),
bridgeCandidateSize.Qb (bridgeCandidateSize.oracleCost O p) = false
[size EMPTY-BY-TRANSFER at the concrete slot];
(2) the steps conjunct with bridgeCandidateSteps [steps
EMPTY-BY-TRANSFER, run-measured];
(3) ConsumedForcedShape bridgeCandidateConsumed [consumed
FORCED-SHAPE];
(4) SepACC0Thr LangT memNQuasiPT memACC0ThrT, where SepACC0Thr is
exactly (lean/BridgeEquivShadow.lean lines 80-82):
"def SepACC0Thr (Lang : Type) (memNQuasiP : Lang -> Prop)
(memACC0Thr : Lang -> Prop) : Prop := not forall L : Lang,
memNQuasiP L -> memACC0Thr L";
(5) forall S : SlotData, S.Qb = progMinBridgeOnImage.Qb ->
TMConstructivePoly S.
Conjuncts (1)-(3) at the concrete slots already carry no remaining
hypotheses in the v3 refiring (size_verdict_v3, steps_verdict_v3,
consumed_verdict_v3, lines 4526-4542); conjuncts (4)-(5) are the
parts gated by htierA and htransfer.

Hypotheses discharged list (final form, conditional on triggers):
- htierA discharged: TierAPinHypV3 inhabited at the concrete
  slots, fields: bump.slot437 (slotOk at v4.37.0 pins),
  bump.thrImportable437 (thrOk, both clone endpoints resolve
  in-repo), bump.formalPapers437 (fpOk, PaperLib rename landed),
  and decider (AccThrDeciderHyp.exists_decider bound in-repo,
  the T2 clone binding; constants 0<eps<delta<1, 0<c0, decideSAT
  correctness iff evalSat, runtime M*2^(n-c0*n^delta)+M as at
  lines 109-113). Trigger T-PIN-BUMP.
- htransfer discharged: AccThrSepTransferHyp inhabited via T4,
  using transfer_iff_hierarchyStep (TransferDecompShadow line
  184: htransfer iff HierarchyStepHyp) and the post-bump T4
  binding over the inhabited TierAPinHypV3 (t4Bind_uncond /
  t4Bind_cond skeletons, TransferT4BindShadow lines 343/360,
  gaps G1-G5/G7 closed by the binding landing). Trigger T-T4BIND.
- Scope labels under rulings S1-S4: Tier A suffices (S1); B0
  on-image suffices, no global coding required (S2);
  GAP_LAZY_GENERAL_V3 optional, progAll suffices as consumed
  (S4). Under S1-S4 the P-critical chain is R1 (HillAssemblySpec)
  -> pin bump -> T4 binding -> T7-sim/agree -> this synthesis.

Residue, named verbatim (carried, not discharged, acceptable
endpoint per S3/BLOCKED-ON-FRONTIER):
- Tc0OpenHyp carried: structure Tc0OpenHyp (hasTc0 : Nat -> Prop)
  where openStatement : Tc0SeparationShape hasTc0
  (lean/FrontierTierShadow.lean lines 319-320), Tc0SeparationShape
  being "not forall n, hasTc0 n" (line 315). Status: NAMED OPEN
  hypothesis shape, uninhabited, no instance claimed. Carried as
  the explicit frontier hypothesis at Tier C.
- CappThrThr12Hyp named-field status: structure CappThrThr12Hyp
  (lean/FrontierB3bShadow.lean lines 174-183) with fields
  estimate, err, runtime, err_tendsto_zero, accurate,
  exponent_saving, every field a NAMED HYPOTHESIS FIELD, NOT
  PROVED; no instance claimed and no algorithm constructed
  (header lines 169-172). Under S1 this bundle rides named; its
  in-repo inhabitation is NOT required for this verdict.
- Tier B mint strengthening optional: the FrontierB3bMint Stage 3
  shapes (MintHyp, Claim611Hyp, claim611_conditional,
  capp12OfMint conditional compositions; cdf4a03c) are
  statement-level only, and the Stage 2 transform is
  OPTIONAL-STRENGTHENING not attempted (gap =
  MissingLemma_Transform32 Prop statement). Nothing in the
  verdict above consumes the mint; strengthening to Tier B is a
  separate optional milestone.

Wording discipline: this subsection states the P VS NP theorem by
the name bridge_equiv_prog_instance_v3 and its discharged instance
name (T-SYNTH), with the SepACC0Thr conjunct in its exact
definitional form above. It claims no circuit lower bound beyond
that conjunct, and no P=NP or P!=NP statement beyond what v3 plus
the two discharged hypotheses literally conclude.

### CLASSIFICATION scope (conditional, separate)

The classification verdict (slot satisfiability by clock decided
plus minimum set plus synthesis addendum 3 plus full test) is
stated ONLY in the prep_02 branch paragraphs PP/PS/SP/SS
(loop_synthesis_prep_02 section 2.6) with fills F-SQ-COND /
F-SQ-SAT, F-PROD-COND / F-PROD-SAT and F-MIN6 / F-MIN7. Its triggers
are T-SQ-GAP, T-SQ-SAT, T-PROD-GAP, T-PROD-SAT (prep_02 section
4), disjoint from the P-series triggers above. No text crosses
between this subsection and the P VS NP subsection: a P VS NP
landing does not fill any classification placeholder, and a
classification landing does not discharge htierA or htransfer.
Under the PRIORITY note the classification branch is
Milestone-1/thoroughness, not gating the P VS NP verdict.

--- END CONDITIONAL VERDICT DRAFT ---

## 3. Fill triggers P-series (grep-able, exact strings)

Each trigger is a conjunction: (a) a NEW theorem in the named file
at a commit after b87bb7e9 matching the pattern, (b) P2 (section
4) passing for that file, (c) statement-scope read confirming the
fields concluded. (a) alone never flips a clause.

- T-PIN-BUMP (flips htierA clause to discharged): new theorem in
  lean/BridgeEquivShadow.lean or a lockstep shadow matching
  `theorem [A-Za-z0-9_']*(tierAPinHypV3|TierAPinHypV3|pinHypV3_inhabited|lockstepInstance|bumpInstance)[A-Za-z0-9_']*`
  whose statement CONSTRUCTS TierAPinHypV3 (all three bump fields
  slot437/thrImportable437/formalPapers437 plus decider), at
  HEAD pins v4.37.0 with the R1 HillAssemblySpec leg resolved.
  Grep at integration:
  `git grep -n -E "theorem .*(TierAPinHypV3|tierAPin)" HEAD -- lean/BridgeEquivShadow.lean lean/FrontierLockstep2Shadow.lean`
  Baseline at b87bb7e9: structure (line 4477), projection
  accThrDecider_of_tierAPinV3 (line 4483), hypothesis use
  (line 4502) only; no construction. Also required: repo pin edit
  landed (lean-toolchain/lakefile at v4.37.0) with serialized
  EXIT=0 per the build-slot rule.
- T-T4BIND (flips htransfer clause to discharged): new theorem in
  lean/TransferT4BindShadow.lean (or successor binding file)
  matching `theorem [A-Za-z0-9_']*(t4Bind|hierarchyStep)[A-Za-z0-9_']*`
  concluding SepACC0Thr LangT memNQuasiPT memACC0ThrT (or Nonempty
  HierarchyStepHyp) from the INHABITED TierAPinHypV3 of T-PIN-BUMP,
  with no remaining DeciderToFastHyp / CloneSepCond / predicate-iff
  hypotheses open (gaps G1-G5/G7 closed in the landing statement).
  Grep:
  `git grep -n -E "theorem (t4Bind|hierarchyStep)" HEAD -- lean/TransferT4BindShadow.lean`
  Baseline at b87bb7e9: t4Bind_uncond (line 343, takes
  CloneSepUncond + both predicate iffs as hypotheses),
  t4Bind_cond (line 360, takes DeciderToFastHyp + CloneSepCond +
  iffs), hierarchyStep_of_t4Bind_cond (line 376, same). None
  matches the post-bump no-open-hypotheses condition; the closer
  checks the new statement's hypothesis list explicitly.
- T-SYNTH (promotes the whole P VS NP subsection): final instance
  theorem in lean/BridgeEquivShadow.lean matching
  `theorem [A-Za-z0-9_']*(bridge_equiv_prog_instance_v4|prog_instance_final|pvsnp_verdict|bridgeEquivVerdict)[A-Za-z0-9_']*`
  applying bridge_equiv_prog_instance_v3 to the T-PIN-BUMP and
  T-T4BIND instances, conclusion the five conjuncts of section 2
  verbatim, remaining hypotheses: none. Grep:
  `git grep -n -E "theorem .*(prog_instance_v4|prog_instance_final|pvsnp_verdict)" HEAD -- lean/BridgeEquivShadow.lean`
  Baseline: no such theorem at b87bb7e9 (v3 at line 4498 is the
  latest). On T-SYNTH + P2 pass, the closer replaces the
  conditional draft's hypothesis list with the discharged list
  and records the T-SYNTH commit beside the theorem name. The
  Tc0OpenHyp / CappThrThr12Hyp residue lines are carried
  verbatim regardless (S1/S3); they are never deleted by a
  trigger firing.

## 4. P2 full-test update (baselines refresh, commands only)

Build rule update (REMAINING_TASKS.md lines 18-22): ALL builds go
through the build slot (`lean-build-slot.ps1 -Mode Run -Owner
<room> -Command "<cmd>"`), one build machine-wide, CPU/RAM load
check, no raw parallel builds. The prep_02 serialized order
(SlotIIAtom first, then shadows one at a time) is unchanged but
each invocation now runs inside claim of the build slot; record
slot owner and EXIT per file.

Extended file list (11 files): lean/SlotIIAtom.lean
lean/SquaredBoundShadow.lean lean/BothCollapseShadow.lean
lean/ClockFreePhiShadow.lean lean/BridgeCodingShadow.lean
lean/BridgeTransferShadow.lean lean/TransferDecompShadow.lean
lean/TransferT4BindShadow.lean lean/FrontierB3bShadow.lean
lean/FrontierB3bMint.lean lean/FrontierLockstep2Shadow.lean.
Suggested serialized order at integration: SlotIIAtom,
BridgeEquivShadow (add: v3/T7sim consumer, not grepped here),
SquaredBoundShadow, BothCollapseShadow, TransferDecompShadow,
TransferT4BindShadow, ClockFreePhiShadow, BridgeCodingShadow,
BridgeTransferShadow, FrontierB3bShadow, FrontierB3bMint,
FrontierLockstep2Shadow, then any file named by a landing.

Baselines refreshed at HEAD b87bb7e9 (git grep against HEAD;
sister working-tree edits excluded by construction):

| Check | Command | Baseline (HEAD b87bb7e9) |
| --- | --- | --- |
| sorryAx | `git grep -c "sorryAx" HEAD -- <11 files>` | SlotIIAtom:2 (lines 15, 8692 comments); all other 10 files: 0 |
| sorry (word) | `git grep -c -w sorry HEAD -- <5 new files>` | no output: 0 in TransferDecompShadow, TransferT4BindShadow, FrontierB3bShadow, FrontierB3bMint, FrontierLockstep2Shadow |
| native_decide | `git grep -c "native_decide" HEAD -- <11 files>` | SquaredBoundShadow:1 (sq1K64_table); BothCollapseShadow:17 token lines (12 tactic sites, prep_02 3.3); all other 9 files: 0 |
| #print axioms | `git grep -c "#print axioms" HEAD -- <11 files>` | SlotIIAtom:180; SquaredBoundShadow:216; BothCollapseShadow:252; ClockFreePhiShadow:90; BridgeCodingShadow:217; BridgeTransferShadow:47; TransferDecompShadow:49; TransferT4BindShadow:15; FrontierB3bShadow:10; FrontierB3bMint:8; FrontierLockstep2Shadow:4 |

Delta vs prep_02 baselines (HEAD d13ed57a): the six core-file
counts are unchanged at b87bb7e9 (SlotIIAtom sorryAx:2/native:0/
prints:180; Squared 1/216; BothCollapse 17/252; ClockFree 0/90;
BridgeCoding 0/217; BridgeTransfer 0/47). The five added files
contribute prints only (49+15+10+8+4 = 86 new print lines), 0
sorryAx, 0 native_decide, 0 sorry-word. Pass rule unchanged from
prep_02: diff against this baseline, any new sorryAx/sorry/admit or
new native site fails until adjudicated, and `#print axioms` on
each landing theorem (T-PIN-BUMP, T-T4BIND, T-SYNTH and deps) must
print a subset of the standard trio with no sorryAx and no
Lean.ofReduceBool.

## 5. Doppler fields (Tree P synthesis leaf only)

Per loop_doppler_retro_01 fields (N named open terms, net shift,
zoom depth, error_named), scoped to the synthesis-draft leaf
(pathmap Tree P leaves S1/S2 and Tree C A6a unchanged otherwise):

- Synthesis-draft leaf: N_before 3 (verdict text undesigned as
  conditional form, P-series triggers unnamed, extended P2 file
  baselines unmeasured) -> N_after 0 for the draft leaf (section
  2 conditional text, section 3 triggers, section 4 baselines).
  Net shift +3 closures on the draft leaf. Zoom depth:
  synthesis/protocol stratum. error_named yes (open terms named
  exactly: htierA TierAPinHypV3 construction, htransfer via T4
  gaps G1-G5/G7, R1 HillAssemblySpec leg).
- Tree P overall: unchanged by this draft. P-critical path under
  S1-S4 (REMAINING_TASKS lines 35-37): lockstep R1 -> pin bump
  (T-PIN-BUMP) -> T4 binding (T-T4BIND) -> T7-sim/agree ->
  synthesis (T-SYNTH). T7-sim (e1b1d53c, landed) discharged the
  direct simulation route conditional on CloneStepSimFields
  with IterateToSingleField OPEN, and T7-agree is deferred to
  post-bump (T2 data not faked); both ride inside the T4-binding
  landing leg at integration, they do not gate this draft.
- Tree C: unchanged (prep_02 Doppler section stands; A1/A2
  gauges carried, classification is Milestone-1 per PRIORITY).

## VERDICT

Draft complete, no verdict claimed. Structure: section 2 gives
the exact conditional final-verdict text in two strictly separate
scope subsections (P VS NP: theorem name
bridge_equiv_prog_instance_v3, five conjuncts with SepACC0Thr
quoted in exact definitional form, discharged-hypothesis list for
htierA via slot437/thrImportable437/formalPapers437/decider and
htransfer via T4/transfer_iff_hierarchyStep, residue verbatim
Tc0OpenHyp carried + CappThrThr12Hyp named-field status + Tier B
mint strengthening optional; CLASSIFICATION: prep_02 branch
paragraphs by reference, disjoint triggers). Section 3 names the
P-series triggers with exact grep patterns and b87bb7e9 baselines
(T-PIN-BUMP, T-T4BIND, T-SYNTH). Section 4 refreshes P2 baselines
for the 11-file list (core six unchanged from prep_02; five new
files prints-only, 0 sorryAx/native). Verified at HEAD b87bb7e9:
htierA and htransfer remain hypotheses of
bridge_equiv_prog_instance_v3 (lines 4502-4504). No P=NP or
P!=NP claim; no circuit lower bound.
