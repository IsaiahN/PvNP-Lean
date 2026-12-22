# Loop bridgeequiv_03: B4 discharge update (B1 table v2, Tier-A pin-set form, verdicts refired)

DECIDES: the updated per-field discharge table after
bridgecoding_14/15/16 and frontierport_01 landings, the pin-set
form of the remaining Tier A hypothesis, and the refired verdict
theorems with their exact remaining hypothesis sets.
HOURS: one update pass (append sections 12-14 to
lean/BridgeEquivShadow.lean; no sister files edited).
PRIOR CASE: loop_bridgeequiv_02 (01212bcb: B1-itefree, B1-lazy on
leakZeroAt, B3 both grades, B0 on-image, concrete slots
discharged), loop_bridgecoding_14/15/16 (classification table,
Stage2Vanish joint iff, redundancy + k-way coding),
loop_frontierport_01 (d511c444: scratch A/B verdicts).
ANALOGUE: n/a (record-and-restate update over landed sisters).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
unconditional separation claim. Conditional frontier labelling
preserved exactly.
SCOPE LABEL: P VS NP VERDICT chain item B4 (discharge update,
not the verdict itself); B5 residue note at end.

QUESTION (effect terms): after the loop_14/15/16 classification
and redundancy results and the frontierport scratch verdicts,
what is the exact updated discharge state of the B4 skeleton,
and what are the refired verdicts with verbatim remaining
hypotheses?

DOMAIN CENSUS (actors: B1 fragments/classes, Tier A pin set,
three verdicts; currencies: theorem names as landed, hypothesis
sets verbatim):
- B1: ite-free fragment; lazySelCode/choiceCode/rfindSelLeaf/
  precSelCode/indexSelCode/twoStageRfSel/eagerSelCode/
  routedSelCode2 classes; progL leak points; kWayCoding
  (loop_16); progAll (loop_17, in flight, uncommitted).
- Tier A: scratch A (v4.36.0 pins, EXIT=1), scratch B (v4.37.0
  pins, EXIT=0, ThrSAT only).
- Verdicts: size EMPTY-BY-TRANSFER, steps EMPTY-BY-TRANSFER
  (run-measured), consumed FORCED-SHAPE, combined implication.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: the eq02 instrument (conditional
skeleton with discharged fields) is improved by updated tables
and pin-set forms rather than replaced. Fig 8 :40-42: Tier A
remaining is unreachable-at-budget at current pins (scratch A
measured failure; remedy the scheduled lockstep bump, scratch B
is the improved instrument returning the pin set), while global
B0 for prog stays underivable-in-principle (refuted heads; the
on-image variant stands). Fig 5 :65-66: GAP_LAZY_GENERAL_V2 and
TierAPinHyp are bound ordinary terms; progAll landing would
refuse/discharge the first by the same kernel test.

## LANDED STATE AT FINISH CHECK (git log, this loop)

HEAD at loop start and at finish check both
54e4d0b7 (loop_31) over 1ee562cb (bridgecoding_16) over
d511c444 (frontierport_01). bridgecoding_16 is LANDED
(redundancy completion + indexSelKCode/kWayCoding +
listExactAt_iff_evalT normalization + exhaustiveness refutation;
no progAll in that commit). A progAll section (section 41,
`progAll_listExactAt`, `progAll_exactAt` over lazySelCode iteC
nodes) is present in the sister-live UNCOMMITTED
BridgeCodingShadow tree (loop_17 in flight; no commit, no
loop_bridgecoding_17 record at finish check) and is therefore
cited as in-flight, not incorporated as landed. frontierlockstep_01
has NOT landed (no record, no commit at finish check):
SlotIIAtom/FormalPapers at v4.37.0 remain untested.

## UPDATED DISCHARGE TABLE (kernel refs are in-file unless named sister-side)

B1 grounding field:
- ite-free sufficient-fuel: DISCHARGED in-file
  (sufficientFuel_prog, eq02).
- progL lazy: DISCHARGED exactly on leakZeroAt points in-file
  (b1_lazy_tmCost_at_leakZeroAt, lazy_forced_shape_exact_iff);
  progL refuted as general witness in-file
  (progL_not_exact_at_leakCirc, progL_not_lazy_general,
  progL_not_witness_gap_v2_count).
- Per-class lazy list-exactness (loop_14 table completed
  loop_15, `listExact_classification`): lazySelCode list-exact
  under ExactAt+TraceListEqAt; choiceCode triple form;
  rfindSelLeaf list-exact unconditionally; precSelCode iff cond
  false or traceC y = []; indexSelCode iff idx even or cond
  false or traceC y = []; twoStageRfSel iff (loop_15);
  eagerSelCode necessary-only; routedSelCode2 count-exact but
  list-inexact concrete counterexample. Sister-side kernel
  (evalT machinery not replayed here, eq02 section 8 decision
  stands).
- Stage2Vanish (loop_15): stage2Vanish_iff_traceUnionJoint
  general iff (joint redundancy minimal, no sensitivity);
  sensitivity collapse; naive unions refuted both directions.
  Sister-side kernel, cited by name.
- Loop_16 additions: circuitRedundantIdx_decidable;
  xorPairCode_joint_not_individual (joint vs per-index
  separation, dual to loop_15 OR); listExactAt_iff_evalT;
  indexSelKCode_listExactAt_iff (mod-3); kWayCoding_listExactAt_iteC;
  indexSelKCode_four_ne_parity (compositional classes not
  exhaustive). Sister-side kernel, cited by name.
- Universal coding: progAll in-flight uncommitted (see landed
  state above). NOT incorporated as landed.
- Remaining named hypothesis: GAP_LAZY_GENERAL_V2 (section 12
  def): GAP_LAZY_GENERAL (count-level all-circuits exact family)
  AND mod-k uniformity (for every k, a family exact whenever
  idx % (k+1) = 0, count-level form). Exact remaining class
  shapes beyond V2 (loop_16 not-closed list): general modulus
  k > 2 list iff; stage-2 joint-redundancy decidability for
  concrete codes; per-input forms of circuit redundancy;
  kWayCoding list-exactness packaging at non-iteC nodes;
  eagerSelCode sufficiency; routedGen2 list iff beyond the
  counterexample. On progAll landing+replay, V2 component 1 is
  expected discharged (progAll_exactAt); component 2 and the
  list-level shapes need their own replay pass.

B3a Tier A field (section 13 TierAPinHyp, pin-set form):
- Scratch A (repo v4.36.0 pins, path dep on clone): EXIT=1,
  339s, mixed v4.37.0 transitive pins, cache-fetch failure.
  Direct import INFEASIBLE at current pins (structural).
- Scratch B (v4.37.0 pin set): EXIT=0, 8517 jobs, 3679.6s cold;
  ThrSAT built; #check resolved exists_accThrSAT_decider.
  Exact pin set: toolchain leanprover/lean4:v4.37.0; no direct
  mathlib require (mathlib v4.37.0 inherited transitively
  through cslib rev 563b555c); path require cslib-frontier-latest
  at 4e305867.
- Scope, verbatim discipline: scratch B imports ThrSAT only.
  NQuasiPNotACC0Thr was NOT built in scratch B (1503-module
  closure vs ThrSAT 962). SlotIIAtom and FormalPapers at
  v4.37.0 were NOT compiled in scratch B (frontierlockstep_01
  not landed). Feasible as pin set, unproven as whole-repo build.
- htierA updated: TierAPinHyp.decider field is the in-repo form;
  discharge requires the scheduled lockstep bump plus clone
  binding (AccThrCircuit, encAccThrCircuit, ComputableInOWithOutput).
  htransfer (Williams-method transfer field) remains named:
  scratch B built neither the separation endpoint nor any
  in-repo transfer.

B0/B3/slots (unchanged from eq02): B0 on-image discharged
(algDecode_encode, algEncode_decode_on_image); B3 discharged
both grades at QbBridge (checkerOf_qBridge,
tm2CheckerOf_qBridge, rfl identification slotBridgeQb_Qb_rfl);
concrete slots bridgeCandidateSize/Steps/Consumed discharged.
B5 residue: the rfl identification (carrier slotBridgeQb.Qb =
qBridgeReplay, and sister spellings identical lambdas) stands
in-file; final synthesis wording in addendum 3 should cite
slotBridgeQb_Qb_rfl (main-session item, unchanged).

## REFIRed VERDICTS (section 14; remaining hypotheses verbatim)

- size_verdict_v2 (EMPTY-BY-TRANSFER):
  not exists O p, bridgeCandidateSize.Qb
  (bridgeCandidateSize.oracleCost O p) = false.
  Remaining hypotheses: none.
- steps_verdict_v2 (EMPTY-BY-TRANSFER, run-measured):
  not exists O p, bridgeCandidateSteps.Qb
  (bridgeCandidateSteps.oracleCost O p) = false.
  Remaining hypotheses: none.
- consumed_verdict_v2 (FORCED-SHAPE):
  ConsumedForcedShape bridgeCandidateConsumed.
  Remaining hypotheses: none.
- bridge_equiv_prog_instance_v2 (combined, section 13):
  hypotheses verbatim: (htierA : TierAPinHyp CircT inputLenT
  evalSatT) and (htransfer : AccThrSepTransferHyp CircT
  inputLenT evalSatT LangT memNQuasiPT memACC0ThrT), over
  abstract CircT/inputLenT/evalSatT/LangT/memNQuasiPT/
  memACC0ThrT. Conclusion: size emptiness and steps emptiness
  at the concrete slots, ConsumedForcedShape
  bridgeCandidateConsumed, SepACC0Thr LangT memNQuasiPT
  memACC0ThrT, and the B3 consequence for progMinBridgeOnImage.Qb.
  CONDITIONAL-ON-FRONTIER-TIER-A (pin-set form).

## KERNEL

lake env lean BridgeEquivShadow.lean from lean/: EXIT=0
(serialized recheck at loop start: no lake running; final
rebuild overlapped the bridgecoding room's own per-file build
of its sister file only, no shared olean writes, disclosed).
Axioms printed for all v2 theorems: standard trio
[propext, Classical.choice, Quot.sound] or subsets; 0 sorryAx;
no native_decide (grep clean, count 0).

## VERDICT

B4 discharge updated (chain item B4, not the verdict): B1 table
incorporates loop_14/15/16 landed results (per-class cited
sister-side; in-file discharges unchanged), GAP_LAZY_GENERAL_V2
stated with exact remaining shapes, progAll recorded as
in-flight uncommitted (not landed at finish check); htierA
restated as TierAPinHyp at the exact v4.37.0 pin set with
ThrSAT-only scope (NQuasiPNotACC0Thr not built in scratch B,
SlotIIAtom/FormalPapers at v4.37 untested, frontierlockstep_01
not landed); size/steps EMPTY-BY-TRANSFER and consumed
FORCED-SHAPE refired at concrete slots with no remaining
hypotheses, combined implication conditional on exactly
htierA + htransfer. No P=NP or P!=NP claim, no lower-bound
claim, no unconditional separation claim. Sister files read
only.

Closures searched: full file kernel-green including sections
12-14; landed-state verified at start and finish (git log +
record glob + progAll grep). Not searched: section 33/41 evalT
replay from the in-flight sister tree; lockstep bump itself;
clone binding of TierAPinHyp.decider.
