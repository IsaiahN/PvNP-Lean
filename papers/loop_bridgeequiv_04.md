# Loop bridgeequiv_04: B4 v3 discharge (progAll B1 slot, lockstep Tier-A form, verdicts refired)

DECIDES: the v3 discharge table after bridgecoding_17/18
(progAll + fuelOf + ProgAllBridgeSlot) and frontierlockstep_01
landings; exact remaining hypotheses of the refired combined
theorem.
HOURS: one update pass (Appendix B replay splice + sections
15-17 glue in lean/BridgeEquivShadow.lean), four kernel builds.
PRIOR CASE: loop_bridgeequiv_03 (e67081bd), loop_bridgecoding_17
(progAll list-exact, landed per loop_18 record 1d1603ae),
loop_bridgecoding_18 (1ac854fc: fuelOf, progAll_tmCost_at_fuelOf,
ProgAllBridgeSlot), loop_frontierlockstep_01 (1ada2fc2),
loop_tc0_candidates_01 (a567379d, status not upgraded here).
ANALOGUE: syntax-directed fuel annotation (sister loop_18 dial
item), cited as shape only.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
unconditional separation claim. Conditional labels exact.
SCOPE LABEL: P VS NP VERDICT chain item B4 (discharge update,
not the verdict itself).

QUESTION (effect terms): with progAll/fuelOf landed and the
lockstep pin set scratch-verified for SlotIIAtom+ThrSAT, what
exactly remains conditional in the B4 skeleton?

DOMAIN CENSUS (actors: progAll coding class, fuelOf clock,
lockstep legs slotOk/thrOk/fpOk, three verdicts; currencies:
landed theorem names, verbatim hypothesis sets):
- B1: prog (ite-free), progL (leakZeroAt points), progAll
  (all Circ at beta=fuelOf), remaining arbitrary-coding
  classification shapes.
- Tier A: LockstepBumpHyp legs; AccThrDeciderHyp field;
  AccThrSepTransferHyp field (unchanged).
- Verdicts: size/steps EMPTY-BY-TRANSFER, consumed
  FORCED-SHAPE at concrete QbBridge slots.
- TC0 (loop_tc0_candidates_01 a567379d, and _02 landed during
  this loop): candidate census, no survivor; kernel status of
  _01 NOT RUN there and not upgraded here; Tc0OpenHyp unchanged;
  nothing in this loop depends on TC0.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: progAll is the improved instrument
over prog/progL (all-Circ exactness returned, then packaged at
explicit fuelOf); this loop imports that shape at OEvalnQ grade
rather than restating descriptions. Fig 8 :40-42: whole-repo
v4.37 build remaining unmeasured is budget (remedy: the bump
itself), not underivability; arbitrary-coding classification
beyond progAll is the named residual term. Fig 5 :65-66:
GAP_LAZY_GENERAL_V3 and TierAPinHypV3 bind the residuals as
ordinary terms, refusable by name (progAll discharged V2
component 1 by exactly this test).

## V3 DISCHARGE TABLE

B1 (sections 8/12/15; Appendix B replay):
- ite-free: DISCHARGED (sufficientFuel_prog).
- progL lazy: DISCHARGED exactly on leakZeroAt points
  (b1_lazy_tmCost_at_leakZeroAt); progL not general witness.
- progAll class, NEW: DISCHARGED at beta=fuelOf. Replay:
  `CircReplay.progAll_tmCost_at_fuelOf` (exact sister statement,
  loop_18 section 42; proved here at OEvalnQ grade via
  `progAll_evalAt_fuelOf` induction over the replayed section 42
  explicit-fuel choice lemmas; the evalT canonical-triple form
  `progAll_evalT_at_fuelOf` is sister-side, not replayed),
  `CircReplay.ProgAllBridgeSlot` structure + `progAllBridgeSlot`
  instance + `progAllBridgeSlot_beta` (rfl) +
  `progAllBridgeSlot_tm_grounded` (exact sister names/shapes,
  loop_18 section 43). Scope exactly as sister: B1 tm_grounded
  shape for progAll-coded Circ at input 0, sufficient-fuel form,
  clock beta=fuelOf varying over Circ; NOT a BridgeData instance
  (no retraction/B2/B3/B4/RichPad; frozen-beta obstruction
  unaffected).
- Corollary: GAP_LAZY_GENERAL DISCHARGED
  (gap_lazy_general_of_progAll, witness progAll at fuelOf).
- Remaining named hypothesis GAP_LAZY_GENERAL_V3 (V2 comp.2
  remainder only): (1) mod-k uniformity for every k at count
  level (arbitrary coding families beyond the single progAll
  family); (2) fuel packaging for arbitrary exact codings (some
  beta clock with tmCost identity at input 0). Exact remaining
  shapes beyond V3 from loop_18 not-closed list: minimal fuel
  (guards are safe overestimates), fuelOf for non-progAll
  codings (progL/kWayCoding not packaged), BridgeData-level
  instantiation for progAll (encode_decode retraction, B2/B3/B4
  fields, RichPad status at beta=fuelOf), tmCost at inputs other
  than 0. Theorem gap_v2_of_progAll_and_v3: V3 + progAll gives
  V2 back, confirming V3 is exactly the remainder.

Tier A (section 16, TierAPinHypV3):
- LockstepBumpHyp replayed (fields slot437, thrImportable437,
  formalPapers437 over abstract slotOk/thrOk/fpOk), with
  bump_feasible_of_hyp.
- Scratch-verified scope, exactly: slotOk leg scratch-verified
  (SlotIIAtom EXIT=0 at v4.37.0, 6731 jobs, 0 error sites,
  0 edits); thrOk leg scratch-verified (ThrCheck EXIT=0,
  9705 jobs, BOTH exists_accThrSAT_decider and
  not_forall_NQuasiP_mem_ACC0Thr resolve in merged graph
  mathlib b19a33db / cslib 563b555c / PaperLib 7f255308);
  fpOk leg: FormalPapers v4.37.0 tag exists upstream renamed
  PaperLib 7f255308 (one bump edit: package rename).
- Unmeasured, stated plainly: rest of lean/ at v4.37.0
  (whole-repo build not run in scratch; migration = pin edits
  only vs the 88/194-module backport priced in frontierport_01).
- htierA v3 statement: TierAPinHypV3 = LockstepBumpHyp fields +
  AccThrDeciderHyp field. Discharge of decider field in-repo
  still requires the bump landing in this repo + clone binding.
  htransfer unchanged (named transfer field; both endpoints
  resolving in scratch does not itself inhabit the in-repo
  transfer field here).

B0/B3/slots (unchanged from eq02/03): B0 on-image discharged;
B3 both grades at QbBridge discharged; concrete slots
discharged. B5 residue stands (slotBridgeQb_Qb_rfl).

## REFIRed VERDICTS V3 (remaining hypotheses verified by kernel)

- size_verdict_v3 (EMPTY-BY-TRANSFER): remaining hypotheses:
  none. (Verified: term proof is size_verdict_v2, kernel-checked
  this loop, not assumed.)
- steps_verdict_v3 (EMPTY-BY-TRANSFER, run-measured):
  remaining hypotheses: none.
- consumed_verdict_v3 (FORCED-SHAPE): remaining hypotheses: none.
- bridge_equiv_prog_instance_v3 (combined): hypotheses
  verbatim: (htierA : TierAPinHypV3 CircT inputLenT evalSatT
  slotOk thrOk fpOk) and (htransfer : AccThrSepTransferHyp
  CircT inputLenT evalSatT LangT memNQuasiPT memACC0ThrT) over
  abstract CircT/inputLenT/evalSatT/LangT/memNQuasiPT/
  memACC0ThrT/slotOk/thrOk/fpOk. Conclusion unchanged:
  concrete-slot emptiness at size and steps betas,
  ConsumedForcedShape bridgeCandidateConsumed, SepACC0Thr via
  htransfer, B3 consequence. CONDITIONAL-ON-FRONTIER-TIER-A
  (lockstep pin-set form).

## KERNEL

lake env lean BridgeEquivShadow.lean from lean/: EXIT=0 (four
builds; fixes were glue-only: input-case by_cases, explicit
mono fuel argument, implicit choiceCode arguments, def vs
theorem for the slot term; no replayed sister content altered).
Axioms printed for all v3 theorems (progAll_evalAt_fuelOf,
progAll_tmCost_at_fuelOf, progAllBridgeSlot,
progAllBridgeSlot_tm_grounded, gap_lazy_general_of_progAll,
gap_v2_of_progAll_and_v3, progAll_b1_slot, bump_feasible_of_hyp,
accThrDecider_of_tierAPinV3, bridge_equiv_prog_instance_v3,
size/steps/consumed_verdict_v3): standard trio
[propext, Classical.choice, Quot.sound] or subsets; 0 sorryAx.
Serial-build note: checked lake status before builds; mid-loop
builds overlapped sister per-file builds of other files only
(no shared olean writes from per-file lean invocations),
disclosed here.

## VERDICT

B4 v3 (chain item B4, not the verdict): B1 now discharged for
ite-free, progL-on-leakZeroAt, and progAll-at-fuelOf classes
(GAP_LAZY_GENERAL discharged by progAll; GAP_LAZY_GENERAL_V3 =
comp.2 remainder only, exact shapes named); Tier A restated in
lockstep pin-set form with scratch-verified SlotIIAtom+ThrSAT
scope and whole-repo build explicitly unmeasured; verdicts
refired with no remaining hypotheses at concrete slots, combined
theorem conditional on exactly htierA (TierAPinHypV3) +
htransfer. TC0 candidates status unchanged (round1 kernel not
run there; not upgraded here). No P=NP or P!=NP claim, no
lower-bound claim, no unconditional separation claim. Sister
files read only.

Closures searched: full file kernel-green including Appendix B
(fuelOf/progAll/choice explicit-fuel block) and sections 15-17.
Not searched: evalT canonical triple replay; BridgeData-level
progAll instantiation (retraction/B2/B4/RichPad at fuelOf);
whole-repo v4.37 build; clone binding of TierAPinHypV3.decider.
