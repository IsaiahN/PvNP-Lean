# Loop bridgeequiv_01: B4 equivalence/implication skeleton, conditional on frontier Tier A

DECIDES: the B4 skeleton theorem names and statements, the exact
hypothesis list it is conditional on, and the gap list separating
this conditional skeleton from any unconditional version.
HOURS: one formulation pass plus kernel build; sister shadow files
read only, not edited.
PRIOR CASE: loop_bridgetransfer_01 to _05 (BridgeData T1 to T3
fired at size/steps/consumed betas), loop_frontiertier_01 (Tier A
decider shape and clone companion signature), loop_williams_sources_01
(Williams Thm 1.3 implication shape quoted from opened text),
loop_bridgecandidate_01 (bridgeCandidate slot form).
ANALOGUE: n/a (conditional composition of named fields; no external
analogue used as evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound claim,
no unconditional separation claim. The verdict below is
CONDITIONAL-ON-FRONTIER-TIER-A exactly.

QUESTION (effect terms): can the implication from concrete slot
satisfaction plus frontier tier input to a named separation
statement be formulated and kernel-proved as a conditional
skeleton, building on the fired T1/T2/T3 patterns, without
reproving any upstream theorem?

DOMAIN CENSUS (actors: separation shapes, minimal bridge data,
slot hypotheses, three betas, Tier A fields; currencies:
bits/actions unsummed, axioms listed per theorem):
- Separation shapes: SepACC0Thr (clone signature shape
  not_forall_NQuasiP_mem_ACC0Thr, abstracted over language type and
  both membership predicates), NoPolySizeShape, FastSatShadow
  (Williams Thm 1.3 hypothesis form, O(.) content disclaimed),
  WilliamsSepTransferHyp (transfer field mirroring
  ThrThrLowerHyp.transfer of FrontierTierShadow).
- Minimal bridge data: MinBridgeData with coding retraction,
  costO, Qb, iteFreeAlg fragment predicate, B1 in ite-free
  sufficient-fuel form (loop_bridgetransfer_05 shape), B3 checker
  field. Checker discharged in T3 own terms only
  (tmConstructivePoly_min).
- Concrete slot satisfaction: CircBetaSlot and
  CircBetaBarrierSlot field shapes replayed from
  BridgeCandidateShadow (bridgeCandidate form), carried as
  hypotheses; CircStepsSlotSat in run-measured form (frozen steps
  form is FALSE sister-side, b1_steps_not_frozen, and is not used).
- Betas fired: size (EMPTY-BY-TRANSFER pattern,
  size_no_barrier_of_slot), steps run-measured
  (steps_no_barrier_of_slot), consumed (FORCED-SHAPE,
  consumed_forced_shape_of_slot then ConsumedForcedShape bundle).
- Tier input: AccThrDeciderHyp replayed from FrontierTierShadow,
  AccThrSepTransferHyp named transfer field. Neither is inhabited
  or proved here; the clone binding is not imported.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies this skeleton as an improved
instrument over the bare transfer theorems (same slot verdicts
returned, now bound to a named separation shape). Fig 8 :40-42
separates the three gaps below: the Tier A port is
unreachable-at-budget (clone endpoint exists at 4e305867 per
FrontierTierShadow; remedy binding work), while global B0 for the
prog class is underivable-in-principle (refuted, remedy a new
coding class or on-image restatement). Fig 5 :65-66 licenses
SepACC0Thr and the transfer fields as ordinary bound terms with
residuals named, refusable by the same opening test.

## SKELETON THEOREMS (lean/BridgeEquivShadow.lean, import SlotIIAtom)

- SepACC0Thr Lang memNQuasiP memACC0Thr :=
  not (forall L, memNQuasiP L -> memACC0Thr L). Clone signature
  shape only; no upstream theorem reproved.
- sepACC0Thr_of_tierA: AccThrSepTransferHyp.transfer applied to
  AccThrDeciderHyp gives SepACC0Thr.
- not_tierA_of_not_sep and bridge_equiv_contrapositive: the same
  transfer field in contrapositive (both directions of the named
  field recorded; no further equivalence asserted).
- williams_sep_conditional: WilliamsSepTransferHyp.transfer from
  FastSatShadow to NoPolySizeShape (Thm 1.3 shape, quoted in
  loop_williams_sources_01.md: fast SAT for C-circuits size n^c in
  O(2^n/n^k) for every c implies NTIME[2^n] has no polysize
  C-circuits, proof via simulation plus time hierarchy; the
  simulation and hierarchy steps stay inside the named field).
- grounded_iteFree_of_min: B1 field projection. checkerOf_min and
  tmConstructivePoly_min: B3 discharged in T3 own terms for any
  carrier slot with the bridge Qb.
- size_no_barrier_of_slot (S : CircBetaSlot, beta = sizeC):
  no breaking oracle witness at the size beta.
- steps_no_barrier_of_slot (S : CircStepsSlotSat, run-measured):
  no breaking oracle witness at the steps beta.
- consumed_forced_shape_of_slot (S : CircBetaBarrierSlot,
  beta = empty-run steps): ConsumedForcedShape S, namely finite
  false set, gap point (3,6) oracle-attained at branchCirc, no
  empty witness in the beta-3 fiber, cheap violator fields,
  bounded break costs.
- bridge_equiv_conditional (headline): MinBridgeData + the three
  slot hypotheses with their beta identifications +
  AccThrDeciderHyp + AccThrSepTransferHyp imply the conjunction
  of the size emptiness, the steps emptiness, the consumed forced
  shape, SepACC0Thr, and the B3 checker consequence.

## HYPOTHESIS LIST (every conjunct names its inputs)

1. B : MinBridgeData, in particular
   grounded_iteFree_sufficientFuel (B1, ite-free fragment only)
   and checker (B3 field).
2. Ssize : CircBetaSlot with hbeta_size : beta = sizeC pointwise.
3. Ssteps : CircStepsSlotSat (run-measured consistency +
   universality).
4. Scons : CircBetaBarrierSlot with hbeta_cons : beta =
   empty-run steps pointwise.
5. htierA : AccThrDeciderHyp over abstract CircT/inputLenT/evalSatT.
6. htransfer : AccThrSepTransferHyp over abstract
   LangT/memNQuasiPT/memACC0ThrT (Williams-method content carried
   here, named, not proved).

## GAP ANALYSIS (what an unconditional version would require)

Per REMAINING_TASKS.md sections B1 to B3, read first this loop:

- Frontier decider port (B3a): clone endpoints
  exists_accThrSAT_decider (ThrSAT.lean:761) and
  not_forall_NQuasiP_mem_ACC0Thr (NQuasiPNotACC0Thr.lean:203) at
  cslib-frontier-latest 4e305867 must enter this repo dependency
  graph, discharging htierA and the clone binding of SepACC0Thr,
  and the Williams-method transfer (simulation plus hierarchy,
  loop_williams_sources_01.md method steps 2 to 4) must discharge
  the transfer field instead of naming it. Doc status: Not
  started. This file supplies only the replayed conditional
  skeleton half of B3a (exact signatures, kernel-clean binding).
- Lazy-general B1 completion (B1): MinBridgeData B1 covers only
  the ite-free fragment at sufficient fuel (sister discharge
  prog_tmCost_iteFree, not replayed here). Unconditional needs
  grounding for arbitrary circuits including lazy iteC exact
  counts. Doc status: bridgecoding room, loop_14 list-exactness
  banked; open list-equality strengthening beyond count form for
  arbitrary codings plus Stage2Vanish iff without sensitivity,
  relaunched loop_15. Frozen-beta grounding is permanently
  impossible (proved, doc B1) and is not retried.
- B0 coding class decision (B2): MinBridgeData carries the global
  retraction encode_decode as a hypothesis field. Doc status:
  prog surjectivity REFUTED permanently for the prog class, Nat
  reverse on-image only, owner none assigned; spawn only if a
  transfer verdict requires global B0. Unconditional needs either
  a new coding class with global retraction or the on-image
  restatement of BridgeData B0 (done sister-side in
  bridgetransfer_03/05) propagated into this skeleton.

Adjacent named gaps not in scope here: B3b THR-THR primary text
fetch blocked cycles 1 to 8 (formalize only from opened text);
B3c full TC0 open external mathematics carried as Tc0OpenHyp
sister-side.

## KERNEL

lake env lean BridgeEquivShadow.lean from lean/: EXIT=0. Axioms
printed in file: headline theorems depend only on the standard
trio (propext, Classical.choice, Quot.sound); the CircReplay
grounding-by-definition theorems depend on no axioms. 0 sorryAx;
no native_decide added (decide used only on the replayed small
branchCirc computations, sister pattern).

## VERDICT

CONDITIONAL-ON-FRONTIER-TIER-A skeleton proved: concrete slot
satisfaction at size/steps/consumed betas plus the Tier A decider
hypothesis and named transfer field imply empty barrier at size
and steps, forced finite shape at consumed, SepACC0Thr-shaped
conclusion, and B3 checker discharge in own terms. Unconditional
version blocked by exactly the three gaps above (B3a port, B1
lazy-general completion, B0 coding class decision). No P=NP or
P!=NP claim, no lower-bound claim, no unconditional separation
claim. Sister files read only.

Closures searched: full skeleton replay kernel-green (separation
shapes, MinBridgeData projections, Circ gadgets, three slot
patterns, headline conjunction, contrapositive). Not searched:
clone endpoint port into this repo graph; Williams simulation and
hierarchy discharge of the transfer field; arbitrary-coding lazy
grounding; global B0 coding class.
