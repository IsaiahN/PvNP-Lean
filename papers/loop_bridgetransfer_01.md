# Loop bridgetransfer_01: conditional TRANSFER theorems over BridgeData

DECIDES: whether the clock-classification verdicts (RichPad pump
emptiness, code-only separation boundary, checker constructivity)
apply to a concrete instantiation, conditional on stated bridge
axioms packaged as abstract data.
HOURS: one kernel pass; sister instantiation room in parallel.
PRIOR CASE: loop_richness_01 (RichPad, schema_barrier_empty_of_rich),
loop_codeclock_01 (separation iff), loop_labelling_watson_03
(EXT-G/TM-BETA adoption), clock_grouping_coverage (minimum set).
ANALOGUE: n/a (conditional transfer; the schema pump is the
pattern instantiated, at bridge grade).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
filler existence claim. Every theorem is conditional on named
BridgeData fields or named hypotheses.

QUESTION (effect terms): if a concrete instantiation is packaged
as BridgeData (coding, costs, Qb, beta clock, axioms B1 to B4),
then (T1) RichPad beta kills any concrete barrier instance, (T2)
separated code-only beta instead forces a finite false-set shape
with gap witnesses, and (T3) the checker field transfers exactly
as TMConstructivePoly in its own terms. Which fields does each
transfer actually consume, and what remains owed by an
instantiation room?

DOMAIN CENSUS (actors: Alg, encode/decode, costO/costA, Qb, f,
beta, checker, status; currencies bits/actions unsummed, as in
SlotIIAtom sections 0, 25, 31, 36, 38):

- SlotData/OracleSlot grade (SlotIIAtom:79-89, :254-269): cost is a
  free field; EXT-G is conservative here (loop_labelling_watson_03
  section 4).
- TM grade (SlotIIAtom section 36, TMBetaSlot :5208-5225):
  tm_consistent_beta is the primary B1 shape:
  oracleCost O p = tmCost (fun n => O (query, n)) (beta p) p.1 p.2.
- Consumed grade (SlotIIAtom section 38, ConsumedBetaSlot
  :6779-6794): tm_consistent_consumed against costFun/evalB2. This
  is the B1 variant stated beside the primary form.
- RichPad (RichnessShadow:447-449): padded-pump richness over
  padPair (pumpCode q') k; schema_barrier_empty_of_rich (:514-518)
  is the pattern T1 instantiates.
- SeparatedClock (CodeClockShadow Separatedκ :266-270, replayed):
  code-only separation is exactly failure of breaking
  attainability (attainableBreaking_iff_not_separated :308-313).
- Headline sibling verdicts read (file headers + records):
  loop_collapse_15 (product/weighted clocks, RichPad side decided,
  persistence gaps remain kernel-native in places), loop_sqbound_15
  (both squared clocks persistence UNKNOWN, DERIVED-ABOVE-B0 not
  earned, one native table chunk). Those clocks enter here only
  through the generic RichPad/SeparatedClock hypotheses.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32 classifies BridgeData as an instrument
improvement over the bare slot fields (coding retraction added,
costs still returned); the improvement is recorded, not derived.
Fig 8 :40-42 classifies the B1 to B4 fields: underivable from the
slot spec alone, supplied as named hypotheses; each transfer
theorem must name which fields it consumes or it becomes a silent
rewrite. Fig 5 :65-66 licenses binding BridgeData as an ordinary
term (a structure) so the instantiation room can test candidates
field by field. Triangulated across three low-overlap lines, one
Tether pool. WORLD: none opened.

## BRIDGE DATA (lean/BridgeTransferShadow.lean)

Fields: Alg, encode : Alg -> OCode x Nat, decode (retraction
encode_decode), costO, costA, Qb, f, beta : OCode x Nat -> Nat.
Axiom fields: B1 tm_grounded (primary TM-BETA form, oracle
transported along decode at query codes, clock beta at the coded
pair); B1 variant TMGroundedConsumed (costFun/evalB2 form, stated
beside, not used by T1 to T3); B2 costA_bool; universal, hf_notQ,
hf_cheap, hf_nonzero, two_algs, cost_nonconstant; B3 checker
(unfolded TMConstructivePoly shape as a hypothesis-field, not
assumed proved); B4 status : RichPad beta or code-only separated
beta (Prop field). toSlotData packages the slot fields.
ConcreteBarrier B is the breaking branch (exists O A, Qb false).
RichPad, padPair, padPump_tmCost replayed from RichnessShadow;
SeparatedClock and AttainableBreakingClock replayed from
CodeClockShadow/RichnessShadow; pumpCode/codeSize/tmCost from
SlotIIAtom (imported). No sister file imported as a library.

## TRANSFER THEOREMS (kernel, all CONDITIONAL)

- T1 no_barrier_of_richPad: RichPad B.beta -> not ConcreteBarrier B.
  Consumes B1, retraction, universal; beta = 0 case by tmCost_zero.
  This is schema_barrier_empty_of_rich at bridge grade.
- T2 separated_shape: code-only separated beta (hypotheses hbeta,
  hsep) + filler hypotheses (boundedViolators, ConcreteBarrier)
  give: not AttainableBreakingClock B.beta (no impossibility
  transferred), finite Qb false set (finite_false_of_bounded),
  break-witness costs below the bound
  (break_cost_lt_of_bounded), and the gap point concretely
  witnessed in Alg with no empty fiber witness (gap_concrete).
- T3 checker_transfer: B3 field -> TMConstructivePoly B.toSlotData,
  and checker_transfer_of_tm2 conditional on TM2ConstructivePoly
  plus the named simulation hypothesis (SlotIIAtom section 27).
  "In its own terms" is exactly the TMConstructivePoly existential
  for this Qb; no complexity-class claim.

Kernel: lake env lean BridgeTransferShadow.lean (from lean/)
EXIT=0; standard trio only on all audited theorems; 0 sorryAx;
no native_decide.

## OBLIGATION LIST (for a real bridge; status at loop_01)

- B0 coding retraction encode/decode: OPEN (owed by instantiation
  room; circuits must code to OCode x Nat with a decode section).
- B1 primary tm_grounded: OPEN for circuits. FALSE-FOR-CANDIDATE-CLASS
  if the natural circuit cost is not tmCost-shaped (to be decided
  by the instantiation room's cost definition; both variants are
  stated so the room picks one and proves it).
- B1 variant consumed costFun form: OPEN, same caveat.
- B2 costA_bool: OPEN for circuits.
- B3 checker: OPEN for circuits (hypothesis-field only).
- B4 status: OPEN for the circuit-induced clock. Conditional
  analysis: a size clock is code-only (separation boundary
  applies; SlotIIAtom size4_empty_ne is a landed kernel gap fact
  at (4,4) for the OCode size clock); a steps/consumed clock is
  run-measured, neither RichPad nor code-only separated in the
  frozen form. Decided concretely in loop_bridgetransfer_02 once
  the sister spectra landed.

## VERDICT

Conditional transfer room complete: BridgeData definition plus
T1, T2, T3 kernel-proved over named fields, all labelled
CONDITIONAL. No concrete instantiation is claimed to satisfy any
field. No P=NP/P!=NP claim, no circuit lower bound. Sister files
(SlotIIAtom, RichnessShadow, CodeClockShadow, BothCollapseShadow,
SquaredBoundShadow, docs) untouched.

Closures searched: RichPad pump at bridge grade (T1); separation
to finite-false-set plus concrete gap transport (T2); checker
field to TMConstructivePoly and TM2 variant under named sim
hypothesis (T3). Not searched: any concrete Circ coding (B0),
any concrete tmCost factorization (B1), circuit checker (B3).
Followed up in loop_bridgetransfer_02.
