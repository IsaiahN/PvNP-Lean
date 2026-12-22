# Loop bridgeequiv_02: B4 skeleton hypothesis discharge (B1/B3/B0 + concrete slots), refire

DECIDES: which hypotheses of the loop_bridgeequiv_01 skeleton are
discharged by landed sister results replayed into
lean/BridgeEquivShadow.lean, which remain, and the refired theorem
list with the exact remaining hypothesis set.
HOURS: one discharge pass (verbatim replay extraction from
committed sister files plus glue), three kernel builds.
PRIOR CASE: loop_bridgeequiv_01 (e69dce77, conditional skeleton),
loop_bridgetransfer_03/05 (B3 rfl identification, B1 leak
characterization), loop_bridgecoding_01/11/12/14 (Nat coding,
evalT characterization, per-class list-exactness, records),
loop_fintable_04, loop_tm2table_05 (QbBridge checkers),
loop_frontierport_01 (B3a scratch verdict).
ANALOGUE: n/a (discharge by replay of landed sister theorems; no
external analogue used as evidence).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound, no
unconditional separation claim. Every refired theorem is
conditional with hypotheses named in its statement.
SCOPE LABEL: P VS NP VERDICT chain item B4, discharge progress
only. This loop is not the P VS NP VERDICT and decides no verdict
item; the remaining Tier A hypotheses below are exactly the
frontier-port blockers.

QUESTION (effect terms): outside the running proof rooms, which
skeleton hypotheses (B1 ite-free field, B3 checker, B0 coding,
three slot satisfactions) can be discharged from landed sisters,
and what is the strongest refired conditional theorem?

DOMAIN CENSUS (actors: replayed sister blocks, discharged fields,
remaining fields; currencies: bits/actions unsummed, axiom sets):
- Appendix A replays (verbatim slices, attribution in file):
  Nat coding + oracle-free fragment + prog/progL/leak machinery
  from BridgeTransferShadow CircApp (bridgecoding_01 to _05
  replay there); pump tmCost lemmas; finite-table checker
  construction from FiniteTableCheckerShadow (fintable_01/03);
  TM2 table construction from TM2TableShadow (tm2table_01-03
  constructions).
- Discharged fields: B1-itefree (sufficientFuel_prog), B1-lazy on
  leakZeroAt points (b1_lazy_tmCost_at_leakZeroAt), B3 at both
  grades (tmConstructivePoly_slotBridgeQb,
  tm2ConstructivePoly_slotBridgeQb, checkerOf_qBridge,
  tm2CheckerOf_qBridge), B0 on-image (algDecode_encode,
  algEncode_decode_on_image), three concrete slots
  (bridgeCandidateSize/Steps/Consumed).
- Remaining fields: Tier A decider hypothesis and Tier A transfer
  field (bridge_equiv_prog_instance), GAP_LAZY_GENERAL (named,
  stated precisely, not inhabited), global B0 encode_decode in
  the section-2 MinBridgeData form (superseded by the on-image
  variant for firing; global form not restated away).
- Not replayed: evalT traced characterization
  (exactAt_iff_codeTrace_circ, bridgecoding_11/12) and per-class
  list-exactness (lazySelCode_listExactAt,
  rfindSelLeaf_listExactAt, bridgecoding_14 sections 33-34).
  Reason stated in file section 8: those sections live in the
  sister-live BridgeCodingShadow tree (modified in-tree by the
  bridgecoding room this loop) and span the evalT/ListExactAt
  machinery; the B1 discharges above use the committed
  BridgeTransferShadow replays of bridgecoding_01 to _05 instead.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as anything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: the conditional skeleton instrument is
improved by replaying landed checker/coding constructions rather
than restated. Fig 8 :40-42: Tier A remaining is a budget/pin fact
(frontierport_01 scratch verdict: direct import infeasible at
v4.36.0 pins, remedy a scheduled lockstep bump), while global B0
for the prog class is underivable-in-principle (refuted heads,
hence the on-image variant). Fig 5 :65-66: GAP_LAZY_GENERAL and
the two remaining Tier A fields are bound as ordinary named terms
with residuals stated, refusable by name.

## DISCHARGED vs REMAINING (per field)

B1 (MinBridgeData.grounded_iteFree_sufficientFuel):
- Ite-free fragment (prog coding): DISCHARGED as
  sufficientFuel_prog (replayed prog_tmCost_iteFree: for iteFree
  c, some fuel F with tmCost O F (prog acode c) 0 =
  (F, queriesOf O (assign acode) c)). Sister precedent preserved:
  the prog discharge is at predicate grade, not as a BridgeData
  instance (frozen-beta form refuted sister-side).
- Lazy fragment (progL coding): DISCHARGED exactly on leakZeroAt
  points (b1_lazy_tmCost_at_leakZeroAt; iff form
  lazy_forced_shape_exact_iff). progL does NOT discharge the
  general statement: progL_not_exact_at_leakCirc (kernel) and
  progL_not_lazy_general.
- Remaining: GAP_LAZY_GENERAL (named def in file): some coding
  family value/query-exact at sufficient fuel for ALL circuits
  including lazy iteC exact counts; list-level strengthening
  (ListExactAt for arbitrary codings) also open beyond banked
  classes per bridgecoding_14 (lazySelCode and rfindSelLeaf
  list-exact sister-side under subcode hypotheses, precSelCode /
  indexSelCode iff empty-base-trace conditions, routedGen2
  count-exact but list-inexact). Owner: bridgecoding room
  (loop_15 relaunched per REMAINING_TASKS B1).
- Concrete instance Alg-grade field: DISCHARGED
  (progInstance_grounded, pump-code existential form as stated;
  label in file distinguishes this weak field form from the
  substantive prog predicate discharge above).

B3 (checker): DISCHARGED for QbBridge at both grades.
tmConstructivePoly_slotBridgeQb (replayed fintable_04 form via
tmConstructivePoly_of_falseSet at bridgeFalseTable) and
tm2ConstructivePoly_slotBridgeQb (replayed tm2table_05 form via
tm2ConstructivePoly_of_rejectTable). checkerOf_qBridge and
tm2CheckerOf_qBridge give the exact CheckerOf/TM2CheckerOf field
shapes; slotBridgeQb_Qb_rfl records the rfl identification
(bridgetransfer_03 pattern). MinBridgeDataOnImage checker field
filled by checkerOf_qBridge in progMinBridgeOnImage.

B0 (coding): MinBridgeData (section 2) requires global
encode_decode; that form is NOT discharged (prog global
surjectivity refuted sister-side; Nat coding reverse holds only
on-image). Restated variant MinBridgeDataOnImage: decode_encode
globally + encode_decode_on_image on the range. Both DISCHARGED
for the concrete algEncode/algDecode coding over the replayed
Nat coding (algDecode_encode from decode_encode bridgecoding_01;
algEncode_decode_on_image from the on-image reverse
bridgecoding_12 form). The on-image variant fires (section 11).

Slots: all three DISCHARGED as concrete instances at
qBridgeReplay (bridgeCandidateSize beta=sizeC,
bridgeCandidateSteps run-measured, bridgeCandidateConsumed
beta=empty-run steps with breakRel at (3,6) and boundedViolators
at N=10; universality by the concrete queries bounds).

Tier A: REMAINING. htierA (AccThrDeciderHyp) and htransfer
(AccThrSepTransferHyp) stay as named hypotheses. Frontier-port
room scratch verdict (loop_frontierport_01): direct path
dependency infeasible at current v4.36.0 pins (scratch A exit 1,
mixed v4.37.0 transitive pins, cache fetch failure); backport
priced at 88 absent local modules for the decider closure alone;
proposal is one scheduled v4.37.0 lockstep bump. Shadow replay
skeleton remains the only honest binding until then.

## REFIRed THEOREMS (section 11)

- bridge_equiv_onImage_conditional: bridge_equiv_conditional with
  MinBridgeDataOnImage (hypotheses: B on-image bundle, three
  slot hypotheses with beta identifications, htierA, htransfer;
  conclusion unchanged).
- bridge_equiv_prog_instance: fired at progMinBridgeOnImage and
  the three concrete slots. Remaining hypotheses EXACTLY:
  htierA and htransfer. Conclusion: no barrier at size beta
  (concrete size slot), none at steps beta (concrete steps
  slot), ConsumedForcedShape bridgeCandidateConsumed,
  SepACC0Thr via the transfer field, B3 TMConstructivePoly
  consequence for any slot with progMinBridgeOnImage.Qb.

## KERNEL

lake env lean BridgeEquivShadow.lean from lean/: EXIT=0 after
three builds (first two exposed one dangling doc comment from a
slice boundary and two glue proof scripts, all fixed in glue
code; no sister replay content altered). Axioms printed for all
new theorems: standard trio [propext, Classical.choice,
Quot.sound] or subsets (slotBridgeQb_Qb_rfl: propext only); 0
sorryAx; no native_decide in file (grep clean). Serialized-build
note: sister lake builds (frontier scratch in Temp; bridgecoding
room file build) were checked before each build; the scratch
lake sat idle with no lean.exe children (~5s CPU over 30+ min
wall), and this file writes no shared oleans (per-file lean
invocation), disclosed here rather than silently overlapped.

## VERDICT

Discharge progress on B4 (P VS NP VERDICT chain item, not the
verdict): B1-itefree, B1-lazy-on-leakZeroAt, B3 both grades, B0
on-image, and all three slot satisfactions discharged at
QbBridge; bridge_equiv_prog_instance refired with exactly two
remaining named hypotheses (Tier A decider + transfer field,
B3a port pending the frontier-port lockstep bump). GAP_LAZY_GENERAL
stated precisely and shown not witnessed by progL. No P=NP or
P!=NP claim, no lower-bound claim, no unconditional separation
claim. Sister files read only (BridgeCodingShadow tree modified
by its own room during this loop; untouched here except reads).

Closures searched: full file kernel-green including Appendix A
replays (Nat coding, prog, progL/leak, fintable construction,
TM2 construction) and all glue. Not searched: evalT/ListExactAt
replay from the sister-live tree; arbitrary-coding lazy
construction; global B0 coding class; clone endpoint import.
