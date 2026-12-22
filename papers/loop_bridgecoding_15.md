# Loop bridgecoding_15: Stage2Vanish general iff via joint redundancy (naive unions refuted) + list-exact classification table

DECIDES: (1) a sensitivity-free characterization of
loop_11 `Stage2Vanish`: the natural candidate (traced
indices lie in chosen trace union redundant indices) tested
in both readings (redundant for the whole circuit, and
redundant per single flip for stage 2); (2) completion of
the loop_14 per-class list-exactness table across all
banked selector classes, as kernel corollaries.
HOURS: one vanish pass + one classification pass.
PRIOR CASE: loop_bridgecoding_14 (4be3d7c5: per-class list
iff for lazySel/precSel/indexSel, rfindSelLeaf unconditional,
routedGen2 count-exact list-inexact, TraceSubChosen iff
under sensitivity), loop_13, loop_12, loop_11 (evalT,
Stage2Vanish, flip machinery), loop_10 (routedGen2),
loop_09 (choiceCode, PrecChain), loop_05 (eagerSel
obstruction).
ANALOGUE: joint vs per-coordinate redundancy (OR of two
queries); append factorization and length splitting of
traced lists (section 33 lemmas).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): structural (trace stratum)
=> ZOOM traced-evaluation stratum, not dial (this loop).
STOC: not re-attempted (main-session cycle 8 failed this
hour; provenance unchanged from loop_06: USER-SUPPLIED-
VERBATIM plus Semantic Scholar abstract corroboration
only, not upgraded).

QUESTION (effect terms): loop_14 characterized vanish by
trace-subset under flip-sensitivity, and refuted
trace-subset from vanish in general (redundant traced
queries). Without sensitivity, is vanish exactly
"traced indices subset of chosen trace union redundant
indices"? Which table rows for the eight banked selector
classes are now complete list-exactness statements?

DOMAIN CENSUS (actors: `CircuitRedundantIdx` (flip leaves
whole-circuit `evalC` unchanged); `TraceIdxFlipInvariant`
(per-index single-flip invariance of stage 2);
`ListJointRedundant` (whole traced list jointly redundant
beyond chosen); OR-of-queries stage 2; loop_14 redundant
stage-2 code; `ListExactInput`; `twoStageRfSel` with
rfCode; currency: traced lists, flips, oracle agreement):

- Naive vanish union: traced list at each stop inside
  chosen trace, or each extra traced index redundant
  (circuit reading or per-index-flip reading).
- Joint vanish form: traced list inside chosen trace, or
  the whole list jointly redundant beyond it.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42: both naive unions failing is
not an obstruction to a vanish characterization; the
per-index sought shape was wrong, the joint shape is the
one the mechanisms meet. Fig 5 :65-66: `ListJointRedundant`
bound as an ordinary term is proved equivalent by the same
kernel test, and its two weakenings are each refuted.
Fig 6 :32: `evalT` plus loop_14 append lemmas, improved
again (factorization at the twoStage selector), carry the
classification without new instruments.

## TASK 1 RESULT: general vanish iff (kernel)

Section 37 (new):

- `stage2Vanish_iff_traceUnionJoint` (IFF, general): for
  arbitrary stage-2 `S`, `Stage2Vanish` iff
  `TraceUnionJointVanish`: at each stop, every traced list
  either lies inside the chosen-branch trace or is jointly
  redundant beyond it (`ListJointRedundant`: every oracle
  agreeing on the chosen trace preserves the result pair
  at the same fuel). No sensitivity hypothesis. Forward
  via `evalT_spec` and fuel-uniqueness of traced triples;
  reverse via `evalT_agree` (subset case) and the joint
  definition. This is the minimal traced form: joint
  redundancy of the extra traced indices is exactly the
  slack vanish permits.
- `orStage2_naiveUnion_not_vanish` (COUNTEREXAMPLE,
  sufficiency fails for BOTH naive readings): stage 2
  `S = .comp orProg (.pair Q0 Q1)` (OR of queries 0 and 1)
  at the all-true oracle, chosen branch `.constT` (trace
  `[]`), cond `.oracleLeaf 2`. Its stop-1 trace is `[0,1]`
  at every fuel (kernel: concrete fuel-30 triple +
  mono/uniqueness). Each traced index is per-index
  flip-invariant (`TraceIdxFlipInvariant`: flipping 0
  alone or 1 alone leaves the OR at 1), and each is
  circuit-redundant (flipping either leaves
  `evalC (.iteC (leaf 2) constT constF)` unchanged).
  Yet vanish fails: the all-false oracle agrees on `[]`
  and sends the result from `(1,2)` to `(0,2)`. Simultaneous
  flips of individually redundant indices interact; the
  union must be joint, not per-index.
- `redundantStage2_not_circuitUnion` (COUNTEREXAMPLE,
  necessity fails for the circuit reading): the loop_14
  redundant code `.prec Bc Sc` vanishes at the all-true
  oracle on `(leaf 1, leaf 2)` (loop_14 theorem), but with
  cond `.oracleLeaf 2` its stop-1 trace
  `[2,1,2,1,1,2]` contains index 2, outside the chosen
  trace `[1]` and not circuit-redundant (flipping 2 flips
  the cond, changing the whole `evalC`). Vanish does not
  force traced indices to be circuit-redundant; redundancy
  is a property of stage 2 relative to the chosen trace,
  not of the whole circuit.
- `traceSub_of_traceUnionJoint_sensitive`: under
  `TraceFlipSensitive` at both stops, the joint form
  collapses to `TraceSubChosen` (loop_14 recovered):
  sensitivity is a sufficient extra hypothesis that kills
  joint redundancy; the minimal extra notion is joint
  redundancy itself, and per-index/circuit weakenings are
  both refuted above (kernel counterexamples).
- `redundantStage2_traceUnionJoint`: the loop_14 redundant
  code satisfies the joint form (via the iff); its extra
  traced index 2 is jointly redundant at stop 1 and
  index 1 at stop 0.

## TASK 2 RESULT: classification table (kernel)

Section 38 (new):

- `ListExactInput` (definition): list-level exactness at a
  stop input.
- `twoStageRfSel_listExactAt_iff` (IFF, new):
  `ListExactAt (twoStageRfSel cc rfCode S)` at the iteC
  node iff `TraceListEqAt cc` at 0 and `ListExactInput S`
  at the stop input for the chosen branch (given
  `ExactAt cc`). Forward: section 33 append factorization
  through comp/rfind/pair/id/zero halves, cond values by
  ExactAt uniqueness, rfind/id/zero halves contribute
  empty traces (count 0), list splitting by
  `traceC_length`; backward: assembly at a common fuel
  (cond triple by `evalT_triple_of_exact`, rfCode triple
  count 0 hence trace `[]`, stage-2 triple mono).
- `listExact_classification` (TABLE, one conjunction of
  corollaries citing banked theorems):

  | class | list-exact status (kernel) |
  |---|---|
  | `lazySelCode cc X Y` | list-exact under ExactAt + TraceListEqAt subcodes (loop_14) |
  | `choiceCode X Y` at stops 1/0 | triple form: selected-subcode list hypotheses give value/count/`traceC` of chosen branch (loop_14) |
  | `rfindSelLeaf c0 c1 c2` | list-exact unconditionally (loop_14) |
  | `precSelCode cc xc yc` | iff cond false or `traceC y = []` (loop_14) |
  | `eagerSelCode F cc xc yc` | necessary only: list-exact implies cond-true forces `count y = 0` and cond-false forces `count x = 0` (loop_13 list-to-count + loop_05 obstruction); hence `not ListExactAt` whenever cond true and count y > 0. No sufficiency claimed |
  | `routedSelCode2 ct route B0 B1` | count-exact iff `RoutedArmExactGen2` (loop_10); concrete instance count-exact but `not ListExactAt`, trace `[0,0,0]` vs `[0,1,1]` (loop_14) |
  | `indexSelCode cc X Y idx` | iff `idx % 2 = 0` or cond false or `traceC y = []` (loop_14) |
  | `twoStageRfSel cc rfCode S` | iff `TraceListEqAt cc` and `ListExactInput S` at stop (section 38, this loop) |

  Unconditional vs conditional summary: only
  `rfindSelLeaf` is list-exact with no hypotheses.
  `lazySelCode`/`choiceCode` are list-exact under subcode
  list-faithfulness (no leak condition). `precSelCode` and
  `indexSelCode` are iff-characterized with an
  empty-base-trace disjunct. `twoStageRfSel` is
  iff-characterized by cond faithfulness plus stage-2
  stop list-exactness. `eagerSelCode` has only necessary
  conditions banked (both branches are eagerly traced, so
  the unchosen trace in general appears; sufficiency would
  require both branch traces empty in the unchosen
  position, not proved as a class iff here).
  `routedGen2` is count-characterized with a concrete
  list-level counterexample separating the levels.

## VERDICT

- Task 1: the naive sensitivity-free iff is FALSE in both
  readings as stated (kernel counterexamples: OR code for
  sufficiency of per-index-flip and circuit unions;
  loop_14 redundant code for necessity of the circuit
  union). The correct general iff replaces "redundant
  indices" by jointly redundant traced lists
  (`stage2Vanish_iff_traceUnionJoint`, kernel).
  Sensitivity remains a sufficient extra collapsing the
  joint form to trace-subset; minimal extra = joint
  redundancy. Vanish iff status: characterization complete
  at the traced level, no sensitivity needed.
- Task 2: classification table complete as kernel
  corollaries (`listExact_classification`), with one new
  iff proved this loop (`twoStageRfSel`). Remaining open
  rows by design: eagerSelCode sufficiency (necessary
  conditions only) and routedGen2 list-level iff beyond
  the concrete counterexample (count iff banked).
- No P=NP/P!=NP claim; no circuit lower bound. STOC not
  re-attempted (cycle 8 main session; provenance unchanged).

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized builds): EXIT=0; #print axioms appended for all
new theorems (sections 37-38): standard trio
[propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: joint-redundancy definition and both
iff directions (evalT_spec/of_some/agree, fuel mono +
unique for cross-fuel triple identification); OR stage-2
concrete fuel-30 triples at true/flip0/flip1/false oracles
(via orProg_eval + query_const_at + comp/pair assembly),
circuit-redundancy simp computations on leaves/consts;
redundant code stop-1 triple via prec_one assembly over
Bc/Sc query-pair triples; sensitivity collapse replay;
twoStage factorization through comp/rfind/pair/comp-id/
zero with count-length splitting (local append-cancel
lemma), assembly at common fuel. Not closed: eagerSelCode
list sufficiency as a class iff; routedGen2 list-level
iff at prec levels above 1 (concrete level-1
counterexample banked); decidability of
ListJointRedundant / TraceFlipSensitive for banked stage-2
codes (props proved conditional on the defined forms);
per-input (forall-oracle) forms of the joint iff beyond
the fixed-oracle Stage2Vanish statement.
