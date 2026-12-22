# Loop bridgecoding_16: decidable circuit redundancy + XOR joint-flip family + k-way exotic coding (38 separation)

DECIDES: (1) completion of loop_15 redundant-index
characterization: which redundancy notion is decidable,
what oracleIdx membership does and does not decide, and a
general family separating joint flip invariance from
per-index flip invariance (dual to loop_15's OR code);
(2) list-exactness for arbitrary codings Circ -> OCode:
normalization, and an exotic k-way index-selective coding
outside the parity/compositional classes of the loop_14/15
table, with its list-exactness characterization.
HOURS: one redundancy pass + one exotic-coding pass.
PRIOR CASE: loop_bridgecoding_15 (1e4aa6e6: joint iff,
naive unions refuted, classification table), loop_14,
loop_13, loop_12 (flipAt, evalC_eq_of_agreeIdx),
loop_11 (evalT, indexSelCode parity), loop_05.
ANALOGUE: parity (XOR) vs threshold (OR) of queried bits;
finite-modulus selection functions over a whole-circuit
index.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): structural (trace-index redundancy
stratum) => ZOOM traced-evaluation stratum, not dial.
STOC: skipped this loop (main-session cycle 9 failed today,
ECCC maintenance; provenance unchanged from loop_06).

QUESTION (effect terms): loop_15 left joint redundancy as
the minimal vanish notion abstractly. Which concrete
redundancy tests decide it (circuit-level `evalC` flip
equality vs stage-2 per-index flip invariance)? Is there a
stage-2 code family whose queried indices are jointly
flip-invariant as a set while no single index is? And for
arbitrary (non-compositional) codings, is the loop_14/15
table exhaustive, or is there a list-exact coding outside
those classes?

DOMAIN CENSUS (actors: `CircuitRedundantIdx` (evalC flip
equality, loop_15); `oracleIdx` membership; `flipList` /
`SetFlipInvariant`; `xorPairCode i j` (and/or/not kit);
`listExactAt_iff_evalT` normalization; `indexSelKCode`
(mod-3 selection); `kWayCoding` on all Circ; currency:
decidable equality of triples, traced lists, index
arithmetic mod 2 vs mod 3):

- Circuit redundancy: decidable equality; oracleIdx
  non-membership sufficient; dead-index membership not
  obstructive.
- Stage-2 flip invariance: per-index (loop_15) vs setwise
  (this loop); XOR separates them in the opposite
  direction from OR.
- Codings: parity selection (loop_11) vs mod-3 selection
  (this loop) over a whole-circuit index, uniform in the
  modulus.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 5 :65-66: `circuitRedundantIdx_decidable`,
`SetFlipInvariant`, `indexSelKCode` are bound as ordinary
terms and tested by the same kernel test; the decidable
object is the evalC equality, not the oracleIdx guess.
Fig 8 :40-42: oracleIdx membership failing to decide
redundancy is not underivability; the exact term (evalC
flip equality) was already in the closure. Fig 6 :32:
the prog kit (andProg/notProg/orProg) is improved by
composition into xorPairCode rather than replaced.

## TASK 1 RESULT: redundancy characterization (kernel)

Section 39 (new):

- `circuitRedundantIdx_decidable` (info): circuit
  redundancy is decidable for every (O, acode, cond, x, y,
  j): it unfolds to equality of two evalC triples, an
  instance of DecidableEq. Contrast: stage-2
  `TraceIdxFlipInvariant` quantifies over all fuels and
  flipped results (a Pi-type over Nat), with no such
  finite test in the file; loop_15 joint redundancy is
  likewise a Pi statement. Vanish characterization status:
  loop_15's joint iff stands as the general form;
  decidability holds exactly at the circuit-evalC level.
- `not_mem_oracleIdx_imp_circuitRedundant`: indices
  outside `oracleIdx (.iteC cond x y)` are redundant, via
  loop_12 `evalC_eq_of_agreeIdx` and `flipAt_agree_of_ne`.
- `circuitRedundantIdx_dead_mem` (converse fails): index 2
  of `.iteC (leaf 0) (leaf 1) (leaf 2)` at the all-true
  oracle lies in `oracleIdx` yet is circuit-redundant
  (dead else-leaf under a true cond). So oracleIdx
  membership is sufficient-not-necessary; the decidable
  evalC equality is the complete test.
- `xorPairCode_evalT`: traced evaluation of
  `.comp orProg (pair (and Q_i (not Q_j)) (and (not Q_i)
  Q_j))` at fuel 100 for arbitrary oracle: value
  `a(1-b)+(1-a)b-(a(1-b))((1-a)b)`, count 4, trace
  `[i,j,i,j]`, for i,j < 50 (and/or/not prog triples by
  evalT_of_some + length 0, assembled by section 33).
- `xorPairCode_joint_not_individual` (FAMILY): for every
  distinct i,j < 50 at the all-true oracle: neither i nor
  j is `TraceIdxFlipInvariant` for `xorPairCode i j`
  (single flip sends value 0 to 1), the set {i,j} is
  `SetFlipInvariant` (simultaneous flipList flip preserves
  (0,4) at every fueled traced evaluation containing the
  set), and `Stage2Vanish` fails for chosen `.constT`.
  This dualizes loop_15's OR code (each index individually
  invariant, the pair jointly essential): joint invariance
  neither implies nor is implied by per-index invariance.
  Sensitivity collapse (loop_15) is the bridge: under
  flip-sensitivity joint redundancy of a traced list
  forces every extra index to be individually sensitive,
  i.e. no extra indices at all (trace-subset).

Vanish characterization, updated: loop_15 joint iff
(general, minimal) + sensitivity collapse (sufficient
extra) + this loop's strictness witnesses in both
directions (OR: per-index invariant, jointly essential;
XOR family: jointly invariant, per-index essential) +
decidable circuit test with oracleIdx sufficient and
dead-index caveat. Redundant indices for stage 2 are
exactly jointly redundant traced lists; circuit
redundancy decides the evalC side only.

## TASK 2 RESULT: arbitrary codings + exotic k-way (kernel)

Section 40 (new):

- `listExactAt_iff_evalT` (NORMALIZATION): for any code
  `P` (in particular any `coding c`), `ListExactAt P` iff
  some traced evaluation has the canonical payload
  (bit, lazy count, `traceC`). The loop_11 traced
  characterization at list level; content is in which
  codings satisfy it.
- `indexSelKCode cc X Y idx` (EXOTIC): mod-3 whole-index
  selection: 0 -> `lazySelCode`, 1 -> `precSelCode`,
  2 -> `twoStageRfSel cc rfCode (choiceCode X Y)`.
- `indexSelKCode_listExactAt_iff` (IFF): under ExactAt +
  TraceListEqAt subcodes, list-exact iff `idx % 3 = 0`, or
  (`idx % 3 = 1` and (cond false or `traceC y = []`)), or
  `idx % 3 = 2`. The mod-2 branch is unconditional via loop_15
  `twoStageRfSel_listExactAt_iff` plus loop_14 choiceCode
  trace lists (assembled as `ListExactInput` at the stop).
- `kWayCoding acode idx : Circ -> OCode` (full coding):
  const/input/leaf/not/and/or/oracleOf by the prog kit,
  iteC node by `indexSelKCode` over recursive subcodings.
  `kWayCoding_listExactAt_iteC`: node characterization
  inherited from the iff above.
- `indexSelKCode_four_ne_parity` (SEPARATION): at idx 4,
  k-way list-exactness is the prec-conditional
  (cond false or `traceC y = []`) while parity
  `indexSelCode` at the same idx 4 is list-exact
  unconditionally (even -> lazy). The mod-3 selection
  class is not the mod-2 class; selection by idx % (k+1)
  is uniform in k, so no finite modulus table exhausts
  index-dependent codings. Compositional-selector classes
  (lazy/choice/prec with internal selection) are therefore
  NOT exhaustive for arbitrary codings: whole-index
  selection is a distinct, list-exactness-changing axis
  (loop_11 parity was the k=1 case; this loop is k=2
  with a third, twoStage, branch).

Table update (loop_15 table plus this loop): new row
`indexSelKCode`/`kWayCoding` - list-exact iff the
selected branch condition holds (mod 2 twoStage branch
unconditional under subcode list-faithfulness). All other
rows unchanged. Unconditional rows remain:
`rfindSelLeaf` only (plus selected branches above).

## VERDICT

- Task 1: redundancy characterization completed at the
  available grains: circuit redundancy decidable via
  evalC equality (oracleIdx outside sufficient, dead
  index inside still redundant - kernel witnesses);
  stage-2 joint redundancy (loop_15) is the exact vanish
  slack, strictly weaker than per-index invariance in one
  direction (OR, loop_15) and strictly stronger in the
  other (XOR family, this loop: setwise invariant, no
  individual invariance). Sensitivity collapse recovered
  as the sufficient extra identifying the two at the
  subset end.
- Task 2: arbitrary codings normalized
  (`listExactAt_iff_evalT`); exhaustiveness of the
  compositional classes REFUTED by construction: the
  mod-3 k-way coding is list-exact under the stated
  branch conditions and separated from the parity class
  at idx 4 (kernel). General pattern: selection by
  idx % (k+1) over banked selectors, uniform in k (only
  k=2 proved here).
- No P=NP/P!=NP claim; no circuit lower bound. STOC
  skipped (cycle 9 main session; provenance unchanged).

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized builds, no concurrent lean at build time):
EXIT=0; #print axioms appended for all new theorems
(sections 39-40): standard trio [propext, Classical.choice,
Quot.sound] or subsets; 0 sorryAx. Sister files read only.

Closures searched: decidability instance by unfolding to
DecidableEq on evalC triples; oracleIdx agreement via
evalC_eq_of_agreeIdx; dead-index concrete simp computation;
XOR triples at fuel 100 for arbitrary oracle (prog-kit
evalT_of_some + spec length, pair/comp assembly), flip
values at flipAt/flipList oracles by simp [flipAt/flipList]
with i != j case facts, cross-fuel uniqueness for
SetFlipInvariant at arbitrary fuel; choiceCode ListExactInput
at both stops (loop_14 trace lists over loop_09 eval
existence); mod-3 case split with loop_14/15 iffs;
kWayCoding structural recursion and node rfl unfolding;
idx-4 separation by numeral mod computation. Not closed:
general modulus k (only mod 3 proved; construction pattern
uniform but the twoStage branch assembly is mod-3 specific
in the proof); decidability of stage-2 joint redundancy
for concrete codes (Pi over oracles/fuels; the XOR/OR
witnesses are decided by computation at specific fuels,
not by a general decision procedure); per-input
(forall-oracle) forms of circuit redundancy (fixed-oracle
statement proved); list-exactness of kWayCoding at
non-iteC nodes under subcode list hypotheses (leaf/oracleOf
shapes assemble from prog triples but are not packaged
here beyond the node characterization).
