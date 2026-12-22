# Loop bridgecoding_14: list-exactness per class (routedGen2 count-exact but list-inexact) + Stage2Vanish trace-subset characterization

DECIDES: (1) for which banked constructions loop_13's
`ListExactAt` (coded trace list = `traceC` exactly) holds,
under which subcode hypotheses, and where count-exactness
separates from list-exactness inside a named class;
(2) a traced form of loop_11 `Stage2Vanish`: when vanish is
equivalent to the stage-2 trace staying inside the chosen
branch trace, and a counterexample when it is not.
HOURS: one list-exactness pass + one vanish pass.
PRIOR CASE: loop_bridgecoding_13 (9251becb: count vs list
separation, vanish zero-query sufficient + precSelGen
failure), loop_12 (flip obstruction), loop_11 (evalT,
Stage2Vanish), loop_10 (routedGen2 count-routing),
loop_09 (choiceCode, PrecChain), loop_06 (precSelGen).
ANALOGUE: trace append under composition (evalT assembly
mirroring OEvalnQ inv/some lemmas); semantic agreement vs
syntactic list membership (loop_13 remaining shape).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): structural (list-trace stratum)
=> ZOOM traced-prefix/list-trace stratum, not dial.
STOC: not re-attempted this loop (main-session cycle 8
failed to open primary text; provenance unchanged, see
loop_06 record: USER-SUPPLIED-VERBATIM plus Semantic
Scholar abstract corroboration only, not upgraded).

QUESTION (effect terms): loop_13 separated count level
from list level for an ad hoc coding. Which named banked
constructions are list-exact, and under what hypotheses?
Is there a named class that is count-exact but provably
not list-exact? And loop_13 left vanish for merely faithful
(querying but trace-agreeing) subcodes open: is vanish
exactly the traced-subset condition, and where does that
iff fail?

DOMAIN CENSUS (actors: `evalT` append/assembly lemmas;
`TraceListEqAt` subcode hypotheses; `choiceCode X Y` at
stops 1/0; `lazySelCode`, `precSelCode`, `indexSelCode`,
`rfindSelLeaf`; concrete `routedSelCode2` instance;
`TraceSubChosen`, `TraceFlipSensitive`; currency: trace
lists, query counts, oracle agreement):

- List-exactness per class: subcode list hypotheses
  (`TraceListEqAt P 0 O acode c`: every evalT triple of `P`
  at 0 carries list `traceC`), assembly by append lemmas.
- Count-only class: concrete routedGen2 instance, count
  exact (loop_10 count-routing) with trace `[0,0,0]`
  against `traceC [0,1,1]`.
- Vanish traced form: `TraceSubChosen S O acode x y`
  (stage-2 traces at stops 1/0 subset of chosen branch
  traces), `TraceFlipSensitive S O inp` (some traced index
  flip changes the (value,count) outcome).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: the loop_11 `evalT` instrument
is improved (section 33 append/assembly lemmas) rather
than replaced, making per-class list statements statable.
Fig 8 :40-42: list-exactness failing for routedGen2 while
count-exactness holds is not an obstruction to exactness;
the list shape was the wrong sought term for that class,
not an underivable fact. Fig 5 :65-66: `TraceListEqAt`,
`TraceSubChosen`, `TraceFlipSensitive` are bound as
ordinary terms and are each refuted or proved by the same
kernel test.

## TASK 1 RESULT: list-exactness per class (kernel)

Section 33 (foundations, new):

- `traceC_length`: `(traceC O a c).length = (evalC O a c).2.1`.
- `TraceListEqAt` (definition): subcode traces equal
  `traceC` as lists at every successful evalT triple.
- `evalT_success_guard`: successful evalT at fuel `F` has
  input `<= F - 1` (evalT twin of loop_13 guard).
- `evalT_comp_append` / `evalT_pair_append` /
  `evalT_prec_zero_append` / `evalT_prec_one_append`:
  factorization with trace append, mirroring the loop_05
  OEvalnQ inv lemmas at trace level.
- `evalT_comp_of` / `evalT_pair_of` / `evalT_prec_zero_of` /
  `evalT_prec_one_of`: matching assembly lemmas (guards
  from subevaluation successes via `evalT_success_guard`).
- `evalT_zero_at` (input `< F`), `evalT_id_at`,
  `evalT_notProg_at`, `evalT_constNat_at`,
  `evalT_query_const_at`, `evalT_query_at`: leaf triples.
- `evalT_triple_of_exact`: ExactAt at some fuel plus
  `TraceListEqAt` gives the full evalT triple
  (value, count, `traceC`) at any larger fuel.

Section 34 (per class, new):

- `choiceCode_at_one_traceList` / `_at_zero_traceList`:
  if the selected subcode is ExactAt and `TraceListEqAt`
  at 0, every evalT triple of `choiceCode X Y` at stop 1
  (resp. 0) has value/count of the chosen branch and list
  `traceC` of that branch. The unselected half contributes
  empty trace and zero queries (yChoice at 1, symm. at 0).
- `lazySelCode_listExactAt` (LIST-EXACT): `cc, X, Y` each
  ExactAt and `TraceListEqAt` implies
  `ListExactAt (lazySelCode cc X Y) O acode (.iteC cond x y)`.
  No leak hypothesis, matching loop_09 count exactness.
- `precSelCode_listExactAt_iff` (IFF): under the same
  subcode hypotheses, list-exact iff
  `(evalC O (assign acode) cond).1 = false` or
  `traceC O (assign acode) y = []`. The prec form pays the
  base (then-branch) trace before the condition is known;
  list-exactness survives only when the paid base trace is
  empty (else branch taken, cond false) or the then trace
  itself is empty.
- `indexSelCode_listExactAt_iff` (IFF): under the same
  subcode hypotheses, list-exact iff `idx % 2 = 0` or
  cond false or `traceC y = []`. The parity selector
  (loop_11) routes to the lazy form exactly when even.
- `rfindSelLeaf_listExactAt` (LIST-EXACT, unconditional):
  the rfind-headed leaf selector of loop_06 is list-exact
  on `.iteC (.oracleLeaf c0) (.oracleLeaf c1) (.oracleLeaf c2)`
  for all indices.

Section 35 (count-exact but list-inexact, new):

- `routedGen2_countExact_not_listExact` (COUNTEREXAMPLE):
  the concrete `routedSelCode2` instance (count-routing
  `ct` tracing `[0]`, route at prec level 1, `B0` the
  query leaf paid at both prec levels, `B1 = .comp .right
  .right`) at the all-true oracle, `acode 0`, on
  `.iteC (.oracleLeaf 0) (.andC (.oracleLeaf 1) (.oracleLeaf 1))
  (.oracleLeaf 2)` satisfies `ExactAt` (count 3 = lazy
  count, loop_10 count-routing leak satisfied) AND
  `not ListExactAt`: its evalT trace is `[0,0,0]` at every
  fuel (kernel: `evalT_mono_ge`/`evalT_unique` against the
  fuel-12 computation) while
  `traceC = [0,1,1]`. Hence loop_10 routedGen2 is
  count-exact but list-inexact as a class, not only for an
  ad hoc coding (loop_13).

## TASK 2 RESULT: Stage2Vanish characterization (kernel)

Section 36 (new):

- `TraceSubChosen S O acode x y` (definition): every evalT
  trace list of `S` at stop 1 (resp. 0) has all entries in
  `traceC x` (resp. `traceC y`).
- `stage2Vanish_of_traceSub` (SUFFICIENT, general): 
  `TraceSubChosen` implies `Stage2Vanish`, for arbitrary
  stage-2 `S` (via `evalT_agree` transported along the
  subset inclusions). This closes loop_13's remaining
  shape at the semantic level: merely faithful subcodes
  (querying but trace-subset) vanish, no zero-query
  hypothesis needed.
- `TraceFlipSensitive S O inp` (definition): some traced
  index `j` in some successful evalT trace at `inp` flips
  the (value,count) outcome under `flipAt O j`.
- `traceSub_of_stage2Vanish_sensitive` (CONVERSE under
  sensitivity): if `S` is flip-sensitive at both stops and
  `Stage2Vanish` holds, then `TraceSubChosen` holds (an
  index outside the chosen trace agrees with the base
  oracle on the chosen trace, so vanish forces the flip
  outcome to agree, contradicting sensitivity).
- `stage2Vanish_iff_traceSub_of_sensitive` (IFF under
  sensitivity): `Stage2Vanish <-> TraceSubChosen` for
  flip-sensitive `S` at both stops.
- `traceSub_not_imp_from_stage2Vanish` (FAILURE without
  sensitivity): `S = .prec Bc Sc` with
  `Bc = .comp .left (.pair (.comp .query (constNat 2))
  (.comp .query (constNat 1)))` and
  `Sc = .comp .left (.pair (.comp .query (constNat 1))
  (.comp .query (constNat 2)))` at the all-true oracle,
  `acode 0`, `x = .oracleLeaf 1`, `y = .oracleLeaf 2`:
  `Stage2Vanish` holds at both stops (both values are
  flip-invariant: the queried indices are read and
  discarded, `.left` returns the base value), yet
  `TraceSubChosen` fails (trace at stop 1 is
  `[2,1,2,1,1,2]`, containing the unchosen index 2).
  Vanish does not imply trace-subset in general; the
  sensitivity hypothesis in the iff is load-bearing.

## VERDICT

- Task 1: list-exactness characterized per banked class.
  `lazySelCode` and `rfindSelLeaf` are list-exact (the
  latter unconditionally); `choiceCode` steps are
  list-exact under subcode `TraceListEqAt`; `precSelCode`
  list-exact iff cond false or then-trace empty;
  `indexSelCode` list-exact iff selector even or cond
  false or then-trace empty. `routedGen2` is count-exact
  but list-inexact (concrete kernel counterexample,
  trace `[0,0,0]` vs `[0,1,1]`). Count level (loop_11/12)
  remains the invariant all classes meet; list level is
  met exactly by the lazy/rfind classes and by prec forms
  only in the empty-base-trace cases.
- Task 2: `Stage2Vanish` characterized in traced form.
  Trace-subset implies vanish for arbitrary stage 2
  (general sufficient condition, strictly beyond the
  loop_13 zero-query classes); vanish implies trace-subset
  under flip-sensitivity at both stops, giving an iff in
  that class; without sensitivity the implication fails
  (queried-and-discarded redundant trace counterexample).
- No P=NP/P!=NP claim; no circuit lower bound. STOC not
  re-attempted (cycle 8 main session; provenance unchanged).

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections
33-36): standard trio [propext, Classical.choice,
Quot.sound] or subsets; 0 sorryAx. Sister files read only.

Closures searched: evalT append factorization for
comp/pair/prec at levels 0/1 and matching assembly;
leaf triples (zero/id/notProg/constNat/query) at explicit
fuel guards; choice extraction at both stops with
subcode triple reassembly at a common large fuel;
lazySel assembly through choice at the selected stop;
precSel forward/backward list analysis (paid base trace
forces the iff disjunction); indexSel parity split;
rfindSelLeaf concrete leaf computation; routedGen2
concrete instance (ct/route/B0/B1 evals at fuels 11/12,
PrecChain count, list mismatch by mono+unique);
traceSub transport via evalT_agree; sensitive converse
via flipAt agreement off the chosen trace; redundant-trace
counterexample concrete evals at both stops and both
flipped oracles. Not closed: flip-sensitivity of the
banked precSelGen/choice stage-2 codes as a decidable
predicate (iff proved conditional on the defined
sensitivity props); list-exactness of routedGen at prec
levels above 1 beyond the loop_10 count form (section 35
counterexample is level 1; higher levels inherit the
paid-twice base trace by the PrecChain count shape, not
proved here); syntactic (non-traced) form of
TraceSubChosen.
