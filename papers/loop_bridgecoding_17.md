# Loop bridgecoding_17: universal lazy coding progAll exact on all Circ (B1-lazy via construction)

DECIDES: whether the structural-recursion coding `progAll`
(const/input/leaf by constants and query, not/and/or by the
prog kit, oracleOf by query-after-subcoding, iteC by
`lazySelCode` over recursive subcodings) is lazy-exact at
sufficient fuel for every circuit, by induction on Circ;
where the induction could break (cond double-counting,
unchosen-branch evaluation, nested iteC) is tested by
carrying the list-level invariant.
HOURS: one universal-coding pass.
PRIOR CASE: loop_bridgecoding_16 (1ee562cb: decidable
circuit redundancy, XOR family, k-way exotic coding),
loop_15, loop_14 (lazySelCode list-exact under subcode list
hypotheses), loop_13, loop_11 (evalT, lazySelCode_exact),
loop_12 (choiceCode stops), loop_03/04 (progL fragment,
leakZeroAt pointwise iff).
ANALOGUE: syntax-directed compilation with a list-faithful
invariant at every node.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
This is B1-lazy at the level of the Circ/OCode shadow model
(exactness of a concrete coding), not a complexity claim.
DIAL-OR-ZOOM (recorded): structural (coding construction
stratum) => ZOOM traced-evaluation stratum, not dial.
STOC: not attempted (provenance unchanged from loop_06).

QUESTION (effect terms): loop_03/04's `progL` is exact only
on the leakZeroAt fragment because prec-headed dispatch
pays the else branch. Replacing prec dispatch by loop_11's
`choiceCode` (chained prec conditionals inside pickCode/
yChoiceCode, condition evaluated once into the stop input,
chosen subcode only at input 0), does structural recursion
close for all Circ, at both count level and list level?

DOMAIN CENSUS (actors: `progAll acode` recursion over the
nine Circ constructors; `lazySelCode` at iteC nodes with
recursive subcodings; prog kit (notProg/andProg/orProg) for
not/and/or; query-after-subcoding for oracleOf; currency:
traced lists (`traceC`), lazy counts, exists-fuel exactness):

- iteC node: cond queries counted once (in cc), chosen
  branch only (choiceCode), unchosen branch contributes
  empty trace and zero queries at the stop input.
- and/or nodes: both branches evaluated eagerly in lazy
  semantics too, pair traces append in order.
- oracleOf node: subcode bit feeds one query; trace appends
  the bit index, matching `traceC` definitionally up to
  the bit equality.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 6 :32: `progL` (loop_03) is improved, not
replaced: same prog kit and leaf shapes, dispatch improved
from prec-headed to choiceCode-headed, and the leak fragment
closes. Fig 8 :40-42: the induction closing in all nine
cases is the "already in the closure" outcome; no outside
atom was needed. Fig 5 :65-66: `progAll` bound as an ordinary
term (structural recursion) and refuted-or-proved node by
node; the sought invariant was list-exactness, which is
also the invariant that propagates.

## RESULT: progAll exact on all Circ (kernel)

Section 41 (new):

- `progAll (acode) : Circ -> OCode` (definition):
  constF -> constNat 0; constT -> constNat 1;
  input i -> constNat (assign acode i bit);
  oracleLeaf k -> query after constNat k;
  notC c -> notProg after subcoding;
  andC / orC -> andProg / orProg after pairing subcodings;
  oracleOf c -> query after subcoding;
  iteC cond x y -> `lazySelCode` over the three recursive
  subcodings.
- `traceListEqAt_of_listExactAt`: list-exactness at some
  fuel implies `TraceListEqAt` (all fueled triples carry
  `traceC`, by evalT mono + uniqueness). This is the glue
  the iteC case needs from loop_14.
- `progAll_listExactAt` (UNIVERSAL THEOREM): for all
  acode, O, and every circuit c,
  `ListExactAt (progAll acode c) O acode c`.
  Proof by induction on Circ carrying the list invariant:
  leaves by constNat/query triples (F=2 leaves, F=k+2
  oracleLeaf); notC by notProg triple + comp assembly
  (bit complement by cases on the subcode bit);
  andC/orC by pair assembly + andProg/orProg triples
  (counts add, traces append, bit identities by cases);
  oracleOf by query-at-bit assembly (value/count/trace
  match `evalC`/`traceC` oracleOf shapes via the subcode
  bit equality); iteC by loop_14
  `lazySelCode_listExactAt` applied to the three IHs
  (count exactness via `listExactAt_imp_exactAt`,
  list faithfulness via the glue lemma). Fuel bound:
  exists-F form throughout (ListExactAt is an existential
  over F and payload): composite nodes use
  F = max(subcode fuels, prog-kit guard) with guard 3 for
  notProg/query inputs and 25 for and/orProg pair inputs;
  iteC fuel is the loop_14 lazySel assembly fuel over the
  three subcode fuels. No hidden per-node blowup beyond
  these maxima is claimed beyond the existential form.
  Note where it could have broken, and did not: cond
  queries are counted exactly once (cc evaluated at input
  0 feeding choiceCode's stop input; the loop_03 prec leak
  is absent because choiceCode dispatches by Y-choice and
  pickCode without evaluating the unchosen subcode);
  nested iteC in cond position is handled by the same IH
  (its trace is `traceC cond`, paid once inside cc);
  oracleOf's query input is the subcode bit (<= 1 < F),
  so no fuel guard failure.
- `progAll_exactAt` (COUNT COROLLARY): for all acode, O, c,
  `ExactAt (progAll acode c) O acode c` (exists F with the
  lazy bit and lazy count). This is the B1-lazy direction
  via construction at the shadow-model level: a single
  oracle-independent structural coding (modulo acode for
  input bits) is lazy-exact on every circuit, with the
  list-level strengthening above. Contrast loops_03/04:
  `progL` (prec-headed) needs leakZeroAt; `progAll`
  (choice-headed) needs nothing. No fragment restriction
  remains for this coding in the model; the remaining B1
  content (upstream bridge instantiation, complexity
  accounting) is outside this room and not claimed here.

## VERDICT

- Task: PROVED, not refuted. `progAll` is list-exact (hence
  lazy-count-exact) on all Circ, all oracles, all acodes
  (kernel, induction closes in all nine constructors; the
  iteC case is exactly loop_11/14 lazy dispatch over the
  recursive IHs). No counterexample fragment is needed:
  the largest fragment is everything, because the dispatch
  shape (choiceCode) evaluates the condition once and runs
  only the chosen subcode.
- B1-lazy status in this room: discharged by construction
  (`progAll_exactAt`), superseding the progL pointwise
  fragment (loop_04) for the coding-existence direction.
  `progL` remains the prec-headed coding with its
  leakZeroAt iff; it is not used by progAll.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized builds, no concurrent lean at build time):
EXIT=0; #print axioms appended for all new theorems
(section 41): standard trio [propext, Classical.choice,
Quot.sound] or subsets; 0 sorryAx. Sister files read only.

Closures searched: all nine Circ constructors under the
list invariant (const/input/query triples at explicit
small fuels; notProg/andProg/orProg triples via
evalT_of_some + spec length 0, assembled by section 33
comp/pair assembly at max-of-subfuels-plus-guard fuels;
oracleOf query-at-bit with bit equality rewriting;
iteC via loop_14 lazySel assembly over IHs converted by
list-to-count and the mono/unique glue lemma). Not closed:
a closed-form (non-existential) fuel bound function for
progAll (existential F per circuit proved; the recursive
max-plus-guard formula is in the proof but not packaged
as a separate fuelOf theorem); tmCost accounting for
progAll against any upstream bridge (loop_03 progL tmCost
results do not transfer automatically); progAll inverse
(encodedecode) properties (coding is shown exact, not
injective/surjective; cf. loop_03 encodeProg results for
progL); behavior under rfind'-style Circ extensions (Circ
here has no rfind constructor; rfind' appears only inside
codes, cf. twoStageRfSel rows).
