# Loop bridgecoding_12: arbitrary choice-of-two codings — traced characterization + flip-oracle obstruction

DECIDES: for arbitrary oracle-independent coding functions
`Coding : Circ → OCode` (only value preservation at sufficient
fuel assumed, point-wise via `ExactAt` hypotheses), the exact
traced-queries characterization of lazy exactness at iteC
nodes, the obstruction it implies for codings whose traced
queries depend on unchosen-branch answers, and verification
that the banked constructions (lazySelCode/choiceCode,
rfindSelLeaf, routedGen2, twoStage choice) satisfy it.
HOURS: one characterization + obstruction pass.
PRIOR CASE: loop_bridgecoding_11 (8233040c: evalT traced
evaluator, exactAt_iff_codeTrace, exactAt_of_agree_codeTrace,
indexSelCode, Stage2Vanish counterexample), loop_10
(twoStageRfSel_rfCode_iff, routedGen2), loop_09 (choiceCode),
loop_06 (rfindSelLeaf, queries_zero_independent), loop_05
(traceC, factorization).
ANALOGUE: adversary/flip-oracle argument (single-index flip
outside the lazy trace); queries_zero_independence.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (recorded): remaining classes structural => ZOOM
traced-prefix stratum (this loop). STOC: not re-attempted
(main session cycle 7 failed; unchanged provenance).

QUESTION (effect terms): loop_11 gave the traced
characterization for `Nat → Circ → OCode` codings in count
form. restate for `Coding : Circ → OCode` and extract the
obstruction: what does exactness forbid about dependence of
the coded evaluation on unchosen-branch oracle answers?
And do all banked exact constructions satisfy the
characterization (i.e. is it the common invariant)?

DOMAIN CENSUS (actors: `Coding : Circ → OCode` arbitrary;
coded traced queries = evalT trace list of `Coding c` at
input 0; `flipAt O j`; `CodeDependsOnFlip`; banked selectors
lazySelCode/choiceCode/rfindSelLeaf/routedSelCode2/
twoStageRfSel-choice; currency: traced lists, query counts
at sufficient fuel, pointwise ExactAt):

- "Traced queries equal lazy trace queries exactly" is
  formalized in count form (loop_11): value bit + trace
  length equal lazy count. List equality is strictly
  stronger (reordered/redundant traces of equal length are
  the named remaining shape; cf. loop_11 coincidence family)
  and is NOT claimed.
- Dependence (flip form): flipping a single index `j`
  changes the coded value/count pair at the same fuel.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42: unchosen dependence at an exact
point is underivable (flip argument proves both-oracle
exactness cannot coexist with it), while redundant traced
visits without dependence are the budget/coincidence shape,
not an obstruction. Fig 5 :65-66: `CodeDependsOnFlip` makes
"traced queries depend on unchosen answers" an ordinary
refusable term. Fig 6 :32: the characterization improves the
loop_11 instrument into an obstruction plus a checklist the
banked selectors pass.

## TASK 1 RESULT: characterization + flip obstruction (kernel)

Section 29 (new):

- `exactAt_iff_codeTrace_circ`: for `Coding : Circ → OCode`,
  exactness at `(O, acode, c)` iff coded traced eval returns
  the value bit with trace length the lazy count (loop_11
  replayed at fixed `acode`).
- `exactAtInput_iff_codeTrace`: input-general form (stage-2
  stop inputs).
- `flipAt`, `CodeDependsOnFlip` (definitions).
- `not_dependsOnFlip_of_exact` (OBSTRUCTION): if `j` is
  outside the node's lazy trace (`traceC` of the iteC), the
  flip leaves `evalC` unchanged; exactness at both oracles
  then forces identical value/count ⇒ no flip-dependence on
  `j`. Hypotheses exactly: `ExactAt` at `O` and at
  `flipAt O j`, `j ∉ traceC`.
- `dependsOnFlip_imp_pos_queries`: flip-dependence spends
  ≥ 1 query (queries_zero_independent contrapositive).
- `exact_imp_unchosen_not_depend` /
  `exact_imp_unchosenElse_not_depend` (corollaries, coding
  exact at every oracle): on the then path (resp. else path)
  no index outside the node's lazy trace — in particular no
  purely-unchosen traced index — is flip-depended on.
  Exactness forces unchosen traced queries to vanish in
  dependence form.

## TASK 1b RESULT: constructions satisfy it (kernel corollaries)

Section 30 (new, citations only, no reproof):

- `lazySelCode_codeTrace` (loop_09 `lazySelCode_exact`).
- `choiceCode_codeTrace_at_stop1/0` (loop_09
  `choiceCode_eval1/0` via input characterization).
- `rfindSelLeaf_codeTrace` (loop_06 `rfindSelLeaf_exactAt`).
- `routedSelCode2_codeTrace` (loop_10
  `routedGen2_exact_iff_at` under `RoutedArmExactGen2`).
- `twoStageRfSel_choice_codeTrace` (loop_10
  `twoStageRfSel_choice_exact`).

Each is `exactAt_iff_codeTrace.mp` (resp. input form) applied
to the banked exactness theorem: all banked selector classes
satisfy the common traced characterization — the invariant
is exactly what they have in common, and the flip obstruction
is the form in which it bites arbitrary codings.

## VERDICT

- Characterization theorem (count form, hypotheses stated):
  `exactAt_iff_codeTrace_circ` for arbitrary
  `Coding : Circ → OCode`; list-equality not claimed, named
  remaining shape (reordered/redundant equal-length traces).
- Obstruction corollary: exactness at `O` and at a flip
  outside `traceC` forbids flip-dependence on that index
  (`not_dependsOnFlip_of_exact`); globally-exact codings
  never depend on purely-unchosen traced indices
  (both paths). Dependence ⇒ ≥1 query.
- Construction side: all banked selectors verified against
  the characterization as corollaries (section 30).
- No P=NP/P!=NP claim; no circuit lower bound. STOC not
  re-attempted (cycle 7 by main session failed; provenance
  unchanged: USER-SUPPLIED-VERBATIM + abstract corroboration).

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 29-30):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: characterization replay for Circ→OCode
codings + input-general form; flipAt agreement off-trace;
dependence definition (same-fuel pair change); obstruction
both-oracle exactness + evalC invariance + fuel alignment;
pos-queries contrapositive; unchosen corollaries both paths
(cond value hypotheses as stated, index-outside-trace the
operative hypothesis); construction corollaries via banked
theorems (constant-function code instantiations). Not closed:
list equality of coded trace vs traceC (strictly stronger;
equal-length reordered/redundant traces remain possible in
principle, family cf. loop_11); dependence beyond single-index
flips (multi-index adversary sets — same proof shape with
agreement on complements, not formalized); global iteration
of dispatch codings over full circuit recursion.
