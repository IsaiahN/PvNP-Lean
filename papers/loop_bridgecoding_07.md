# Loop bridgecoding_07: arbitrary-step prec obstruction, two-stage rfind characterization, conditional execution + routing counterexample

DECIDES: (1) whether prec selectors with arbitrary base-reusing
step codes can be lazy-exact at iteC; (2) two-stage rfind-headed
selectors with arbitrary stage-2 code: exactness characterization
and prec-headed stage-2 obstruction; (3) conditional execution of
one program by flag, and the status of the naive traced-prefix
input-conditional lemma.
HOURS: one characterization/obstruction pass.
PRIOR CASE: loop_bridgecoding_06 (361cbb31 line: precSelGen
counting obstruction with step ignoring base result via
`comp xc zero`; rfindSelLeaf exact for leaf branches;
OEvalnQ_rfind_first), loop_05 (factorization inv lemmas,
precSelCode/eagerSelCode classes), loop_04 (leakQ).
ANALOGUE: prec semantics (base evaluated in both arms, recursion
at fuel-1, step receives base result in its input); rfind'
semantics (rounds, stop index returned).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
All-codings obstruction NOT claimed; classes stated exactly.

QUESTION (effect terms): loop_06 obstructed prec selectors whose
step re-runs the then-subcode ignoring the base result. If the
step may reuse the base result (recursive value), can it refund
the doubled else-branch count? And for two-stage rfind selectors
with arbitrary stage-2 code, when is lazy exactness possible?
Finally: is there a general traced-prefix/input-conditional leak
lemma for arbitrary codes?

DOMAIN CENSUS (actors: precSelGenCode cc yc cg (arbitrary step),
twoStageRfSel cc rf S (arbitrary stage-2), precStage2 (.prec byc
bcg as stage 2), condExecCode (flag-conditional execution of one
program), routeP routing counterexample; currency: queries at
sufficient fuel, pointwise ExactAt/ExactAtInput):

- prec semantics at `pair a 1`: base cf(a) paid, recursion
  prec(pair a 0) paid (again cf(a) at fuel-1), step cg at
  `pair a (pair 0 i)` paid, i = recursion result value. Loop_05
  inv lemmas factor successful evaluations accordingly.
- rfind' semantics: rounds at `pair a m, m+1, ...`, stop when
  predicate returns 0; result is the stop index
  (`OEvalnQ_rfind_first`, loop_06).

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42 is the split: for prec-headed
selectors (any step) the doubled base count is
underivable-to-remove (factorization proves it paid on the then
path whatever the step does with the base result); for rfind
index stages it was unreachable-at-budget in the prec search
space and is constructible (loop_06 leaf case; section 18 iff).
Fig 5 :65-66: `precSelGenCode`, `twoStageRfSel`, `condExecCode`
are the bound ordinary terms; hypotheses are in the theorem
statements. Fig 6 :32: routeP is the improved instrument for
conditional execution (one program), where precSel could only
choose between two programs with one as base.

## TASK 1 RESULT: arbitrary-step prec obstruction persists (kernel)

Section 18 (new), reusing loop_05 inv lemmas:

- `queries_zero_independent` (new kernel lemma, all OCode
  constructors by fuel/code induction): a zero-query successful
  evaluation is oracle-independent. Contrapositive: a result
  that flips under a single-index oracle flip spends a query.
- `precSelGen_factor_then`: on the then path, total queries
  factor as `qcond + 2*qElse + qz`, with the step evaluation
  (arbitrary cg, base result in its input) isolated and counted
  `qz >= 0`. Base reuse changes only what cg computes from the
  base result, never the two base payments.
- `precSelGen_exact_imp`: pointwise exactness forces
  `cond = false` or `2*qElse <= qThen`.
- `precSelGen_exact_imp_strong`: two-oracle form (exact at two
  oracles agreeing on cond/else data, cond true at both, then
  values differ) forces `2*qElse + 1 <= qThen`: the step spends
  a genuine query on the flipped index.
- Corollaries: `precSelGen_not_exactAt_leakCirc` (counting) and
  `precSelGen_not_exactAt_dupLeaf` (dependence; the
  counting-permitted case `qThen = 2, qElse = 1` still
  obstructed).

Boundary: not ruled out is the slack regime
`qThen >= 2*qElse + 1` with a shortcutting step (step computes
then-value with fewer queries than the then subcode, e.g.
repeated-index then-branches). No general construction there is
formalized; the proved boundary is exactly the two stated
necessary conditions.

## TASK 1b RESULT: two-stage rfind characterization + prec stage-2 (kernel)

- `twoStageRfSel_exact_iff_at`: with cc cond-exact and the rfind
  stage returning `(condbit, 0)` query-free at sufficient fuel,
  the two-stage selector is lazy-exact at the iteC node iff
  stage 2 is exact at input `condbit` for the chosen branch
  (`ExactAtInput S condbit O acode chosen`). Both directions by
  factorization (comp/pair inv lemmas + monotonicity).
- `twoStageRfSel_exact_both`: if cond attains both values
  (false at O₀, true at O₁), exactness upgrades to S@0 exact for
  y at O₀ and S@1 exact for x at O₁.
- `precStage2_exact_imp` / `precStage2_exact_imp_strong`: if
  stage 2 is prec-headed (`.prec byc bcg`, input = stop index),
  section 16 counting/dependence applies at stage 2 verbatim
  (index in place of cond flag; byc exact at input 0 at the
  relevant oracles is the else-exactness input):
  `2*qElse <= qThen` pointwise, `2*qElse + 1 <= qThen`
  two-oracle. Hypotheses stated in the theorems.

So general-branch two-stage exactness is exactly as hard as
stage-2 conditional exactness: prec-headed stage 2 is obstructed
(above), query-remap stage 2 works iff branch values are
single-query computable from the index (leaf case, loop_06),
and arbitrary stage 2 is characterized by the iff.

## TASK 2 RESULT: conditional execution possible; naive traced lemma false (kernel)

Section 19 (new):

- `condExecCode P flag = .comp (.prec .zero (.comp P .zero))
  (.pair .zero flag)`: prec with QUERY-FREE base. Kernel:
  `condExec_eval_true` (flag = 1: total queries = flag queries +
  P queries at input 0, value = P's value) and
  `condExec_eval_false` (flag = 0: result (0, flag queries),
  P never runs). Conditional execution of ONE arbitrary program
  by a flag is therefore possible exact — the prec leak in progL
  came from using the else program AS the prec base, not from
  prec itself.
- Choice between TWO costly programs by flag is the prec-headed
  stage-2 obstruction above (one program must occupy the base
  arm and is paid on both paths, or the zero arm returns junk).
- `condRoute_counterexample` (kernel): `routeP` (query-free
  routing code into a prec with query-free base) spends exactly
  one query at input `pair 0 0` with result depending on oracle
  index 2, and ZERO queries at input `pair 1 0`. Hence the naive
  input-conditional leak lemma ("dependence at input x1 forces
  a query at a different input x2") is FALSE for arbitrary
  codes: routing through a query-free prec selector redirects
  execution by input value without paying the program. A general
  traced-prefix obstruction for arbitrary codings would need
  per-index traced counts through routing/prec factorization,
  not the naive form; it remains open, narrowed to choice-of-two
  conditionals (prec-headed stage 2 proved obstructed).

## VERDICT

- Task 1: arbitrary-step prec selectors obstructed (kernel):
  base reuse cannot refund the doubled base count; necessary
  conditions `2*qElse <= qThen` (pointwise) and
  `2*qElse + 1 <= qThen` (two-oracle). Slack-regime shortcut
  constructions not formalized.
- Task 1b: two-stage rfind selectors characterized by the iff
  (`twoStageRfSel_exact_iff_at`); prec-headed stage 2 obstructed
  (`precStage2_exact_imp`, `_strong`); leaf stage 2 exact
  (loop_06).
- Task 2: conditional execution of one program exact
  (`condExec_eval_true/false`); naive traced input-conditional
  lemma refuted (`condRoute_counterexample`); general
  choice-of-two obstruction for arbitrary stage-2 shapes remains
  open beyond the prec-headed class.
- No P=NP/P!=NP claim; no circuit lower bound. STOC 2026 status
  unchanged from loop_06 (user-supplied verbatim + abstract
  corroboration; primary text still blocked; not re-attempted
  this loop beyond loop_06 record).

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 18-19):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: arbitrary-step prec factorization + counting +
dependence (queries_zero_independent over all constructors);
two-oracle adversaries at leakCirc/dupLeaf witnesses; two-stage
iff by factorization both directions; prec stage-2 counting and
dependence; conditional execution by flag (prec query-free base);
routing counterexample to the naive input-conditional lemma.
Not closed: traced-prefix obstruction for arbitrary choice-of-two
stage-2 conditionals beyond prec-headed shape; slack-regime
shortcut prec constructions; computable OCode-valued B0 coding
(loop_04 closures stand).
