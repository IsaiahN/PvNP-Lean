# Loop bridgecoding_06: arbitrary-step prec obstruction, rfind-headed selector construction + boundary, STOC retry

DECIDES: (1) whether prec selectors with arbitrary base-reusing
step codes can be lazy-exact at iteC (loop_05 left this class open);
(2) rfind'-headed selectors: exactness characterization or
obstruction; (3) STOC 2026 primary-text reachability, third cycle.
HOURS: one obstruction/construction pass plus one fetch cycle.
PRIOR CASE: loop_bridgecoding_05 (361cbb31 line: traced-prefix
obstruction for precSelCode (step ignores base result) and
eagerSelCode classes; prec-family leak decidable characterization),
loop_bridgecoding_04 (leakQ characterization), loop_03 (progL).
ANALOGUE: prec semantics (base evaluated in both arms, recursion
at fuel-1); rfind' semantics (rounds at pair a m, m+1, ..., stop
when predicate returns 0, result is the stop index).
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
All-codings obstruction NOT claimed; classes are stated exactly.

QUESTION (effect terms): loop_05 obstructed prec selectors whose
step re-runs the then-subcode ignoring the base result. If the
step may reuse the base result, can it offset the doubled
else-branch count and achieve lazy exactness? And can a
search-based (rfind'-headed) selector be lazy-exact where prec
selectors cannot?

DOMAIN CENSUS (actors: precSelGenCode cc yc cg (arbitrary step
cg), ExactAt pointwise exactness, queries_zero_independent,
rfindSelLeaf two-stage selector (query-free rfind index stage +
query-remap stage), rfCode/fIdxCode query-free combinators;
currency: queries at sufficient fuel, pointwise in (O, acode)):

- Loop_05 section 14 factorization lemmas (`OEvalnQ_comp_inv`,
  `OEvalnQ_pair_inv`, `OEvalnQ_prec_zero_inv`,
  `OEvalnQ_prec_one_inv`) reused verbatim for the factorization.
- Loop_04 `leakQ`/`lazyQ` accounting and loop_05 `traceC`
  infrastructure are the semantic backdrop; the new results are
  counting/dependence statements about OCode evaluations, proved
  by factorization, not by trace lists.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42 separates the two Task 1 outcomes:
for arbitrary-step prec selectors the doubled else count is
underivable to remove (the base evaluation is paid on the then
path whatever the step does with its result; proved by
factorization), while the rfind leaf construction shows the
rfind shape was merely unreachable-at-budget in the prec search
space (a different instrument, index-then-remap, returns exact
counts). Fig 5 :65-66: `precSelGenCode` and `rfindSelLeaf` are
bound as ordinary terms with their hypotheses stated, so the
credits/refusals are kernel theorems. Fig 6 :32: rfindSelLeaf is
the improved instrument over progL for leaf branches.

## TASK 1 RESULT: arbitrary-step prec selectors obstructed (kernel)

Section 16 (new):

- `precSelGenCode cc yc cg := .comp (.prec yc cg) (.pair .zero cc)`
  with ARBITRARY step `cg` (base result available in its input
  `pair 0 (pair 0 i)`), arbitrary cond code `cc`, else base `yc`.
- `precSelGen_factor_then`: on the then path, at sufficient fuel,
  total queries factor as `qcond + 2*qElse + qz`, where `qz` is
  the step evaluation's query count at the base-result input.
  Base reuse is fully general in `cg`; the equation is unchanged:
  the step cannot refund the two base evaluations (direct +
  recursion), it can only spend `qz >= 0` more.
- `precSelGen_exact_imp`: pointwise ExactAt of cond code, else
  code, and selector at the iteC node implies
  `cond = false` or `2*qElse <= qThen`.
- `precSelGen_exact_imp_strong` (two-oracle): exactness at two
  oracles agreeing on cond/else data (same cond value/counts,
  same else value/counts) with cond true at both but different
  then values forces `2*qElse + 1 <= qThen`. The `+1` is the
  step's genuine dependence query: new lemma
  `queries_zero_independent` (a zero-query evaluation of any code
  at any fuel is oracle-independent; proved by fuel/code
  induction over all OCode constructors including prec/rfind
  recursion), contraposed on the flipped then-index.
- Corollaries: `precSelGen_not_exactAt_leakCirc` (any step,
  any exact subcodes: 2*1 <= 1 false) and
  `precSelGen_not_exactAt_dupLeaf` (then-branch
  `andC (oracleLeaf 1) (oracleLeaf 1)`: counting permits
  `2*1 <= 2` but dependence needs `2*1+1 <= 2`, false; two-oracle
  form with the index-1 flip).

Boundary, stated exactly: exactness in this class is not ruled
out when `cond = false` at the oracle, or when
`2*qElse + 1 <= qThen` with a step that shortcuts the then-value
computation (e.g. repeated-index then-branches reusing one
query); no such general construction is formalized. The
obstruction covers every prec-headed selector with flag fed as
`pair 0 cv` and else code as prec base, arbitrary step.

## TASK 2 RESULT: rfind-headed selectors (construction + boundary)

Section 17 (new):

- `OEvalnQ_rfind_first` (kernel factorization): a successful
  rfind' evaluation at `pair a m` factors through its first
  predicate evaluation at `(a, m)`; if that returns 0 the search
  stops with result `(m, qx)`.
- Exact construction for leaf branches (`rfindSelLeaf_exactAt`,
  kernel): cond and both branches oracle leaves
  (`iteC (oracleLeaf c0) (oracleLeaf c1) (oracleLeaf c2)`, any
  indices, any oracle/assignment). Two stages:
  (i) query-free rfind stage: predicate `rfCode = .prec idCode
  .zero` at `pair cv 0` returns stop index `cv` (round 0 stops
  iff cv = 0; round 1 stops for cv = 1), zero queries
  (`rfind_rfCode_eval`); (ii) query-remap stage
  `.comp .query (fIdxCode c1 c2)`: query-free prec remap of the
  index to the branch leaf index, then one `.query`. Total
  queries 2 = lazy count, value exact. This refutes any blanket
  claim that rfind-headed selectors always leak: the leak in
  prec selectors comes from evaluating branch *programs*; here
  branch values are single queries remapped query-freely.
- General branches (boundary, not a theorem): with arbitrary
  branch circuits, stage (ii) must run the selected branch
  program conditional on the index. If that stage is prec-headed,
  section 16 applies to it verbatim (index in place of cond flag).
  If it is rfind-headed again, the stop index must encode
  (branch, value) and the predicate table must spend the chosen
  branch's queries only on its own rounds; the predicate's
  internal conditional then faces the same base-evaluation leak
  one level down. A general impossibility for arbitrary
  two-stage selectors is NOT claimed: the leaf construction
  shows the shape class is not uniformly obstructed, and the
  remaining open question is exactly a stage-2 conditional
  (prec/rfind/nested) with branch-program evaluation.

## TASK 3 RESULT: STOC 2026 retry, third cycle (still blocked; abstract corroborated)

Opened in-room at loop_06, verbatim outcomes:

- ACM PDF `https://dl.acm.org/doi/pdf/10.1145/3798129.3800802`:
  fetch failed again ("Unable to fetch"). Same for the DOI landing
  attempts in loops 01-02.
- ECCC `https://eccc.weizmann.ac.il/report/2026/039/`: direct fetch
  again returns only the maintenance page: "Our website is
  temporarily unavailable" / "We are in the process of updating our
  web servers. This can take several hours."
- Author slides `https://wyc908.github.io/CTW26-slides.pdf`:
  fetch failed ("Unable to fetch"); search snippets of the slides
  were visible (secondary) but no opened text is claimed from them.
- Semantic Scholar API
  `https://api.semanticscholar.org/graph/v1/paper/DOI:10.1145/3798129.3800802?fields=title,abstract,openAccessPdf,externalIds`:
  OPENED. Returned paperId 58e910342a5bc7d58379c024d13dc3920e86d8d2,
  title "Superquadratic Lower Bounds for Depth-2 Linear Threshold
  Circuits", authors Li-Jie Chen, A. Tal, Yichuan Wang, and abstract
  (quoted): "In this work, we prove that there is a function
  f ∈ ENP that requires n2.5−ε-size THR ∘ THR circuits for any
  ε > 0. We obtain our new results by designing a new
  2n − nΩ(ε)-time algorithm for estimating the acceptance
  probability of an XOR of two n2.5−ε-size THR ∘ THR circuits, and
  apply Williams' algorithmic method to obtain the desired lower
  bound." (The API encoding renders exponents flattenedly; the
  mathematical content is as in the user-supplied Theorem 1.1 shape
  and a 2^{n-n^{Ω(ε)}} algorithm, here for XOR acceptance
  estimation, i.e. the CAPP-style input of Theorem 1.2.)
- Web search (secondary) likewise confirms identity: STOC 2026,
  pp. 874-885, TR26-039 dated 14/15 March 2026, ECCC abstract with
  the same n^{2.5-ε} / 2^{n-n^{Ω(ε)}} statements.

Provenance update (recorded, not upgraded in kind): Theorem 1.1
(E^NP, no n^{2.5-ε} THR∘THR, same SYM∘THR per user text) and
Theorem 1.2 (CAPP algorithm) remain USER-SUPPLIED-VERBATIM as the
source of the verbatim statements, now CORROBORATED at abstract
level by the opened Semantic Scholar API record (and search-result
abstracts). The primary theorem text (ACM PDF / ECCC full text,
STOC pp. 874-885) was still not opened in-room at loop_06, so the
statements are not marked VERIFIED and the Lean skeleton fields
(`Stoc2026Thm11Hyp` with named `inENP` field, `Stoc2026Thm12Hyp`)
remain CONDITIONAL-EXTERNAL exactly as before. The section 6
header in BridgeCodingShadow.lean was updated at this loop to
record the Semantic Scholar opening and the continued blockage.
No lower-bound claim is made in this file.

## VERDICT

- Task 1: obstruction persists for arbitrary-step prec selectors
  (kernel): pointwise `cond=false ∨ 2*qElse ≤ qThen`; two-oracle
  `2*qElse + 1 ≤ qThen` under flipped then-value; corollaries at
  leakCirc (counting) and dupLeaf (dependence). Base-result reuse
  cannot offset the doubled base count. Slack-regime constructions
  not formalized.
- Task 2: rfind-headed selectors are NOT uniformly obstructed:
  exact lazy coding for leaf cond/branches
  (`rfindSelLeaf_exactAt`, kernel), first-round factorization
  (`OEvalnQ_rfind_first`). General-branch two-stage obstruction
  reduces to the stage-2 conditional (prec-headed stage2 covered
  by Task 1); all-shapes impossibility not claimed.
- Task 3: STOC 2026 primary text still blocked in-room (ACM/ECCC/
  slides fetches failed, verbatim above); Semantic Scholar API
  abstract opened and corroborates the shapes at abstract level.
  Provenance: user-supplied verbatim + abstract corroboration;
  not upgraded to verified theorem text.
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized: no concurrent lean/lake at build time): EXIT=0;
#print axioms appended for all new theorems (sections 16-17):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: arbitrary-step prec factorization + counting +
dependence (`queries_zero_independent` over all constructors);
two-oracle adversary at leakCirc and dupLeaf witnesses; rfind
first-round factorization; query-free rfind index stage +
query-remap stage for leaf branches (exact); STOC fetch cycle
(ACM pdf, ECCC page, author slides, Semantic Scholar API, search).
Not closed: general two-stage/arbitrary-coding lazy obstruction
(traced prefix invariant for arbitrary stage-2 conditionals);
slack-regime prec constructions with shortcut steps; STOC primary
theorem text (hosts blocked at loops 01-02 and 06).
