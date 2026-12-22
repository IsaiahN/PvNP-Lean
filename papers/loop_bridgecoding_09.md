# Loop bridgecoding_09: traced-prefix invariant for arbitrary codings (exotic exact selector) + routed generalization to arbitrary prec level

DECIDES: (1) general traced-prefix invariant for arbitrary
coding functions (oracle-independent, value-preserving at
sufficient fuel, no compositionality): what exactness forces,
and whether it forces the progL leakZeroAt condition;
(2) routed codings with the loop_08 hypothesis `m' k <= 1`
dropped: exactness condition at arbitrary prec level `m'`.
HOURS: one invariant + one generalization pass.
PRIOR CASE: loop_bridgecoding_08 (806d082b: routedSel_exact_iff_at,
routedSel_route_independent, twoStageFull_exact_iff_leakZeroAt),
loop_07 (condExec one-program, condRoute_counterexample),
loop_06 (rfindSelLeaf, queries_zero_independent), loop_05
(traceC/HasLazyTrace, factorization inv lemmas), loop_04
(leakQ/leakZeroAt for progL).
ANALOGUE: prec semantics iteration (OEvalnQ prec clause);
condExec query-free-base trick (loop_07) chained twice.
LIMIT: no P=NP claim, no P!=NP claim, no circuit lower bound.
DIAL-OR-ZOOM (loop_07 context): remaining classes structural
=> ZOOM to traced-prefix/routed stratum (this loop).

QUESTION (effect terms): loop_08 left two gaps: (a) is there a
general traced-prefix obstruction for arbitrary choice-of-two
codings beyond prec/eager/routed classes, or an exotic exact
coding refuting the leak implication? (b) routed exactness was
only characterized for route levels `m' k <= 1`; what is the
condition at `m' >= 2`, and counted how? Close both with kernel
theorems.

DOMAIN CENSUS (actors: arbitrary coding functions
`code : Nat -> Circ -> OCode` with `CodingValuePreserving` /
`HasLazyTrace` / pointwise `ExactAt` hypotheses stated exactly;
`yChoiceCode Y`, `pickCode X`, `choiceCode X Y`, `lazySelCode cc
X Y`; `PrecChain B0 B1 O a m z q` and `RoutedArmExactGen`;
currency: queries at sufficient fuel, pointwise ExactAt):

- Traced-prefix property for arbitrary codings: `HasLazyTrace`
  (loop_05) for the coding function, plus value-preservation
  `CodingValuePreserving` (some fuel gives the evalC value bit).
  No compositionality: the code at `iteC cond x y` need not be
  built from codes of the parts. Result below: the invariance
  part (agreement on cond trace + chosen trace preserves the
  exact evaluation) is general and proved; the leak implication
  (exactness forces `leakZeroAt`) is FALSE in general.
- Exotic selector: `choiceCode X Y` at input 1 runs `X@0` only,
  at input 0 runs `Y@0` only, by chaining two prec conditionals
  with query-free bases (loop_07 condExec mechanism): first
  `yChoiceCode` runs Y iff input 0 (flag `1 - inp` via
  query-free `notProg`), then `pickCode` returns the Y-result
  at flag 0 and runs X at flag 1 (identity base, zero-reset
  step). `lazySelCode cc X Y` feeds the cond code output in.
- Prec-chain: length-`m` traced decomposition of
  `.prec B0 B1` at `pair a m` (direct base + recursion + step,
  counts add); `RoutedArmExactGen` routes each cond value to
  its chain length `m' cv` with the chosen branch's lazy count.

## TETHER (primary, verbatim, before verdicts)

- Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
- Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 5 :65-66 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. Then the preference is refusable by the same test as everything else. Committing a prediction before a run is this, already working."

Use, per line: Fig 8 :40-42: the progL leak was
unreachable-at-budget (wrong instrument in the closure), not
underivable for arbitrary codings: the exotic selector shows
the term was in the closure once two query-free-base prec
conditionals are chained. Fig 5 :65-66: `PrecChain` and
`RoutedArmExactGen` are the sought shapes bound as ordinary
terms; the level-`m'` counting equation is refusable per level.
Fig 6 :32: `choiceCode` improves the one-program `condExec`
instrument into a two-program lazy choice; `PrecChain` improves
the level-1 routed instrument to arbitrary levels.

## TASK 1 RESULT: general invariant + exotic refutation (kernel)

Section 22 (new):

- `traceC_iteC_split`: `traceC (iteC cond x y) = traceC cond
  ++ traceC chosen` (definitional).
- `HasLazyTrace_exactAt_iteC`: for an arbitrary coding function
  with `HasLazyTrace`, an exact evaluation at the `iteC` node
  is preserved under any oracle agreeing on the traced indices
  (cond trace + chosen trace); the exact count then splits as
  cond-traced + chosen-traced. This is the general traced-prefix
  invariant; no unchosen-branch agreement is needed.
- `choiceCode_eval0/1` + `yChoiceCode_eval0/1` +
  `pickCode_eval_pair0/1` (kernel): the two-program lazy choice
  runs exactly the selected subcode at input 0 with exactly its
  query count, the other subcode never evaluated.
- `lazySelCode_exact` (kernel): `lazySelCode cc X Y` is
  lazy-exact at the `iteC` node whenever `cc`, `X`, `Y` are
  exact at the same point. NO leak condition on either branch.
- `lazySel_exact_not_imp_leakZeroAt` (kernel counterexample):
  leaf cond/branches under the all-true oracle with `progL`
  leaf subcodes: the exotic selector is exact at the node
  (count 1 + 1) while `leakZeroAt` is false there
  (`lazyQ y = 1` on the then path). Hence lazy exactness of an
  arbitrary oracle-independent value-preserving coding at
  `iteC` does NOT force the progL `leakZeroAt` condition; the
  obstructions of loops 05/06/07/08 are specific to the
  prec/eager/routed mechanisms, not to codings in general.
  (One-node statement as proved: given exact subcodes the
  selector is exact. Iterating the construction over the
  circuit recursion is the natural next closure; not claimed
  here as a global coding theorem.)

## TASK 2 RESULT: routed generalization to arbitrary m' (kernel)

Section 23 (new):

- `OEvalnQ_prec_succ_some/inv`: assembly/factorization for prec
  at level `m + 1` (generalizing the level-1 lemmas).
- `PrecChain B0 B1 O a m z q`: recursive traced decomposition.
- `precChain_iff_eval`: a length-`m` chain is exactly a
  successful prec evaluation at `pair a m`.
- `precChain_count`: the generalized counting equation
  `q = (m + 1) * qb + (sum of the m step counts)`, `qb` the
  fuel-independent base count (level 1: `2*qb + qz`, loop_08;
  level 2: `3*qb + qz1 + qz2`).
- `RoutedArmExactGen` + `routedGen_exact_iff_at`: with exact
  cond code and query-free route evaluation, routed exactness
  iff per cond value the prec-chain at routed level `m' cv`
  returns the chosen branch bit and lazy count. NO `m' k <= 1`
  hypothesis anywhere.
- `precChain1_iff` + `routedArmExact_iff_gen`: level-1 chains
  are loop_08 routed arms (`2*qb + qz = qChosen`), and under
  the old hypothesis `m' k <= 1` the generalized condition is
  equivalent to loop_08 `RoutedArmExact`.

## WORLD: STOC 2026 retry (one cycle, loop_09)

- ACM DOI PDF `https://dl.acm.org/doi/pdf/10.1145/3798129.3800802`:
  fetch failed again (verbatim error: "Unable to fetch
  https://dl.acm.org/doi/pdf/10.1145/3798129.3800802").
- ECCC `https://eccc.weizmann.ac.il/report/2026/039/`: opened,
  again only the maintenance page: "Our website is temporarily
  unavailable" / "We are in the process of updating our web
  servers. This can take several hours."
Provenance unchanged: USER-SUPPLIED-VERBATIM (loops 02/06) +
Semantic Scholar abstract corroboration (loop_06, opened);
primary theorem text still not opened in-room. No upgrade.

## VERDICT

- Task 1: general invariant proved in invariance form
  (`HasLazyTrace_exactAt_iteC`); the unconditional leak
  implication REFUTED by construction (`lazySelCode_exact` +
  `lazySel_exact_not_imp_leakZeroAt`). Hypotheses stated
  exactly in section 22 (`CodingValuePreserving`,
  `HasLazyTrace`, subcode `ExactAt`).
- Task 2: loop_08 hypothesis dropped (`routedGen_exact_iff_at`
  for arbitrary `m'`); counting generalized to
  `(m + 1) * qb + sum of step counts` (`precChain_count`);
  loop_08 recovered as the level-≤1 special case
  (`routedArmExact_iff_gen`).
- No P=NP/P!=NP claim; no circuit lower bound.

Kernel: `lake env lean BridgeCodingShadow.lean` from lean/
(serialized build, no concurrent lean at build time): EXIT=0;
#print axioms appended for all new theorems (sections 22-23):
standard trio [propext, Classical.choice, Quot.sound] or subsets;
0 sorryAx. Sister files read only.

Closures searched: traced invariance for arbitrary coding
functions (agreement on cond+chosen trace); exotic two-program
choice by chained query-free-base prec conditionals (both
arms, fuel alignment); one-node exactness with no leak hyp;
leaf counterexample with leakZeroAt computation; prec succ
assembly/factorization at arbitrary level; chain iff by
induction (fuel alignment via mono); chain counting by
induction (base-count uniqueness); routed iff both directions
without level hyp (shared hpairAll assembly); loop_08 recovery
(level-1 conversion + uniqueness); STOC fetch cycle (ACM pdf,
ECCC page). Not closed: iterating lazySelCode over the full
circuit recursion into a global exact coding function
(needs the other gate arms transported); stage-2 conditionals
beyond prec-headed in the two-stage rfind shape (loop_07
boundary stands for that shape; the choiceCode selector is a
different shape not routed through rfind).
