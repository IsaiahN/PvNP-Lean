# Loop frontierb3b_mint_12: margin discharge, restriction family, search runtime

DECIDES: (1) hpackHyper margin condition at paper
parameters — eventual discharge and exact relations;
(2) nontrivial Thm 5.2-style restriction family on
BoundedWidth — construction status; (3) Thm 4.5 search
runtime disposition against MintHypD.runtime.
HOURS: three staged Lean builds via the serialized slot
(S2+S3 verified in one combined build; S2 commit is its
prefix — disclosed), this record, pathspec commits.
PRIOR CASE: mint_11 (20a35c6c): hypergeometric packaged
margin, exact-transform choice family, MintHypF.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 20a35c6c (mint_11 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: MARGIN DISCHARGE (DISCHARGED conditional on R-margin)

Commit a27a64de. `eventually_hpackHyper_paper`
DISCHARGED: at paper sequences with `t = k/8`
(`k = partKSeq ε n`), the packaged condition holds for
all large `n` under exactly:
- (R-size) `sizeOf C ≤ sizeBoundSeq ε n`;
- (R-margin) `∀ hidden gates, |suppAll g| ≥ suppMinSeq n
  + 3·partKSeq ε n`.
Proof: margin ratio `≥2` eventually (`n-t+1 ≥ 7n/8`,
`j0-t+1 ≥ 23k/8`, `s_g ≤ n`) and `2h < 2^t` eventually
(`2h ≤ sizeBoundSeq ≲ n^{5/2} ≤ (17t)^M` for
archimedean `M` with `M·ε/10 ≥ 5/2`;
`(17t)^M ≤ 2^t/4` by `isLittleO_pow_const_const_pow_of_one_lt`
composed with `t n → ∞`).
Checks performed in-file: MintHypD has NO gate-support
predicate (fields enumerated in Stage 31 doc), so
(R-margin) is the exact missing relation — it is not
derivable from MintHypD. Gates with `s_g ≤ m0` have
tail `= 1` and violate (R-margin); `hsupp` is false for
them at every partition (mint_09 coordinate-gate
counterexample), so no separate small-support treatment
can repair hsupp — the gated class must exclude them.
MintHypF.hpackHyper's own first conjunct
(`suppMin ≤ suppAll.card`) already presupposes this.

## STAGE 2: RESTRICTION CHOICE FAMILY (DISCHARGED on subclass; tension exact)

Commit 962a2f56.
- `restrictPoly G R` (drop monomials meeting `R`):
  subset DISCHARGED, degree preserved DISCHARGED,
  evaluation on `R`-vanishing assignments exact
  (`eval_restrictPoly`).
- Patterns: `patternOf q = {v : bit_{varCode v}(q)=0}`
  (explicit code), `choiceFamily2Poly C r a =
  restrict (transform poly) (patternOf (r+a))` —
  genuinely index-dependent, unlike mint_11's constant
  family. Counts parameterized (`Rr,Aa`; paper form
  `Rr = 2^{⌊n^{ε/100}⌋₊}`).
- Degree: `≤2b` on BoundedWidth, `≤⌊n^{1-ε/6}⌋₊`
  eventually (`eventually_choice_family2_degree_floor`).
- Evaluation: exact restricted form under the
  pattern-vanishing hypothesis (`choiceFamily2_eval`),
  existence packaged (`exists_choice_family2_of_boundedWidth`).
- Exact tension: distinct patterns `≤ 2^{#vars} ≤ 2^{4h}`
  — on BoundedWidth (`h≤b`) at most `2^{4b}`, so paper
  count `2^{n^{ε/100}}` distinct restrictions is
  impossible there; for general gates degree `2h`
  exceeds the paper floor. Many-restrictions and
  low-degree are met in opposite regimes by this
  construction; the paper's randomized family remains
  the named residue for general gates.

## STAGE 3: SEARCH RUNTIME (accounting DISCHARGED; runtime field NAMED)

Commit 7cdefcba.
- Checked in-file: `MintHypD.runtime : Nat → Nat` is a
  bare data field — no field of MintHypD or MintHypF
  relates it to `part` or to any search procedure.
  Runtime discharge is therefore impossible without a
  new relation field (absent; adding one is a MintHypF
  shape change, not done here — named residual).
- `enumSearchCost_le` DISCHARGED (`C(n,k)·perCand ≤
  2^n·perCand`): enumeration exceeds the fragment
  shape `2^{n/2+o(n)}` at all `k` regimes.
- `greedySearchCost_le` DISCHARGED conditional on
  `perStep ≤ 2^{n-k}·(2h)`: total `≤ (2h)·n²·2^{n-k}`.
  Full-recompute greedy does NOT fit the fragment
  `2^{n/2+o(n)}` (exponent `n-k+O(log n)`); it fits
  only the saving shape `2^{n-n^{ε/10}}` (poly factor
  `≪2^{k/2}` eventually by Stage-31 method — recorded,
  not formalized as eventual theorem).
- Residuals verbatim: greedy potential correctness
  (conditional-expectation identity) not formalized;
  per-step fiber-recompute cost is a cost-model
  hypothesis (incremental updates unmodelled);
  MintHypD.runtime relation field absent.

## REMAINING NAMED FIELDS (verbatim)

- (R-margin) gate-support relation
  `suppMinSeq n + 3·partKSeq ε n ≤ |suppAll g|` for all
  gated hidden gates (MintHypD has no such predicate;
  MintHypF.hpackHyper presupposes `suppMin ≤ suppAll`).
- Thm 5.2 randomized low-degree family for general
  gates (distinct-restriction count vs degree tension,
  Stage 2); probabilistic `a(z,r)` correctness form.
- Thm 4.5 search runtime: greedy potential correctness,
  per-step fiber-recompute cost, MintHypD.runtime
  relation field (absent from MintHypF).
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped mint_11).
- Squared-growth beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_11 after): 2 (hpackHyper + lemma53/
  runtime residues).
- N_after: 2, sharpened: (a) hpackHyper discharged
  eventually conditional on named (R-margin) — the
  last purely-identification gap for hsupp is now a
  single gate-class relation; (b) choice family
  nontrivial on subclass with exact tension
  (count vs degree regimes); (c) runtime: cost models
  discharged, fragment shape not matched by either
  accounting, relation field absent.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (no new extraction; fragment
  shapes as recorded in mint_11 record).
- error_named: (R-margin) is a hypothesis, not derived
  (no gate predicate in MintHypD to derive it from);
  pattern count `Rr` parameterized (distinctness
  bound recorded, paper count not reproduced on
  subclass); greedy eventual fit not formalized;
  exponents parameterized (`ε` symbolic).

## COMMITS

- a27a64de eventual margin discharge (EXIT=0).
- 962a2f56 restriction choice family (EXIT=0, combined
  build prefix — disclosed above).
- 7cdefcba search runtime accounting (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched (sister commit 2a27eac0 landed during
  this loop, included by fast-forward).
