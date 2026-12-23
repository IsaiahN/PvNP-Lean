# Loop frontierb3b_mint_13: MintHypF2 gated class, greedy potential, restriction degree

DECIDES: (1) R-margin as gated-class definition —
discharge status, non-vacuity, minimal margin;
(2) greedy sequential selection correctness + runtime
relation disposition; (3) Thm 5.2 restriction family
for general gates via live-fan-in degree.
HOURS: three staged Lean builds via the serialized slot
(S1+S2+S3 verified in one combined build; per-stage
commits are prefixes of it — disclosed), this record,
pathspec commits.
PRIOR CASE: mint_12 (02c65726): eventual margin under
(R-margin) `3k`, restriction family on subclass,
runtime accounting conditional.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 02c65726 (mint_12 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: MintHypF2 GATED CLASS (DISCHARGED conditional)

Commit 15b90302.
- `GateMarginOK ε C` defined as class predicate
  (margin `2k`): discharge is by definition; class
  membership is a theorem hypothesis in the assembly,
  replacing MintHypF's `hpackHyper` hypothesis field.
- Minimal margin recomputed from mint_12 proof terms:
  ratio `≥2` target needed `c ≥ 135/56` at `t=k/8`;
  any ratio `>1` works eventually (`t→∞` beats `2h`
  by isLittleO), minimal `c > 71/56`; `2k` chosen
  (ratio `105/64`). `eventually_hpackHyper_paper2`
  DISCHARGED at margin `2k`.
- Non-vacuity DISCHARGED:
  `suppMinSeq n + 2·partKSeq ε n ≤ n` eventually
  (`eventually_suppMin_add_two_mul_partK_le`, via
  `n^{1-ε/10} ≥ 12`), and the all-ones gate satisfies
  the predicate (`eventually_exists_gate_margin`,
  `suppAll = univ`). Gated class nonempty at paper
  parameters; it excludes small-support gates by
  definition (tail `=1` obstruction, mint_09/12).
- `MintHypF2` structure (MintHypF minus `hpackHyper`,
  plus named `runtime_rel` field) and
  `capp12_gated_of_mintHypF2` DISCHARGED conditional:
  accuracy + eventual gated fraction (singleton-J via
  `eventually_hpackHyper_paper2`) + fiber tendsto +
  collective cost + saving + runtime_rel component.

## STAGE 2: GREEDY POTENTIAL CORRECTNESS (DISCHARGED)

Commit 6d9d4b13.
- Counting identity DISCHARGED
  (`sum_badCompletions_insert`):
  `∑_{x∉P} badCompl(P∪{x}) = (k-|P|)·badCompl(P)`.
- Step DISCHARGED (`exists_step_potential_le`): some
  `x∉P` does not increase `potential` (averaging;
  strict-sum contradiction via completion counts
  `C(n-|P|, k-|P|)` banked mint_11).
- Iteration DISCHARGED (`exists_completion_potential_le`)
  and final form (`exists_good_partition_greedy`):
  if initial bad fraction `<1`, greedy reaches a good
  `I`, `|I|=k`, potential `≤` initial.
- Runtime relation: DISCHARGED cost shape remains
  mint_12 `greedySearchCost_le` conditional on
  `perStep ≤ 2^{n-k}·(2h)`. `MintHypF2.runtime_rel`
  is the named relation field (bound
  `(2h)·n²·2^{n-partK n}`); `MintHypD.runtime` remains
  bare data in MintHypD (superseded by runtime_rel at
  MintHypF2 level — disposition recorded, MintHypD
  itself unchanged). Per-step fiber-recompute bound
  remains the hypothesis inside runtime_rel.

## STAGE 3: RESTRICTION DEGREE, GENERAL GATES (DISCHARGED degree; probabilistic form REFUTED for family)

Commit 8f25b19c.
- Restriction-degree lemma DISCHARGED
  (`degreeBound_restrictPoly_le`): restricted monomials
  lie in live set, degree `≤ |live|`.
- Live-set bound DISCHARGED (`liveSetOf_card_le`):
  `q < 2^B ⇒ |liveSetOf q| ≤ B` (varCode injective
  DISCHARGED; live codes `< B` inject into `range B`).
- Family DISCHARGED (`choiceFamily3Poly`,
  `choiceFamily3_degree`): for `r.val < 2^B`, degree
  `≤ B` for arbitrary `h` (no subclass); with
  `B = ⌊n^{ε/100}⌋₊`, degree `≤ ⌊n^{1-ε/6}⌋₊`
  eventually for ALL gates
  (`eventually_two_mul_floor_le_floor_rpow`:
  `ε/100 < 1-ε/6` since `ε·53/300 < 1`;
  `eventually_choice_family3_degree`).
  Evaluation exact under vanishing
  (`choiceFamily3_eval`).
- Probabilistic correctness: NOT discharged; exact
  tension computed — at fixed `x`, restricted-exact
  evaluation correct iff live set covers
  `supp(oneHotVec(hiddenBits x))` (`2h` codes), fraction
  `2^{-#codes}` over uniform `r`, not
  `≥1-2^{-n^{ε/500}}`. Paper's `a(z,r)`-selected
  constructed polys are not restrictions of exact
  polys; probabilistic form remains the named residue
  for general gates. Distinct-pattern count
  `≤2^{4h}` (mint_12) noted; harmless for counts when
  `B ≤ 4h` but patterns here are bit patterns over
  codes `< B` by construction.

## REMAINING NAMED FIELDS (verbatim)

- `GateMarginOK` class membership for gated circuits
  at paper parameters (predicate is now definition;
  membership of paper gated class is the remaining
  relation — no MintHypD gate predicate derives it).
- Thm 5.2 probabilistic correctness form
  `Pr_r[P_{r,a(z,r)} correct on column z] ≥
  1 - 2^{-n^{ε/500}}` for a constructed (non-restriction)
  family on general gates.
- `MintHypF2.runtime_rel` per-step fiber-recompute
  bound (`perStep ≤ 2^{n-k}·(2h)` hypothesis inside
  the field's bound form); `MintHypD.runtime` bare
  field (superseded by runtime_rel, unchanged).
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped).
- Squared-growth beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_12 after): 2 (R-margin + Thm5.2/runtime
  residues).
- N_after: 2, sharpened: (a) R-margin is now a class
  definition with proven non-vacuity and weakened
  sufficient margin `2k` (minimal `>71/56·k` at
  `t=k/8`); (b) greedy potential correctness fully
  discharged (counting identity + averaging +
  iteration), runtime relation isolated to per-step
  cost hypothesis; (c) general-gate restriction family
  degree discharged (live-fan-in bound), probabilistic
  correctness refuted for restriction families with
  exact fraction computation.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (no new extraction).
- error_named: GateMarginOK membership at paper
  parameters is assumed, not derived from any MintHypD
  predicate (none exists); `Rr=2^B` patterns are bit
  patterns (distinctness only within code range);
  per-step fiber cost hypothesis inside runtime_rel;
  exponents parameterized.

## COMMITS

- 15b90302 MintHypF2 gated class + margin 2k (EXIT=0).
- 6d9d4b13 greedy potential correctness (EXIT=0).
- 8f25b19c restriction degree general gates (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched.
