# Loop frontierb3b_mint_11: hypergeometric tail, Thm 5.2 choice family, MintHypF

DECIDES: (1) hypergeometric tail replacing Markov for
hsupp at paper parameters — bound proved, parameter
verdict computed; (2) Thm 5.2 choice family constructed
from transform polys — status and degree/cost;
(3) MintHypF composition with per-field dispositions.
HOURS: three staged Lean builds via the serialized slot
(S2+S3 verified in one combined build; S2 commit is its
prefix — disclosed), this record, pathspec commits.
PRIOR CASE: mint_10 (7f9907fb): hsupp routes (Markov
packaged `2h·k<n` false at paper params), squared-growth
relations, collective procedure + saving shape.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 7f9907fb (mint_10 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx. (One
mis-commit this loop — both S2/S3 stages under the S2
message from a wrong-cwd split script — was soft-reset
locally (unpushed) and redone as proper per-stage
commits; disclosed for audit trail.)

## STAGE 1: HYPERGEOMETRIC TAIL (DISCHARGED, margin exact)

Commit 4e8040e0.
- Exact moment identity DISCHARGED
  (`sum_choose_card_inter_powersetCard`):
  `∑_{|I|=k} C(|T∩I|,t) = C(|T|,t)·C(n-t,k-t)` (double
  count over `t`-subsets; counting lemma
  `card_powersetCard_filter_subset`).
- Moment tail DISCHARGED in cross-multiplied Nat form
  (`card_bad_support_le_moment`):
  `#{I:|T∩I|≥j0}·((n-t+1)(j0-t+1))^t ≤ C(n,k)·(|T|·k)^t`
  (Markov on `C(·,t)` + `Nat.choose_mul` identity +
  descFactorial bounds; no division).
- Union DISCHARGED (`exists_partition_support_ge_hyper`,
  `exists_J_hsupp_of_hyperpack`) under packaged moment
  condition `(2h)(s_g·k)^t < ((n-t+1)(j0_g-t+1))^t`,
  `j0_g = s_g-m0+1`.
- Paper-parameter verdict: condition ⇔ margin
  `s_g - m0 ≳ s_g·k/n + t` (ratio
  `(s_g k)/((n-t)(j0_g-t)) < (2h)^{-1/t}` needed).
  With `s_g ~ n/2`, `k ~ n^{ε/10}`, `t ~ k/8`:
  ratio `~4/5`, `(5/4)^t` eventually beats `2h~n^{2.5}` —
  SUFFICIENT for gates with margin `s_g-m0 ≥ ~k/2+t`.
  Gates with `s_g ≤ m0` (coordinate gates): tail `=1`,
  condition fails — exact obstruction, unchanged.
  vs Markov (`2h·k<n`, impossible) and support route
  (`s_g ≥ m0+k`, deterministic): hypergeometric improves
  the margin by factor ~2, not the regime.
- Runtime: existence by counting only. `MintHypD.runtime`
  is a data field with no bound relating it to `part`
  search; Thm 4.5 search runtime remains NAMED (no
  MintHypD field discharges it).

## STAGE 2: THM 5.2 CHOICE FAMILY (exact family DISCHARGED; paper family NAMED)

Commit 990a49e2.
Fragment (loop_research_tcb_01 Thm 5.2): outputs
`{P_{r,a}}_{r∈[2^{n^{ε/100}}],a}`, degree
`n^{1-ε/6}`, choice `a(z,r)`, correctness on good
columns w.p. `≥1-2^{-n^{ε/500}}` over `r`. (a-range
`[n^{10 log n}]` from the continuation task statement;
not found in local records — labelled.)
- Family defined in-file (`choiceFamilyPoly`,
  `choiceFamilyCircuit`): `P_{r,a} :=` transform polys,
  constant in `(r,a)`, counts `Rr Aa` parameterized.
- Correctness DISCHARGED (`choiceFamily_eval`): exact
  equality on ALL assignments, all `r,a` — hence good
  columns, probability-1 form (stronger than fragment,
  for the exact family).
- Degree DISCHARGED: general `≤2h`; BoundedWidth `≤2b`;
  paper form `2b ≤ ⌊n^{1-ε/6}⌋₊` eventually
  (`eventually_two_mul_le_floor_rpow`).
- Choice function DISCHARGED (`exists_choice_family`,
  constant `a(z,r)`).
- Fiber-enumeration cost DISCHARGED
  (`choiceFamily_totalCost_le`): over all `Rr·Aa`
  choices, `≤2^{n-t'}` given `Rr≤2^q`, `Aa≤2^v`,
  `(q+v)+t'≤t` (mint_10 shape, `u=q+v`; paper fit
  `q~n^{ε/100}`, `v~10(log n)²`, `t~n^{ε/10}`).
- Honest label: exact-transform family, NOT the
  paper's randomized low-degree family. Thm 5.2
  existence at degree `n^{1-ε/6}` for general gated
  circuits remains NAMED residue (inside MintHypF).

## STAGE 3: MintHypF COMPOSITION (DISCHARGED conditional)

Commit b2a6f8e8. `MintHypF` bundles `MintHypD` +
`FastEstimateHyp` + ε-identifications
(`sizeBound/partK/boundB/suppMin` = paper sequences) +
gated BoundedWeight + packaged hypergeometric field.
`capp12_gated_of_mintHypF` DISCHARGED conditional:
(1) gated accuracy; (2) fiber fraction at the
hypergeometrically chosen partition (singleton-J +
`badSpecs_fraction_le_errBadFiber_supp`); (3) fiber
tendsto via identifications; (4) collective choice
cost; (5) exponent saving.
Dispositions verbatim:
- `MintHypD.errBad_tendsto`: NOT used — superseded by
  fiber tendsto (3); averaging form defunct (mint_05).
  Dropped from assembly.
- `MintHypD.sens_bound`: only inside `Hd.bad_bound`
  for (1), trivial exponent; superseded by fiber
  route for fractions (2).
- Squared-growth abstract: via identifications +
  mint_10 relations theorem — discharged at paper
  sequences, named relations otherwise.
- `MintHypF.hpackHyper`: NAMED field — margin
  condition per gated circuit (Stage 1 verdict).
- `FastEstimateHyp.lemma53_saving`: component (5);
  residue = Thm 5.2 general-gate family (Stage 2).

## REMAINING NAMED FIELDS (verbatim)

- `MintHypF.hpackHyper` (packaged hypergeometric
  margin; fails for gates with `s_g ≤ m0`).
- Thm 5.2 randomized low-degree family existence for
  general gated circuits (degree `n^{1-ε/6}`,
  `R ≤ 2^{n^{ε/100}}` choices) — exact family only
  here, degree clause on BoundedWidth subclass only.
- Thm 4.5 search runtime for `I*` (`MintHypD.runtime`
  is unbounded data).
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct averaging form; superseded, dropped).
- Squared-growth at abstract MintHypD sequences
  beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_10 after): 2 (hsupp paper-params +
  lemma53 residues).
- N_after: 2, sharpened: (a) hsupp: Markov `2h·k<n`
  replaced by exact hypergeometric margin condition
  (sufficient with margin `~k/2`, obstruction exact
  for `s_g≤m0`); (b) lemma53: procedure+cost+choice
  enumeration discharged for exact family; residue =
  paper's randomized family existence (general gates);
  (c) MintHypF assembles all discharged forms,
  `errBad_tendsto` dropped with justification.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (Thm 5.2 fragment quoted from
  loop_research_tcb_01 as recorded there; a-range
  exponent task-supplied, labelled).
- error_named: packaged hypergeometric condition is a
  hypothesis field, not verified for arbitrary gated
  circuits; choice counts `Rr Aa` parameterized (paper
  values `2^{n^{ε/100}}`, `n^{10 log n}` not derived);
  exact family ≠ paper family (degree/saving only on
  BoundedWidth); search runtime unmodelled.

## COMMITS

- 4e8040e0 hypergeometric moment tail (EXIT=0).
- 990a49e2 Thm 5.2 choice family (EXIT=0, combined
  build prefix — disclosed above).
- b2a6f8e8 MintHypF composition (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched (sister commit 9f77ef96 landed during
  this loop and is included by fast-forward).
