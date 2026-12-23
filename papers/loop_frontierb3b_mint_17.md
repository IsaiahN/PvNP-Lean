# Loop frontierb3b_mint_17: normalization+tendsto, final-step cost, color family

DECIDES: (1) bad_bound normalization verdict + tendsto
under correct normalization (conditional + bound-form
refutation); (2) runtime_rel at final-step scale;
(3) structured color-class restriction family.
HOURS: three staged Lean builds via the serialized slot
(S1+S2+S3 verified in one combined build; per-stage
commits are prefixes of it — disclosed), this record,
pathspec commits.
PRIOR CASE: mint_16 (14ab3761): MintHypF3 split,
runtime_rel2, a(z,r) joint fraction.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 14ab3761 (mint_16 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: NORMALIZATION + TENDSTO (conditional DISCHARGED; bound-form REFUTED)

Commit de53fdc6.
- Normalization read verbatim from
  `MintHypD.bad_bound`:
  `badSpecs.card · 2^{|part C|} / 2^n ≤ errBad n` —
  fraction of COLUMNS (specs) bad at the chosen
  partition. Not gate-averaged, not max-over-gates.
  Mint_14/16 split bounds are in this normalization.
- Conditional tendsto DISCHARGED
  (`mintHypF3_fraction_tendsto_conditional`): under
  MintHypF3 + named `#small` growth field `hsmall`
  (small term `≤ errSmall n → 0`), fraction
  `≤ errBadFiber + errSmall` eventually (large term
  via mint_14 split + `errBadFiber` identifications,
  mint_10 tendsto).
- Bound-form refutation DISCHARGED
  (`not_tendsto_smallTerm_bound_paper`): at paper
  sequences the all-small bound expression
  `(sizeBoundSeq·partKSeq·W0)/(boundBSeq+1)` tends to
  `atTop` (`≳ c·n^{1/2-2ε/5}`), so the two-type bound
  does not tend to `0` without the growth field.
  This refutes tendsto of the bound, not of the
  actual fraction (mint_15 averaging shows lossiness
  exactly when many gates are simultaneously small).

## STAGE 2: FINAL-STEP COST (DISCHARGED at final scale; total form named)

Commit 7e569af4.
- Final-step completions are singletons DISCHARGED
  (`completionsCount_insert_card_eq_one`,
  `C(n-k,0)=1`).
- Badness check at final scale: `badCheckCost =
  2^{n-k}·perEvalCost` (column specs × per-spec gate
  evals, mint_14 model).
- Final-step total DISCHARGED (`finalStepCost_le`):
  `≤ (2h)·n²·2^{n-k}` — exactly `runtime_rel` shape
  at the final step.
- Total runtime_rel (all steps) remains conditional:
  intermediate steps cost above final scale
  (mint_14 crude factor `k·2^k`, mint_15 spec-halving
  factor `2^{k+1}/n`); runtime_rel2 (spec-halving
  shape) is the discharged total form (mint_16).

## STAGE 3: COLOR-CLASS FAMILY (conditional DISCHARGED; tension exact)

Commit 323b5134.
- Blocks of `β` consecutive codes (`blockOf`),
  live sets = unions of selected blocks
  (`liveColor`), family size `2^{Nb}` patterns.
- Degree DISCHARGED (`liveColor_card_le` via
  `v ↦ (blockOf v, varCode v %β)` injection into
  selected-blocks × `range β`; `varCode_lt`
  DISCHARGED codes `<4h`): degree
  `≤ β·#{selected blocks}` (`colorFamily_degree`).
- Correctness DISCHARGED (`colorFamily_eval`):
  live covers support ⇒ exact restricted evaluation.
- Count DISCHARGED conditional on named per-block
  field `hcountColor` only (`colorFamily3_good_count`):
  good patterns `≥ 2^Nb - |supp|·2^{Nb-1}` — the
  mint_14 `hcodes` analog is automatic (block indices
  `<4h` by construction, `varCode_lt` + div bound).
- Tension exact: uniform over all `2^Nb` patterns,
  typical `#selected ~ Nb/2` gives live size `~2h`,
  degree `≫ B`; degree `≤B` requires selected
  `≤ B/β` blocks (subfamily). Probability and degree
  requirements pull opposite directions (mint_13/14
  tension in block form).

## REMAINING NAMED FIELDS (verbatim)

- `#small` growth field `hsmall` for total tendsto
  (fails at paper parameters for the bound form —
  Stage 1 refutation; actual fraction tendsto
  conditional on it).
- `runtime_rel` all-steps per-step bound at final-spec
  scale (completions updates unmodelled; final-step
  form discharged Stage 2).
- Per-block count field `hcountColor` (true iff
  block-bit zero counts `≤2^{Nb-1}` — the analog of
  mint_14 `hcount`, still a field).
- Thm 5.2 probabilistic correctness for a constructed
  (non-restriction) family on general gates.
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped).
- Squared-growth beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_16 after): 2 (#small growth +
  runtime/Thm5.2 residues).
- N_after: 2, sharpened: (a) normalization fixed
  verbatim (column fraction); tendsto conditional on
  named growth field, bound-form refuted at paper
  params with exact exponent; (b) runtime_rel shape
  discharged at final step, all-steps gap factors
  exact from mint_14/15; (c) color family: degree +
  correctness + count conditional discharged, with
  hcodes analog automatic and degree/probability
  tension quantified.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (no new extraction).
- error_named: bound-form refutation does not refute
  actual fraction tendsto (bound lossy when many
  gates small — mint_15); cost model definitional;
  `hcountColor` is a field (false for blocks ≥Nb
  analogously — here bounded by construction but
  count itself unproved).

## COMMITS

- de53fdc6 normalization + conditional tendsto (EXIT=0).
- 7e569af4 final-step cost (EXIT=0).
- 323b5134 color-class family (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched.
