# Loop frontierb3b_mint_15: small-gate averaging, incremental updates, structured probability

DECIDES: (1) small-gate fraction improvement via
`suppAll ∩ I` refinement + averaging — exact
saturation computation; (2) incremental fiber update
cost vs runtime_rel shape; (3) structured restriction
family probabilistic fraction + covering obstruction.
HOURS: three staged Lean builds via the serialized slot
(S1+S2+S3 verified in one combined build; per-stage
commits are prefixes of it — disclosed), this record,
pathspec commits.
PRIOR CASE: mint_14 (6d79205d): membership split,
per-step accounting, probabilistic conditional.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 6d79205d (mint_14 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: SMALL-GATE AVERAGING (DISCHARGED; saturates at Smax~n/2)

Commit 572a0e9f.
- `absWeightIn_le_inter` DISCHARGED: weight supported
  on `suppAll g ∩ I` (refines banked `|I|·W0`).
- `absWeightIn_mul_FmaxSpec_le_inter` DISCHARGED.
- Averaged sum DISCHARGED
  (`sum_absWeightIn_mul_FmaxSpec_mul_le`):
  `(∑_I absWeightIn·FmaxSpec)·n ≤ |suppAll g|·k·W0
  ·2^{n-k}·C(n,k)` (mint_10 double count +
  `n·C(n-1,k-1) = k·C(n,k)`).
- Fraction DISCHARGED (`badSpecs_fraction_small_avg`,
  all gates `s_g ≤ Smax`, `𝒥 = powersetCard`):
  fraction `≤ (2h·Smax·k·W0)/(n·(B+1))`.
- Verdict (exact exponents at paper seqs): saturating
  term is `2h·Smax·k·W0/(n·(B+1))`:
  at `Smax ~ n/2`: `~n^{1/2-2ε/5} ≫ 1` — does NOT close;
  at `Smax = O(1)`: `~n^{-1/2-2ε/5} → 0` — closes.
  Threshold `Smax = o(n^{1/2+2ε/5})`. Gates in
  `[n^{1/2+2ε/5}, suppMinSeq+2k]` remain saturating;
  membership discharge complete only below threshold.
  (2-var gate check: fraction `~k/(2n)` per gate by
  straddle counting — consistent with averaged bound
  order `s·k/n` per gate.)

## STAGE 2: INCREMENTAL FIBER UPDATES (cost DISCHARGED; monotone update REFUTED)

Commit e1652ced.
- Monotone update `gateBadSpecs(insert) ≤ gateBadSpecs(P)`
  is FALSE (coordinate gate `g=x`: `0` at `P`,
  `2^{n-1}` at `insert x P`) — recorded exact
  obstruction; no injection proof exists.
- Spec-count cost DISCHARGED (`spec_univ_card_le`:
  `|Spec I| ≤ 2^{n-|I|}`); per-step update cost model
  `fiberUpdateCost h n r = (2h)·2^{n-r}·n`.
- Geometric total DISCHARGED
  (`geom_two_pow_sub_add`, `sum_fiberUpdateCost_le`):
  `≤ (2h)·n·2^{n+1}`.
- Gap vs runtime_rel `(2h)·n²·2^{n-k}`: exact factor
  `2^{k+1}/n` in the bound (spec-halving still
  enumerates `2^{n-r}` specs at step `r`). Matching
  runtime_rel needs completions-enumeration updates
  (`C(n-r,k-r)` per step) — remains the named
  hypothesis inside `MintHypF2.runtime_rel`.

## STAGE 3: STRUCTURED PROBABILISTIC FAMILY (conditional DISCHARGED; obstruction exact)

Commit 91eff406.
- Covering obstruction DISCHARGED
  (`choiceFamily3_good_count_eq_zero`): support code
  `≥ B` ⇒ zero good patterns in `range (2^B)`.
- Fraction form DISCHARGED conditional on mint_14
  fields verbatim (`hcount`, `hcodes`):
  correct fraction `≥ 1 - |supp|/2`
  (`choiceFamily3_correct_fraction`, from mint_14
  good-count by division).
- Verdict: fields fail at paper parameters (codes in
  `[0,4h)`, `B ~ n^{ε/100}`; typical support has codes
  `≥ B` ⇒ fraction `0` by the obstruction theorem).
  Paper's constructed `a(z,r)` family remains the
  named residue; the conditional theorem isolates
  exactly the hypotheses needed.

## REMAINING NAMED FIELDS (verbatim)

- `GateMarginOK` membership of the paper gated class
  (split + averaging close only below
  `Smax = o(n^{1/2+2ε/5})` for small gates; large-gate
  membership still load-bearing).
- `MintHypF2.runtime_rel` per-step bound at final-spec
  scale (completions-enumeration incremental updates
  unmodelled; spec-halving gap `2^{k+1}/n` exact).
- Thm 5.2 probabilistic correctness for a constructed
  (non-restriction) family on general gates
  (`hcount/hcodes` fail at paper parameters).
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped).
- Squared-growth beyond paper-sequence identifications.

## DOPPLER FIELDS

- N_before (mint_14 after): 2 (membership + runtime/
  Thm5.2 residues).
- N_after: 2, sharpened: (a) small-gate improvement
  exact with threshold `n^{1/2+2ε/5}` — membership
  gap narrowed to gates above threshold; (b) runtime:
  monotone update refuted with counterexample,
  spec-halving cost discharged, gap factor exact;
  (c) probabilistic: obstruction theorem + conditional
  fraction form, fields shown false at paper params.
- net shift: 2 to 2 (residues exact; no unconditional
  closure at paper parameters).
- depth: text depth 1 (no new extraction).
- error_named: averaged bound is worst-case over
  weights via fiber bound (2-var exact check matches
  order only); cost model counts spec enumerations
  definitionally; `hcount` false at paper parameters
  as computed (not merely unproved).

## COMMITS

- 572a0e9f small-gate averaged fraction (EXIT=0).
- e1652ced incremental fiber update cost (EXIT=0).
- 91eff406 structured probabilistic fraction (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched.
