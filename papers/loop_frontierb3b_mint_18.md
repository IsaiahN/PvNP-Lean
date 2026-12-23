# Loop frontierb3b_mint_18: actual tendsto via √-averaging, final-step cost, color family

DECIDES: (1) actual bad fraction tendsto at paper
sequences (vs mint_17 bound-form refutation);
(2) runtime_rel at final-step scale vs all-steps;
(3) structured color-class family degree/count.
HOURS: three staged Lean builds via the serialized slot
(S1+S2+S3 verified in one combined build; per-stage
commits are prefixes of it — disclosed), this record,
pathspec commits. (Head was restored from git pristine
mint_17 tip mid-loop after accidental edits to earlier
segments; mint_18 segment preserved — disclosed.)
PRIOR CASE: mint_17 (5d58f079): normalization verbatim,
conditional tendsto, bound-form refutation, final-step
cost, color family.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim.

HEAD at room start: 5d58f079 (mint_17 tip), checked via
git log. Builds via wrapper (owner frontierb3b-mint),
EXIT=0 per stage, standard trio, 0 sorryAx.

## STAGE 1: ACTUAL FRACTION TENDSTO (DISCHARGED)

Commit 880992c9.
- Normalization (mint_17): column fraction.
- √-refined per-gate term DISCHARGED
  (`absWeightIn_mul_FmaxSpec_le_sqrt`):
  term `≤ |supp∩I|·W0·2^{n-k}/√(suppOut+1)` via
  `choose_sq_mul_succ_le` squared fiber bound +
  `absWeightIn_le_inter` (mint_15).
- Averaged fraction DISCHARGED
  (`badSpecs_fraction_avg_sqrt2`, all gates, no split):
  fraction `≤ (k·W0/(n·(B+1)))·∑_g s_g/√(s_g-k+1)`
  (pointwise `suppOut ≥ s_g-k`, mint_10 double count).
- Majorant DISCHARGED: `s/√(s-k+1) ≤ 2k+√(2n)`
  (`supp_div_sqrt_le`) gives fraction
  `≤ (2h·k·W0·(2k+√(2n)))/(n·(B+1))`.
- Tendsto DISCHARGED (`tendsto_majorant_paper2`:
  majorant with `2h→sizeBoundSeq` is `≤ C·n^{-ε/5}`
  eventually, squeeze; and
  `mintHypF3_fraction_tendsto_paper`: actual fraction
  `→ 0` at paper sequences under MintHypF3
  identifications + BoundedWeight).
Resolves mint_17 saturation: √ saving with averaging
gains the missing `√n` — actual tendsto holds even
though the mint_14/16 two-type bound diverges.

## STAGE 2: FINAL-STEP COST (DISCHARGED at final scale)

Commit 8a51ac54.
- Final-step completions singletons DISCHARGED
  (`completionsCount_insert_card_eq_one_final`).
- `badCheckCostFinal = 2^{n-k}·perEvalCost` (column-spec
  enumeration for the single completion).
- Final-step total DISCHARGED (`finalStepCost_le_final`):
  `≤ (2h)·n²·2^{n-k}` — exactly runtime_rel shape.
- All-steps runtime_rel remains conditional:
  intermediate steps exceed final scale by mint_14
  (`k·2^k`) / mint_15 (`2^{k+1}/n`) exact factors;
  runtime_rel2 (spec-halving total, mint_16) is the
  discharged total form.

## STAGE 3: COLOR-CLASS FAMILY (conditional DISCHARGED; tension exact)

Commit 786a9220.
- Blocks `blockOf β v = varCode v / β`, live = union
  of selected blocks (`liveColorC`).
- `varCode_ltC` DISCHARGED (codes `<4h`);
  `liveColorC_card_le` DISCHARGED
  (`≤ β·#selected` via injOn into
  selected × `range β`).
- Degree DISCHARGED (`colorFamily_degreeC`):
  `≤ β·#selected` arbitrary `h`.
- Evaluation DISCHARGED (`colorFamily_evalC`):
  live covers ⇒ exact restricted evaluation.
- Count DISCHARGED conditional on named per-block
  field `hcountColor` only (`colorFamilyC_good_count`):
  good `≥ 2^Nb - |supp|·2^{Nb-1}`; hcodes analog
  automatic (block indices `<4h` by construction).
- Tension exact: uniform patterns have typical
  `#selected ~ Nb/2`, live `~2h`, degree `≫B`;
  degree `≤B` needs `#selected ≤ B/β` subfamily —
  probability vs degree opposite directions quantified.

## REMAINING NAMED FIELDS (verbatim)

- `runtime_rel` all-steps per-step bound at final-spec
  scale (completions updates unmodelled; final-step
  form discharged Stage 2).
- Per-block count field `hcountColor` (color count).
- Thm 5.2 probabilistic correctness for a constructed
  (non-restriction) family on general gates.
- `MintHypD.sens_bound` (trivial exponent; inside
  `bad_bound` only), `MintHypD.errBad_tendsto`
  (defunct, dropped).
- Squared-growth beyond paper-sequence identifications.
- Closed this loop: `#small` growth field (tendsto now
  unconditional at paper seqs via √-averaging, Stage 1);
  `GateMarginOK` membership (split definitional +
  Stage 1 all-gates bound supersedes).

## DOPPLER FIELDS

- N_before (mint_17 after): 2 (#small growth + runtime/
  Thm5.2 residues).
- N_after: 2, sharpened: (a) actual fraction tendsto
  DISCHARGED at paper sequences (√-averaging gains
  `√n` over mint_14/16 bounds — the saturation was an
  artifact of dropping the √ saving for small gates);
  (b) runtime_rel total form conditional, final-step
  discharged, runtime_rel2 stands; (c) color family
  degree+count conditional discharged with exact
  degree/probability tradeoff.
- net shift: 2 to 2 (one residue closed: #small growth;
  runtime/Thm5.2 residues exact).
- depth: text depth 1 (no new extraction).
- error_named: √-bound uses `C(m,⌊m/2⌋)≤2^m/√(m+1)`
  (central binomial, lossy constant only); cost model
  definitional; `hcountColor` unproved field.

## COMMITS

- 880992c9 actual fraction tendsto (EXIT=0).
- 8a51ac54 final-step cost (EXIT=0).
- 786a9220 color-class family (EXIT=0).
- This record commit. Explicit pathspecs only; sister
  WIP untouched (sister commit 61b5d032 landed during
  this loop, included by fast-forward).
