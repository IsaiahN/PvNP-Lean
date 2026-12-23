# Loop frontierb3b_mint_04: C-dependent partition + shared evaluation

DECIDES: (1) whether a `C`-dependent partition with a proved
bad-column bound exists (averaging over `|I| = k` partitions),
discharging `bad_bound` in gated form; (2) whether shared
evaluation across columns yields an op-count saving for the
transform poly layer, and the exact condition discharging
`opCount_bound`.
HOURS: three staged Lean builds via the serialized slot, this
record, pathspec commits.
PRIOR CASE: mint_03 (dd0c1b66): size-gate dichotomy exact;
`fastColumnEstimate` exact; `transformOpCount_le` exponential
in `h`; `exponent_saving` conditional on `FastEstimateHyp`
(`opCount_bound`, `lemma53_saving`).
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Runtime statements
remain conditional on the named fields listed verbatim below.

HEAD at room start: dd0c1b66 (mint_03 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx.

## STAGE 1: AVERAGING KERNEL (DISCHARGED)

Fragment: Thm 4.5 (hourly addendum in loop_frontierb3b_01):
"Using Theorem 4.5, in 2^{n/2+o(n)} time, we can find a
partition I in ([n] choose n^{eps/10}) such that at least ..."
— truncated; the "at least" clause and the search runtime are
not in the opened text and are not modelled. Discharged here
(commit c5d1504e) is the counting kernel only:
- `PivotalPairs`/`sensCount`/`sensTotal`: adjacent pivotal
  pairs and their counts.
- `exists_pivotal_pair_of_nonconst` (DISCHARGED): gate
  non-constant on a column ⇒ an adjacent pivotal pair lies
  in the column (Hamming-path induction inside the column).
- `card_powersetCard_mem`, `sum_powersetCard_pair`: pair
  counts `(n-1).choose (k-1) · 2^k`.
- `sum_ind_nonconst_le` (union bound over pivotal pairs),
  `sum_nonConstHidden_le`, `sum_badFull_mul_le` (Markov:
  `(∑_I badFull) · (B+1) ≤ (n-1).choose (k-1) · 2^k ·
  sensTotal`).
- `exists_good_partition` (DISCHARGED): for every `C` and
  `0 < k ≤ n` some `I`, `|I| = k`, with both full-spec and
  spec bad counts ≤ `C(n-1,k-1)·2^k·sensTotal /
  ((B+1)·C(n,k))` in Nat form. `badSpecs_card_le_badFull`,
  `sensCount_le`, `sensTotal_le` (trivial `2h·n·2^n` bound).
Honest scope: the union bound over pivotal pairs loses a
factor `2^k` against the true bad-column probability, so at
paper parameters (`k ~ n^{ε/10}`, gated size `S`, bound `B`)
the resulting fraction bound is vacuous without a
sensitivity input; Thm 4.5's own `2^{n/2+o(n)}` search is not
reproduced (exact residue named in Stage 3). The
`C`-dependence itself (existence per circuit) is discharged.

## STAGE 2: SHARED EVALUATION (BARRIER FOR THIS SHAPE; OPCOUNT CONDITION EXACT)

Commit ac2c71cc. DISCHARGED: `spec_card_nat`,
`naive_total_opCount` (total `2^n · transformOpCount`),
`sharedOpCount_eq_naive` (evaluating the poly layer once per
assignment, shared across columns, costs exactly the naive
total — sharing across columns alone gives no saving for
per-assignment evaluation; barrier for this shape only).
`polyOpCount_le_of_deg_count` +
`transformOpCount_le_of_deg_count` (DISCHARGED implications):
degree ≤ `D` and monomials ≤ `M` per gate ⇒ total op count
≤ `3·M·(D+1)`. Exact `opCount_bound` discharge condition:
named family bounds `(D, M)` for gated circuits (degree part
= `MissingLemma_Transform32_v2` O(1) clause; count part =
Thm 5.2 output/degree shape). Our exact polys instantiate
only `D = 2h`, `M ≤ 2^{2h}` (exponential), so at polynomial
shape `opCount_bound` in `FastEstimateHyp` remains named;
with degree staying `2h` it is false-shaped for this family.

## STAGE 3: MintHypD + GATED COMPOSITION (commit c5cd2add)

`avgEstimate_accurate` DISCHARGED (generalized Claim 6.1.1
accuracy at fixed `I`). `MintHypD` structure: `C`-dependent
`part`, gated `bad_bound`
(`sizeOf C ≤ sizeBound n → badSpecs·2^|part|/2^n ≤ errBad`),
`errBad := errBadOfAveraging partK boundB sensBound`
(explicit real form `(n-1).choose (k-1)·2^k·sensBound /
((B+1)·n.choose k·2^{n-k})`).
`mintHypD_of_averaging` DISCHARGED conditional instance:
`part` chosen per circuit from `exists_good_partition`
(`Classical.choose`; `partK ≤ n` and `0 < partK n` cases),
`bad_bound` proved from the averaging Nat inequality +
`badSpecs_card_le_badFull` + `sens_bound` (real cast via
`div_le_iff₀`/`le_div_iff₀`). Remaining NAMED fields in this
instance, verbatim: `hsens`/`sens_bound` (gated sensitivity
bound `sensTotal C ≤ sensBound n`) and `herr`/
`errBad_tendsto` (`errBadOfAveraging → 0`; false-shaped from
this averaging route at paper parameters — needs
Thm 4.5-strength selection). Plus `FastEstimateHyp`'s
`opCount_bound` and `lemma53_saving` (mint_03) for runtime.
`gated_accuracy_of_fastD` DISCHARGED conditional (accuracy on
gated circuits from `MintHypD` + discharged
`claim611Hyp_proved`); `capp12_gated_of_fastD` conjunction
with `exponent_saving_of_fast`. The ungated read-only
`CappThrThr12Hyp` is NOT assembled: its `accurate` field
quantifies over all circuits, false-shaped at faithful
partitions per the mint_03 dichotomy; gated accuracy is the
faithful form.

## DOPPLER FIELDS

- N_before (mint_03 after): 2 (O(1)-degree clause; faithful
  bad_bound + exponent_saving residues).
- N_after: 2, reclassified: (a) O(1)-degree/count clause for
  `opCount_bound` (exact `(D,M)` condition now stated and
  proved as implication; instantiating it is the residue);
  (b) `sens_bound` + `errBad_tendsto` (Thm 4.5-strength
  partition selection beyond averaging; averaging kernel
  and `C`-dependence discharged). `bad_bound` gated term
  CLOSED modulo those two named fields; shared-evaluation
  barrier for per-assignment shape DISCHARGED.
- net shift: 2 to 2 (term count unchanged; residues now
  exact statements with proved kernels).
- depth: text depth 1 (no new extraction).
- error_named: Thm 4.5 "at least …" tail truncated (fraction
  form not in fragment); `2^k` union-bound loss in averaging
  (bound vacuous at paper params without `sens_bound`);
  Lemma 5.3 shared mechanism unformalized (inside
  `lemma53_saving`); exponents parameterized only.

## COMMITS

- c5d1504e averaging kernel (EXIT=0).
- ac2c71cc shared evaluation + deg/count bound (EXIT=0).
- c5cd2add MintHypD gated composition (EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
