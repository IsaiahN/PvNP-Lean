# Loop frontierb3b_mint_05: sens_bound refutation at trivial level + Transform32_v2 degree lower bound

DECIDES: (1) sensitivity input needed for the averaging
bound to be non-vacuous at paper parameters, with exact
exponent gap; (2) whether O(1)-degree transform
(`MissingLemma_Transform32_v2`) can hold for unrestricted
hidden width, or a degree lower bound refutes it;
(3) shared symbolic evaluation op-counts and the exact
`lemma53_saving` condition.
HOURS: three staged Lean builds via the serialized slot,
this record, pathspec commits.
PRIOR CASE: mint_04 (3e84e7fc): averaging kernel discharged
but vacuous at paper params; MintHypD gated bad_bound from
averaging + `sens_bound`; shared=naive barrier;
`opCount_bound` conditional on `(D,M)` family bounds.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Refutations below
are about the in-repo shapes (averaging bound at trivial
sensitivity; unrestricted-`h` O(1) degree in the one-hot
indicator shape), conditional statements labelled as such.

HEAD at room start: 3e84e7fc (mint_04 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx.

## STAGE 1: SENS_BOUND — TRIVIAL EXPONENT PROVED, NON-VACUITY REFUTED AT THAT LEVEL

Commit 23683bfc. DISCHARGED:
- `sens_bound_trivial_at`: gated `sensTotal C ≤ S·n·2^n`
  (from `sensTotal_le`): proved coefficient exponent `a`
  with `sensTotal ≤ (sizeBound·n)·2^n`.
- `errBadOfAveraging_eq`: averaging error reduces to
  `k·2^k·sensBound / ((B+1)·n·2^{n-k})` (`k=partK n`,
  `B=boundB n`) via `k·C(n,k) = n·C(n-1,k-1)`.
- `errBadOfAveraging_trivial_ge_one` +
  `not_tendsto_errBadOfAveraging_trivial` (DISCHARGED
  refutations): at `sensBound = S·n·2^n`, whenever
  `B+1 ≤ k·S·2^{2k}` the averaging error is `≥ 1` for all
  `n`, so `errBad_tendsto` is false (not merely unproved)
  at that sensitivity level.
Non-vacuity computation (exact): fraction `< 1` needs
`sensBound < (B+1)·n/(k·2^{2k})`. Proved: `S·n`. Gap factor
`S·k·2^{2k}/(B+1)` — superpolynomial at paper parameters
(`k ~ n^{ε/10}`): dominated by the averaging `2^{2k}` loss
(one `2^k` from pair counting over full specs, one from
the spec denominator), NOT by the polynomial sensitivity
exponent (improving `S·n` to `S·√n`-scale majority-type
sensitivity would not close it). Even `sensBound = 1`
needs `2^{2k} < (B+1)·n/k`, false at `k=n^{ε/10}`.
Required: `sensTotal ≤ 2^n·(B+1)·n/(k·2^{2k})`; since a
single non-constant gate already contributes
`sensCount ≥ 2^n`-scale in these units after the `2^k`
pair-counting loss, the averaging route cannot reach
`o(1)` at faithful parameters. Exact residue:
`errBad_tendsto` via Thm 4.5-strength `C`-dependent
partition selection (search, not averaging), still named.

## STAGE 2: Transform32_v2 — O(1) DEGREE REFUTED FOR UNRESTRICTED h

Commit 5e98b4c6. DISCHARGED lower bound:
`maj_degree_lower`: for `h = 2^m+1` (`m ≥ 1`), any
monomial-list gate over `Fin h × Fin 2` with
`DegreeBound D` representing majority
`[wt ≥ 2^{m-1}+1]` on one-hot inputs has `D ≥ 2^m = h-1`.
Kernel: `Φ` functional (`sum_eval_oneHot_j0_eq_zero`: gate
eval summed over half-cube is `0` when `D+1 < h`, per-monomial
`card_pattern_even`); majority count odd
(`maj_count_odd`: `∑_{s≥t} C(2^m,s)` odd via
`even_choose_two_pow` Lucas parity, `card_weight_fiber`).
Verdict: `MissingLemma_Transform32_v2`'s uniform-O(1) clause
is FALSE for unrestricted `h` in the one-hot indicator shape
(majority family, degree must grow `≥ h-1`). Gated form:
`D ≥ h-1` with `h ≤ sizeBound/2`; our transform's `D = 2h`
is within factor 2 of optimal here. The paper's O(1) clause
must exploit SYM middle-gate structure + 1hotSUM internals
absent from fragments; v2 retained as named statement for
that subclass, unrestricted reading refuted (statement not
edited). No refined O(1)-fan-in construction exists for
general THR indicator in this shape (lower bound), so the
construction branch of the task is closed negatively with
proof; gated `h` is the exact parameter relation.

## STAGE 3: SHARED SYMBOLIC EVALUATION — OPCOUNT CONDITION EXACT, SAVING STILL NAMED

Commit dc564f59. DISCHARGED: `symbolicOpCount` definition
(per-spec monomial restriction work + one full pass),
`symbolicOpCount_le` (`= 2^{n-|I|}·Mtot + 2^n` via
`spec_card_nat`), `symbolicOpCount_le_of_mons` (conditional
on monomial-count bound `M`). Analysis: saving form
`2^{n-n^{ε/100}}` would need `log2 M ≲ |I| - n^{ε/100}`
(named family input, `|I| = k ~ n^{ε/10}`); our exact polys
(`M ≤ 3·2^{2h}`) are false-shaped for it. Paper Lemma 5.3's
mechanism is collective summation over Thm 5.2 choices
`a(z,r)` over gate-output patterns, not monomial sharing —
`lemma53_saving` remains named with that exact missing
mechanism. Combined with Stage 2: even with `(D,M)` family
bounds, `lemma53_saving` needs the collective-summation
construction, not just op-count sharing.

## REMAINING NAMED FIELDS (verbatim)

- `MintHypD.sens_bound` — only at trivial exponent
  discharged (`sens_bound_trivial_at`); paper-shape
  sensitivity is moot given the `2^{2k}` averaging loss.
- `MintHypD.errBad_tendsto` — REFUTED at trivial sensitivity
  under gap condition; at faithful shapes needs Thm 4.5
  selection (named).
- `MissingLemma_Transform32_v2` — unrestricted O(1) reading
  REFUTED (`maj_degree_lower`); paper-subclass reading named.
- `FastEstimateHyp.opCount_bound` — discharged exactly
  conditional on `(D,M)` family bounds
  (`transformOpCount_le_of_deg_count`, mint_04); at paper
  shape named.
- `FastEstimateHyp.lemma53_saving` — named (collective
  summation mechanism unformalized).

## DOPPLER FIELDS

- N_before (mint_04 after): 2 (O(1)-degree clause; faithful
  bad_bound + exponent_saving residues).
- N_after: 2, sharpened to refutations/conditions:
  (a) Transform32_v2 unrestricted reading REFUTED with proof
  (residue = paper-subclass statement only);
  (b) averaging `errBad_tendsto` REFUTED at trivial
  sensitivity (exact gap `2^{2k}` recorded); `lemma53_saving`
  + `opCount_bound` remain conditional on named family
  fields with exact discharge conditions stated.
- net shift: 2 to 2 (term count unchanged; two residues
  converted from unnamed gaps to proved refutations/conditions).
- depth: text depth 1 (no new extraction; records at HEAD).
- error_named: Thm 4.5 "at least …" tail truncated;
  Lemma 5.3/Thm 5.2 mechanisms beyond fragments parameterized
  only; majority lower bound is for the one-hot indicator
  shape (gates over `Fin h × Fin 2` evaluated on one-hot
  inputs), not a claim about the paper's internal 1hotSUM
  definition.

## COMMITS

- 23683bfc sens trivial bound + errBad refutation (EXIT=0).
- 5e98b4c6 degree lower bound (EXIT=0).
- dc564f59 symbolic shared evaluation (EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
