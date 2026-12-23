# Loop frontierb3b_mint_06: joint fiber selection + width-bounded subclass transform

DECIDES: (1) whether joint `(I,w)` fiber counting beats the
mint_04 pivotal-pair averaging (removing the `2^{2k}` loss)
and what bad-bound it proves at paper parameters;
(2) the exact subclass on which the O(1)-degree transform
clause holds in our one-hot shape, vs the mint_05 lower bound.
HOURS: three staged Lean builds via the serialized slot, this
record, pathspec commits.
PRIOR CASE: mint_05 (ff2f152d): trivial sensitivity refuted
`errBad_tendsto` from averaging; majority degree lower bound
`≥ h-1`; symbolic sharing conditional.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim. Conditional results
list their named fields verbatim.

HEAD at room start: ff2f152d (mint_05 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx.

## STAGE 1: JOINT FIBER SELECTION (DISCHARGED COUNTING; EO NAMED)

Commit 6034f07f. Definitions: `weightOutside` (outside weight
`B_I(z)`), `posWeightIn`/`negWeightIn`/`absWeightIn`,
`FmaxSpec` (largest `B_I`-fiber over specs), `gateBadSpecs`.
DISCHARGED theorems:
- `sum_split_weight`, `inside_sum_bounds`: column sums lie in
  `[B_I + N_I, B_I + P_I]`.
- `absWeightIn_cast`: `P_I - N_I = ∑_{j∈I}|w_j|`.
- `gateBadSpecs_le`: `gateBadSpecs g I ≤ W_I · FmaxSpec g I`
  (bad specs have `B_I` in an interval of `W_I` integer
  values; each fiber ≤ FmaxSpec). NOTE: interval count is
  exactly `W_I` (found off-by-one during development; the
  `+1` form is false).
- `exists_good_partition_fiber`: ∃`I`, `|I|=k`, with
  `badSpecs·(B+1)·C(n,k) ≤ ∑_{I'}∑_g W_{I'}(g)·FmaxSpec g I'`
  (joint `(I,w)` averaging + Markov over specs; no `2^k`
  extension factor — specs, not full assignments).
- `exists_good_partition_eo` (CONDITIONAL on named `heo`):
  given ∀`g I`, `W_I(g)·FmaxSpec g I ≤ eoBound`, some `I`
  has `badSpecs·(B+1) ≤ 2h·eoBound`.
Non-vacuity computation (record): fraction
`≤ 2h·eoBound/((B+1)·2^{n-k})`. Unit weights + Sperner:
`eoBound ≈ (k+1)·C(n-k,⌊(n-k)/2⌋) ≈ (k+1)2^{n-k}/√(n-k)`,
fraction `≈ 2h(k+1)/((B+1)√(n-k)) ~ n^{-2ε/5}` at paper
parameters (`S~n^{2.5-ε}`, `B~n^{2-ε/2}`, `k~n^{ε/10}`) —
NON-vacuous, and the `2^{2k}` loss of mint_04/05 is gone.
General weights: `eoBound ≤ (W_I+1)·C(n-k,·)·2^{zeros}`
via sign-flip + antichain (Sperner not formalized — no
Sperner file in local Mathlib tree checked); with
`W_I ≤ k·Wmax`, fraction `≲ 2h·k·Wmax/((B+1)√n)`, vacuous
unless `Wmax` is `O(1)`-scale at paper exponents
(`2h·k·Wmax/((B+1)√n) ~ Wmax·n^{-2ε/5}`).
Verdict: gated bad_bound form DISCHARGED conditional on
`heo` (exact EO fiber statement); counting itself needs no
sensitivity hypothesis. Fragment basis as mint_04 (Thm 4.5
tail truncated; search runtime `2^{n/2+o(n)}` unmodelled).

## STAGE 2: WIDTH-BOUNDED SUBCLASS TRANSFORM (DISCHARGED RESTRICTED)

Commit 0c55934a. Predicate (minimal for our shape, labelled
UNGROUNDED-MINTING-TARGET identification with paper SYM
subclass): `BoundedWidth b C ↔ h ≤ b`. DISCHARGED:
`transform_degreeBound_of_width` (degree + index-card
≤ `2b`), `transform_v2_of_boundedWidth` (restricted
`Transform32_v2` clause: eval preserved + bounds),
`transformOpCount_of_boundedWidth` (`≤ 3M(2b+1)` given
monomial-count family bound `M`). Boundary compatibility
with mint_05: majority `h=2^m+1` needs degree `≥ h-1`, so
for `2b < h-1` it lies outside `BoundedWidth b` — the
predicate excludes exactly the lower-bound family at large
`h`; no contradiction (lower bound is `h-1 ≤ D ≤ 2b` inside).

## STAGE 3: COMPOSITION (commit 2dca1492)

`capp12_gated_of_boundedWidth`: conjunction of gated
accuracy (`gated_accuracy_of_fastD`, mint_04 MintHypD),
subclass op-count bound (from monomial-count family
hypothesis `hmons`), and `exponent_saving_of_fast`
(mint_03). Ungated `CappThrThr12Hyp` still not assembled
(dichotomy, mint_03).

## REMAINING NAMED FIELDS (verbatim)

- `heo` (Stage 1 hypothesis): `∀ g I, W_I(g)·FmaxSpec g I ≤ eoBound` — Erdős–Littlewood–Offord/Sperner fiber bound, not formalized.
- `MintHypD.sens_bound` — trivial exponent only (mint_05).
- `MintHypD.errBad_tendsto` — refuted at trivial sensitivity; needs Thm 4.5-strength selection (fiber route gives the Nat bound; `o(1)` decay at paper params follows from `heo` at unit weights per computation above, but as a field it remains named in MintHypD).
- `FastEstimateHyp.opCount_bound` — discharged on subclass from `hmons` (monomial-count family bound, named hypothesis of Stage 3 theorem); at paper shape named.
- `FastEstimateHyp.lemma53_saving` — named (collective summation mechanism).
- `MissingLemma_Transform32_v2` — paper-subclass reading only (unrestricted refuted mint_05; width-bounded reading discharged Stage 2).

## DOPPLER FIELDS

- N_before (mint_05 after): 2 (O(1)-degree clause; faithful
  bad_bound + exponent_saving residues).
- N_after: 2, sharpened: (a) transform clause DISCHARGED on
  `BoundedWidth` subclass (residue = identification of paper
  subclass predicate, UNGROUNDED); (b) bad_bound counting
  DISCHARGED in fiber form with exact EO hypothesis `heo`
  (non-vacuous at unit weights by computation; general
  weights need `Wmax` control in `heo`).
- net shift: 2 to 2 (residues now: predicate identification +
  EO fiber bound + lemma53 mechanism, each exact).
- depth: text depth 1 (no new extraction).
- error_named: Thm 4.5 tail truncated; Sperner/EO not in
  local Mathlib (checked: no Sperner.lean at expected path);
  `BoundedWidth` identification with paper SYM subclass is
  UNGROUNDED-MINTING-TARGET; exponents parameterized only.

## COMMITS

- 6034f07f fiber counting selection (EXIT=0).
- 0c55934a width-bounded subclass transform (EXIT=0).
- 2dca1492 gated subclass composition (EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
