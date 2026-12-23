# Loop frontierb3b_mint_07: EO fiber bound discharged on bounded weights + weighted size verdict

DECIDES: (1) the EO fiber hypothesis `heo` from mint_06 —
proved bound with explicit `eoBound`, or exact subclass
restriction; (2) whether a weighted size gate helps or hurts
(double-edged: weight magnitude vs gate count).
HOURS: three staged Lean builds via the serialized slot
(+ one `lake build` of the stale LYM module), this record,
pathspec commits.
PRIOR CASE: mint_06 (b7fa8b1e): fiber counting discharged,
`heo` named; `BoundedWidth` subclass transform discharged.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional lower
bound, no unconditional fast-CAPP claim.

HEAD at room start: b7fa8b1e (mint_06 tip), checked via git
log. Builds via wrapper (owner frontierb3b-mint), EXIT=0 per
stage, standard trio, 0 sorryAx. Note: importing
`Mathlib.Combinatorics.SetFamily.LYM` required a one-module
`lake build` first (stale olean under current toolchain);
Sperner located by grep: `IsAntichain.sperner` (LYM.lean:238),
quoted in Stage 1 below.

## STAGE 1: EO DISCHARGE ON BOUNDED WEIGHTS (DISCHARGED, gate-dependent form)

Commit 2d777fe7. DISCHARGED components:
- Sign-flip reduction (`flipSpec`, `weightOutside_flip`,
  `FmaxSpec_eq_FmaxSpecAbs`): fibers of signed outside weight
  equal fibers of absolute outside weight (constant shift
  `negConstOutside`).
- `fiberAbs_card_le`: absolute-weight fiber
  `≤ 2^{zeros} · C(m', ⌊m'/2⌋)` — supports form an antichain
  in `Finset {j // j ∈ suppOutside}` (positive weights:
  strict inclusion ⇒ strictly larger sum), Sperner via
  Mathlib `IsAntichain.sperner`
  (`#𝒜 ≤ C(Fintype.card α, ⌊card α/2⌋)`, LYM.lean:238-249,
  used at `α = {j // j ∈ suppOutside g I}`, card `= m'`);
  fiber restricted to support patterns, zero-weight coords
  free (`2^{zeros}` via restriction injection).
- `absWeightIn_mul_FmaxSpec_le`: on `BoundedWeight W0`,
  `W_I(g)·FmaxSpec g I ≤ (|I|·W0)·(2^{zeros}·C(m',⌊m'/2⌋))`.
- `heo_of_boundedWeight`: uniform form
  `≤ (|I|·W0)·2^{n-|I|}·C(n-|I|,⌊(n-|I|)/2⌋)` (zeros ≤ n-|I|,
  `m' ≤ n-|I|`, `Nat.choose_le_choose` +
  `Nat.choose_le_middle`).
- `exists_good_partition_eoOf_of_gates`: gate-dependent EO
  instantiation of the fiber existence theorem.
Verdict on `heo`: DISCHARGED on the `BoundedWeight W0`
subclass in gate-dependent form; the uniform form is
discharged but fraction-vacuous at paper parameters (extra
`2^{n-|I|}` from `2^{zeros}` bound). Non-vacuity recomputed
(gate-dependent form): fraction
`≤ 2h·k·W0·2^{zeros}C(m',⌊m'/2⌋)/((B+1)·2^{n-k})`
`= 2h·k·W0·C(m',⌊m'/2⌋)/((B+1)·2^{m'})`
`≈ 2h·k·W0/((B+1)·√m')` (central binomial ~ `2^{m'}/√(πm'/2)`):
at paper parameters with `m' ~ n`, `W0 = O(1)`:
`~ n^{2.5-ε}·n^{ε/10}/(n^{2-ε/2}·√n) = n^{-2ε/5}` — recovers
mint_06's unit-weight shape. Small-`m'` gates remain the
residue Thm 4.5's search handles (partition choice can also
be read through this fiber form — the minimizer existence is
already `C`-dependent).

## STAGE 2: WEIGHTED SIZE GATE (DISCHARGED VERDICT: NO Wmax CONTROL)

Commit f3bf95a6. Minimal weighted measures (UNGROUNDED
beyond gate count; Cor 6.2 says "gates"):
`wsizeOf1 g = 1 + ∑_j (log2|w_j| + 1)`, `wsizeOf C` sum over
all gates + output weights + 2. DISCHARGED:
`natAbs_lt_two_pow_wsizeOf1`,
`natAbs_lt_two_pow_wsizeOf_left` (weights `< 2^{wsizeOf}`),
and the decisive counterexample
`exists_large_weight_wsizeOf1`: weighted size `≤ S` allows
weight `2^{S-2}` — paper-regime weighted gate
(`S ~ n^{2.5-ε}`) still permits exponential `Wmax`, so
weighted size does NOT force `Wmax = O(1)`. Hence `eoBound`
must not depend on `Wmax` exponentially (it doesn't in
Stage 1: only the `BoundedWeight W0` predicate, parallel to
`BoundedWidth`, controls it — polynomial `W0` is a genuine
subclass restriction, recorded).

## STAGE 3: COMPOSITION (commit d6fca113)

`capp12_gated_of_eoOf`: gated accuracy + EO-form bad-bound
existence on the bounded-weight subclass + subclass
op-count + saving shape. Remaining named fields verbatim:
`MintHypD.sens_bound` (trivial exponent only),
`MintHypD.errBad_tendsto` (refuted at trivial sensitivity;
fiber-route `o(1)` decay at paper params is the computation
above, as a field still named), `FastEstimateHyp.lemma53_saving`,
monomial-count family bound `hmons` (inside opCount_bound
discharge), EO uniform form (gate-dependent form discharged).

## DOPPLER FIELDS

- N_before (mint_06 after): 2 (O(1)-degree clause; faithful
  bad_bound + exponent_saving residues).
- N_after: 2, sharpened: (a) transform clause discharged on
  `BoundedWidth` subclass (mint_06), predicate identification
  still UNGROUNDED; (b) `bad_bound` discharged in fiber/EO
  gate-dependent form on `BoundedWeight` subclass
  (non-vacuous at unit weights by computation), residue =
  `errBad_tendsto` decay + `lemma53_saving` mechanism +
  subclass identifications.
- net shift: 2 to 2 (residues exact; EO hypothesis converted
  from named to discharged-on-subclass).
- depth: text depth 1 (no new extraction; Mathlib LYM file
  read in-tree: `IsAntichain.sperner` LYM.lean:238).
- error_named: Sperner central-binomial `√` form used only in
  record computation (Lean bound keeps exact `C(m',⌊m'/2⌋)`);
  weighted-size measure minimal/UNGROUNDED beyond gate count;
  `BoundedWeight`/`BoundedWidth` identifications with paper
  subclasses UNGROUNDED-MINTING-TARGET.

## COMMITS

- 2d777fe7 EO discharge on bounded weights (EXIT=0).
- f3bf95a6 weighted size gate (EXIT=0).
- d6fca113 capped composition (EXIT=0).
- This record commit. Explicit pathspecs only; sister WIP
  and mint_02 autostashes untouched.
