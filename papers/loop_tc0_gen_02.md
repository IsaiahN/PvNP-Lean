# Loop tc0_gen_02: TC0 open-math manufacture, cluster C2''+C4''+C8'' (records only)

Scope label: P VS NP VERDICT chain item B3c, manufacture round on
the round-3 frontier cluster C2''+C4''+C8''. Generated candidate
shapes only, tested candidate-internally. No P=NP claim, no
P!=NP claim, no general lower-bound claim, no algorithm
existence claim anywhere below. Counterexample families below
refute named maps (naive clip, proportional scaling, uniform
quantization, product law) on named shapes; they are not
claims about all algorithms.

DECIDES:     if a polynomial-weight blockwise weighting (cap
  B = n^a, DP table Wc+1) or a block decorrelation mechanism
  keeps acceptance bias o(1) forall (d,c) under opened-only
  support, record a conditional survivor with hypotheses
  named; else record the exact failing terms and refine
  C2''/C4''/C8''.
HOURS:       two candidate families, minimum two rounds on the
  top candidate (A), one structural zoom on B; numeric
  verification of the finite-n trends by brute-force DP in
  room; no Lean edits, no build (records only, brief).
PRIOR CASE:  loop_tc0_candidates_03 (round 3: C2' blockwise
  identical-weight weighting bias 0 at DP cost W+1 = 2^n on
  exponential weights, fixed moment order bias delta_r > 0;
  unweighted bias in banked mean-gap form 0.1; weighted form
  needs correlated pattern counts 2^{h1} under
  MissingLemma_MidWireRestrictionHyp /
  MissingLemma_MiddleDecorrelationHyp); frontier kernel
  FrontierTC0Shadow.lean fields read this round, untouched.
ANALOGUE:    n/a (generated shapes against banked exact terms,
  as in rounds 1-3).
LIMIT:       forall d >= 1, forall c, uniform saving; a pass
  at fixed cap exponent a, fixed block size b, or on a
  support-restricted stratum is recorded as such, never as a
  quantifier pass.

QUESTION: can middle-wire pattern weighting be made
polynomial-weight (cap or quantization before pattern DP), or
can block patterns be made provably near-independent by a
restriction mechanism, without a Theta(1) acceptance bias?
DOMAIN CENSUS:
  R: arity 3 (circuit, cap/block parameter, acceptance
  probability) ; symmetry: input bits exchangeable within a
  block only under identical weights, thresholds ordered by
  sorting ; scale: one block, one layer, then depth d by
  padding.
  - board: actors layer-1 THR gates and top THR gate /
    currency pattern probabilities / anchor the weighted sum S.
  - record: actors this record and FrontierTC0Shadow fields /
    currency named MissingLemma_* terms / anchor file text.
  - union: blockwise weighting intersect decorrelation =
    the product-of-block-patterns estimator, own loop below
    (A supplies block laws, B supplies the independence step).
  - order (dependency): weight range W (C4'') before block
    pattern cost (C2''), pattern correlation (C8'') before
    any product-law error claim.

## TETHER (primary, verbatim, basis opened in rounds 1-3)

- Fig 6 :32 "An instrument is not built from a description. It
  is improved from a worse instrument already returning
  something." Use: each round improves the exact round-3
  instrument (exact block weights, W+1 table) at its named
  residual term (the table).
- Fig 8 :40-41 "Underivable-in-principle and
  unreachable-at-this-budget are different facts, and they
  issue different instructions." Use: map refutations below
  are budget facts inside named strata (fixed maps), kept
  apart from general claims, which are not made.
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM".
  Use: proposed MissingLemma fields in the Kernel note are
  stated as ordinary terms in this record only.

## WORLD (opened only, banked rounds 1-3, nothing added)

Same six items as round 3: Tier B abstract shape;
deterministic user-supplied Thm 1.2 shape; Tier A decision
only, counting open; AC0 switching row silent on THR;
Razborov Claim 4 over F2; Williams slides Tier C open.
All derivations below are labelled candidate-internal.
Steps without support there are UNGROUNDED with
MissingLemma_* names. No new source is cited this round.

## ROUND-3 FRONTIER (exact texts, loop_tc0_candidates_03 STOP)

> - C2'' Blockwise decorrelation: exact block weights give
>   bias 0 on identical-weight blocks at DP cost W+1 (2^n on
>   exponential weights, C4''), and delta_r > 0 bias at every
>   fixed moment order r < fan-in. Next census: pattern
>   weights for general (non-identical) blocks at sub-2^n
>   cost, or a bias notion vanishing on nested thresholds.
> - C4'' Weight bound: still skeleton-bound only
>   (MissingLemma_WeightBoundHyp); load-bearing in C1''
>   (class finiteness), C2'' (W table), C3'' (group count).
> - C8'' Correlated middle variables: binding in R1 cheap
>   potential (covariance drop = bias 0.1), C2'' (block
>   patterns), C3'' (constraint alphabet growth).

Note on the banked 0.1 term (candidate-internal check, this
round): in the round-2/3 nested shape the mean of the gate
marginals is 0.6 against a majority threshold fraction 0.5,
so 0.1 is the mean-gap term. The acceptance-probability bias
of the product law (gate marginals treated as independent,
top MAJORITY evaluated) is stronger: Pr[Maj of m independent
Bern(0.6)] -> 1 against true 1/2, acceptance bias -> 0.5
(numeric: m = 101 gives 0.979, bias +0.479; section B-R2).
Both forms are Theta(1); the refusal is unchanged, and the
acceptance form is the one computed below.

## COMMON SETUP (candidate-internal)

One block: inputs x uniform in {0,1}^n, layer-1 gates
y_j = 1[S >= t_j], S = w.x, thresholds nested (sorted).
The pattern is a function of the cell of S among the
thresholds. A top gate with positive weights fires iff
S >= t_(k) for a single order statistic t_(k); the top
MAJORITY is the case k = (m+1)/2. Depth d > 2 padding: copy
layers (each wire copied by a THR gate of weight 1,
threshold 1) embed any depth-2 example at any d >= 2 with
acceptance and bias unchanged, so depth-2 counterexamples
below are forall-d counterexamples for the named maps.

Three explicit families, reused in both candidates:
- F_exp(n): w_j = 2^{j-1}, S uniform on {0,...,2^n-1}.
  Thresholds spread as t_j = floor(j * 2^n / (m+1)),
  j = 1..m. Pr[S >= t] = 1 - t/2^n exactly.
- F_domtail(n): w = (2^{n-1}, 1, ..., 1), tail T =
  sum_{j>=2} x_j ~ Bin(n-1, 1/2), W = 2^{n-1} + n - 1.
  Threshold t* = 2^{n-1} + s with s = ceil((n-1)/2):
  Pr[S >= t*] = Pr[x_1 = 1 and T >= s]
  = (1/2) Pr[Bin(n-1,1/2) >= s] -> 1/4.
- F_nested(n,m): F_exp weights, thresholds at quantiles
  with marginals spread in [0.4, 0.6] (banked shape: mean
  marginal 0.6, median threshold at median S, true top
  MAJORITY acceptance 1/2).

Clipping: w_j^B = min(w_j, B), cap B = n^a, a fixed.
Wc = sum_j w_j^B <= nB = n^{a+1}; DP table Wc+1 entries,
polynomial for fixed a. Quantization: w_j^Q =
round(w_j * P / W) with target range P = n^a, table P+1.

## CANDIDATE A (top candidate): bounded-weight blockwise weighting

DECIDES: if clipping or quantization at B = n^a (any fixed
a), with a threshold map computable from the clipped weights
and the original thresholds alone, keeps top-gate bias o(1)
on F_exp and F_domtail, adopt it; else zoom from numeric
dial (cap, block size) to the structural map (quantile
recalibration) and record its cost term.

### A-R1 (dial: cap B = n^a, block size b, three threshold maps)

Exact block DP on clipped weights costs O(n * Wc) per block.
Block-size dial: partitioning inputs into blocks of size b
makes each block-sum range <= 2^b * maxweight-in-block, but
the gate pattern is a function of the vector of block sums;
exact aggregation over the product of block ranges is
(2^b)^{n/b} = 2^n worst case (round-3 term, unchanged), and
the clipped scalar S_B law is independent of b. So b dials
the exact cost only, never the clipping bias terms below.

Map 1, identity thresholds (t_j^B = t_j). On F_exp with top
MAJORITY: median threshold t_med ~ 2^{n-1}, while
max S_B = Wc <= n^{a+1} < 2^{n-1} for n large at every fixed
a. Every gate with t_j > Wc is identically 0 under clipping;
their fraction tends to 1 (thresholds spread over
[0, 2^n]). Clipped majority acceptance = 0 eventually.
True acceptance Pr[S >= t_med] -> 1/2. Exact bias term:
bias -> 1/2 (eventually exactly 1/2 - O(2^{-n}) from the
uniform law). FAIL check 2, exact term 1/2.

Map 2, proportional scaling (t_j^B = t_j * Wc / W, real
thresholds). On F_exp MAJORITY (median threshold at W/2):
t_med^B = Wc/2, and S_B is symmetric about Wc/2
(x -> 1-x), so Pr[S_B >= Wc/2] = 1/2 + (1/2) Pr[S_B = Wc/2]
between 1/2 and 1/2 + O(n^{-1/2}) (max binomial atom of the
n-J clipped copies of B; J = number of weights below B).
Bias on MAJORITY alone -> 0. This is a shape-specific pass,
recorded as such. On F_exp with top THR at the 0.4 quantile
(at least 60% of the spread gates fire iff S >= t with
t/W = 0.4): true acceptance = 0.6 - O(2^{-n}). Clipped:
mean(S_B) = Wc/2, Var(S_B) = (1/4) sum (w_j^B)^2 <= nB^2/4,
Wc >= (n-J)B, so sd(S_B)/Wc = O(n^{-1/2}) at every fixed a,
and Chebyshev gives Pr[S_B >= 0.4 Wc] >=
1 - Var/(0.1 Wc)^2 -> 1. Exact bias term: bias -> +0.4.
Numeric DP trend (B = n, alpha = 0.4): n = 10 bias +0.144,
n = 20 +0.187, n = 40 +0.284, n = 80 +0.359, against the
limit 0.4 (computed this round by exact DP over clipped
weights). On F_domtail at t* (Map 2): t*/W = 1/2 + s/W,
t*^B = Wc/2 + s*Wc/W with 0 < s*Wc/W < 1 (Wc poly, W
exponential), S_B = B x_1 + T (tail weights 1 <= B unclipped),
so {S_B >= t*^B} = {x_1 = 1} eventually (B = n^a > n > Tmax
for a >= 1 dial; for a < 1 the same event holds with
B + T >= t*^B > T always), probability 1/2 against true
-> 1/4. Exact bias term: bias -> +0.25. Numeric: n = 101
gives true 0.270, bias +0.230, against the limit 0.25.
FAIL check 2 (forall top THR), exact terms +0.4 (F_exp
off-median) and +0.25 (F_domtail interval threshold).

Map 3, uniform quantization to range P = n^a. On F_domtail:
w_1^Q = round(P * 2^{n-1}/W) = P/2 eventually (P even dial;
odd P shifts by at most 1), w_j^Q = round(P/W) = 0 for tail
weights once P/W < 1/2. Rounded proportional threshold
round(t* P/W) = P/2 eventually (t*P/W = P/2 + O(Pn/W)).
Quantized acceptance = Pr[x_1 = 1] = 1/2 against true
-> 1/4. Exact bias term: bias -> +0.25 at every fixed a
(rounding the threshold up instead gives acceptance 0,
bias -> -0.25; either rounding direction is Theta(1)).
FAIL check 2, exact term 0.25. The mechanism is named: the
conditional tail event {x_1 = 1, T >= s} (probability 1/4)
is collapsed to a single quantized atom because resolving
the tail inside the dominant atom needs range ratio
2^{n-1}/1, exponential, against P = n^a.

Cap dial exhausted: bias terms 1/2 (identity), 0.4 and 0.25
(scaling), 0.25 (quantization) are independent of the fixed
exponent a; a must grow with n for any term to move, which
is exactly the exponential table W+1 = 2^n of round 3.
FAIL check 1 (forall (d,c), and forall a fixed), check 2.

### A-R2 (zoom, structural: quantile recalibration and tier weights)

New mechanism replacing the threshold map: choose t_j^B as
a quantile of the clipped law S_B with
Pr[S_B >= t_j^B] = Pr[S >= t_j] (marginal-preserving
recalibration). Claim computed on F_exp: bias -> 0 for any
fixed top THR. Proof shape: sorted thresholds make the
pattern a function of the S-cell; a positive-weight top THR
event is a single cell tail {S >= t_(k)}, and a signed top
THR event is a union of at most m cell intervals; each
boundary cell probability is preserved up to the S_B atom
at t_j^B, max atom O(n^{-1/2}) on F_exp (binomial atom of
the clipped copies), so total bias <= 2m * O(n^{-1/2}),
o(1) for m = poly(n) with m = n gates and B = n^a, a >= 1.
Single-block, single-layer, F_exp only: check 2 PASS on
this shape. This answers the round-3 bias term on this
shape at polynomial DP cost for the clipped table.

Refusal moves, exactly, to the recalibration cost and the
quantifier. (i) Recalibration needs p_j = Pr[S >= t_j] for
every j: the CDF of the original weighted sum at m points.
Exact cost is the original DP, table W+1; on the
exponential dial W = 2^n - 1, term 2^n (round-3 exact term,
reproduced). No poly-time computation of these marginals
from the clipped weights alone is given, and Maps 1-3 are
the computable-from-clipped-data maps tested: each fails
check 2 above. Named step:
MissingLemma_ClippedQuantileHyp (quantile recalibration at
poly cost from clipped weights, forall blocks); also
subsumed by MissingLemma_MidWireRestrictionHyp for the
pattern weights themselves. Check 3 FAIL UNGROUNDED; check 4
FAIL exact term m*(W+1) = 2^n on the exponential dial.
(ii) Multi-block joint: recalibration preserves each
block's marginals, not the joint law of block patterns
under a shared input sum across blocks with different
weight vectors; F_nested patterns across two weight vectors
on the same inputs are comonotone in neither scalar, and no
cell-preservation argument applies. Check 1 FAIL (identity
of weights within the block and single-block are
restrictions; the forall statement is the named lemma).
(iii) Tier/adaptive quantization zoom within R2: keep the
dominant weight at unit resolution and the tail at unit
resolution (e.g. w' = (P-n, 1, ..., 1) on F_domtail)
preserves threshold events exactly on F_domtail because w
is superincreasing there. On F_exp the same tiering is the
top-bits truncation, bias O(n^{-a}) at scaled thresholds,
a pass on that shape. But the tiering rule is a function of
the weight spectrum (superincreasing or geometric spectra
only); on equal weights (w_j = 1 forall j, W = n already
poly, no clipping needed, bias 0 at cost W+1) and on mixed
spectra with no dominant tier separation, no tier rule with
poly range is stated. Fixed-spectrum restriction: FAIL
check 1. A-R2 verdict: bias term answered on F_exp single
block, refusal relocated to m*(W+1) recalibration cost and
the forall quantifier. Stratum statement (candidate-internal,
named maps only, not a general bound): every threshold map
among {identity, proportional, uniform quantization,
quantile, tier} either has a computed Theta(1) bias term
(1/2, 0.4, 0.25, 0.25 above) or needs the original marginals
at cost W+1, or is spectrum-restricted.

Recurrence (A, depth): T_d(n) <= T_{d-1}(m) + O(n*Wc) per
block layer, K <= s = n^c blocks: T_d <= K*T_{d-1} + poly
at fixed (a,c,d), inside Tc0RuntimeShape only as a
fixed-shape pass; quantile recalibration adds m*(W+1) at
the first clipped layer, failing check 4 on the exponential
dial at every d >= 2. Error composition: depth-2 bias terms
above persist to all d >= 2 by copy padding (amplification
exactly 1); no contraction is claimed or needed.

## CANDIDATE B: decorrelation mechanism on middle wires

DECIDES: if a restriction mechanism makes block patterns
near-independent with total correlation error o(1) forall
circuits, adopt the product-of-block-patterns estimator;
else name the independence hypothesis, compute its error
over blocks, and refute it on a named family if false.

### B-R1 (disjoint-support blocking: exact stratum)

Mechanism: partition layer-1 gates by input support; blocks
whose supports are pairwise disjoint have exactly
independent patterns (functions of disjoint independent
input sets), so the product law over blocks is the joint
law: bias 0, total correlation across blocks 0. Cost per
block: enumerate input assignments of the block support,
2^b for support size b; poly for b = a log2 n; or DP over
distinct block sums, at most 2^b values. This stratum
passes checks 2 and 4 as stated. It fails check 1: gates
whose support crosses blocks, or exceeds b, are excluded,
and F_nested (every gate depends on all n inputs) is in the
forall class. The independence claim as a forall statement
is named MissingLemma_BlockPatternIndependenceHyp
(fields in Kernel note) and is false without the support
hypothesis (B-R2). Check 3: disjoint-support independence
is candidate-internal elementary probability, recorded as
such; it supports no forall step. Verdict: stratum PASS,
forall FAIL checks 1 and 3.

### B-R2 (zoom: random input restriction + product law; refutation)

Mechanism tested: fix each input independently with live
probability p in (0,1] (or hash gates/inputs into blocks),
then treat block patterns as independent (product of
marginals). Independence claim (named):
MissingLemma_BlockPatternIndependenceHyp: for the blocks
of any depth-d circuit, sum over cross-block pairs of
I(y_i; y_j) = o(1) and TV(joint pattern law, product of
block marginals) = o(1), simultaneously forall (d,c).
Computed on F_nested (any live p > 0: restricted gates are
still nested in the live sum S_live, a common scalar, so
patterns remain comonotone functions of one variable):
- Total correlation: TC = sum_j H(y_j) - H(pattern).
  Marginals in [0.4,0.6] give H(y_j) >= h(0.4) = 0.971 bits;
  pattern determined by the S_live cell, at most m+1
  values, H(pattern) <= log2(m+1). TC >= 0.971m -
  log2(m+1) = Theta(m), not o(1). Exact term Theta(m).
- Pairwise term: duplicate thresholds at p = 0.6 give
  y_i = y_j a.s., I(y_i; y_j) = h(0.6) = 0.971 bits per
  pair; sum over cross pairs = Theta(m^2). Any bound of
  TV via sum of cross-block mutual informations is
  Theta(m^2) here, vacuous.
- TV distance: joint law supported on <= m+1 monotone
  patterns; product law (p_j = 1/2 dial) mass on monotone
  patterns <= (m+1) * 2^{-m} -> 0. TV >= 1 - (m+1)2^{-m}
  -> 1. Numeric: m = 20 gives TV >= 1 - 2.0e-5.
- Acceptance bias: banked mean-marginal 0.6 shape, top
  MAJORITY: product acceptance Pr[Maj Bern(0.6)^m] -> 1
  (m = 101: 0.979) against true 1/2, acceptance bias
  -> 0.5 (mean-gap form 0.1, quoted above). With
  p_j = 1/2 dial and top THR at 90% firing: true
  acceptance -> 0.1 (S_live above its 0.1 quantile
  threshold), product acceptance -> 0, bias -> 0.1
  Theta(1) either dial.
- No contraction to absorb this over layers: the top
  MAJORITY on the dominant-weight shape has a wire of
  influence 1 (round-2 term), and copy padding propagates
  the depth-2 bias to every d >= 2 with factor 1.
  E_d = Theta(1), not o(1): FAIL check 2 exact terms
  TC Theta(m), TV -> 1, bias -> 0.5 / 0.1.
Runtime of the product estimator itself is poly (sum of
block enumerations), so check 4 PASS for the estimator as
priced; the exact joint alternative costs 2^m patterns
(round-2 term 2^{h1}, reproduced). Independence claim is
therefore REFUTED on F_nested, not merely ungrounded:
MissingLemma_BlockPatternIndependenceHyp as a forall
statement is false; its support-restricted form (B-R1) is
the surviving stratum statement. Zoom back to B-R1 when
the mechanism is named honestly (support hypothesis as a
hypothesis, not derived).

## GROUND-TEST TABLE (this round)

1 forall (d,c) uniform; 2 error o(1) after d levels
(error composition incl.); 3 gate behaviour, opened-only;
4 runtime recurrence in d; 5 kernel-shape statement
(record-only proposals; file untouched, see Kernel note).

- A-R1 identity clip (B = n^a): 1 FAIL; 2 FAIL bias -> 1/2
  MAJORITY F_exp (dead thresholds t_j > Wc); 3 FAIL
  (refuted as forall map; no opened support);
  4 PASS table Wc+1 <= n^{a+1}+1 at fixed a;
  5 shape PASS-proposed (MissingLemma_BoundedWeight
  BlockWeightingHyp, record only, not bound).
- A-R1 proportional scaling: 1 FAIL; 2 PASS-on-MAJORITY
  F_exp (bias -> 0, symmetry) / FAIL bias -> +0.4
  off-median F_exp, -> +0.25 F_domtail; 3 FAIL as above;
  4 PASS at fixed a; 5 shape PASS-proposed (same field).
- A-R1 uniform quantization (P = n^a): 1 FAIL; 2 FAIL
  bias -> 0.25 F_domtail (either rounding direction);
  3 FAIL; 4 PASS table P+1; 5 shape PASS-proposed.
- A-R2 quantile recalibration: 1 FAIL (single block,
  identical weights, F_exp spectrum); 2 PASS on F_exp
  single block (bias <= 2m * O(n^{-1/2})); 3 FAIL
  UNGROUNDED MissingLemma_ClippedQuantileHyp (subsumed
  by MissingLemma_MidWireRestrictionHyp); 4 FAIL exact
  term m*(W+1) = 2^n on exponential dial; 5 shape
  PASS-proposed (MissingLemma_ClippedQuantileHyp fields,
  record only).
- A-R2 tier quantization: 1 FAIL (superincreasing /
  geometric spectra only; passes F_domtail and F_exp
  shapes, bias 0 / O(n^{-a})); 2 PASS on those shapes;
  3 FAIL forall; 4 PASS those shapes; 5 shape
  PASS-proposed (same quantile field family).
- B-R1 disjoint-support blocks: 1 FAIL (support
  hypothesis excludes F_nested); 2 PASS bias 0, TC
  across blocks 0 on the stratum; 3 PASS-on-stratum
  candidate-internal independence, FAIL forall
  (MissingLemma_BlockPatternIndependenceHyp);
  4 PASS 2^b per block at b = a log2 n; 5 shape
  PASS-proposed (independence field, record only).
- B-R2 restriction + product law: 1 FAIL; 2 FAIL
  TC >= 0.971m - log2(m+1), TV >= 1 - (m+1)2^{-m} -> 1,
  bias -> 0.5 (0.6-marginal MAJORITY) / 0.1 (90% THR),
  persisted to all d by padding, influence 1 no
  contraction; 3 FAIL, claim refuted on F_nested (not
  merely ungrounded); 4 PASS product pricing / FAIL
  exact joint 2^m; 5 shape PASS-proposed (independence
  field stated, now known false forall).

Check 5 global note: FrontierTC0Shadow.lean untouched this
round (brief: records only, propose fields in record). No
candidate passes check 3 at forall level, so no field is
proposed as bound; binding a refuted forall field would
misstate the round (round-3 Kernel note convention).

## KERNEL NOTE (record-only proposed fields, no Lean edits)

Proposed, not bound, in FrontierTC0Shadow style (mirrors
MissingLemma_MidWireRestrictionHyp lines 123-131 and
MissingLemma_MiddleDecorrelationHyp lines 148-155 there):

- MissingLemma_BoundedWeightBlockWeightingHyp: fields
  clipWeights (Circ -> weights capped at cap n^k),
  thresholdMap, err, runtime, fast (Tc0RuntimeShape),
  err_tendsto_zero, accurate (forall C,
  |estimate C - acceptProb C| <= err (inputLen C)),
  plus capBound: forall C, Wc C <= (inputLen C)^k.
  Status: accurate field REFUTED for identity,
  proportional, and uniform-quantization maps by
  F_exp/F_domtail above; open only for a map not named.
- MissingLemma_ClippedQuantileHyp: fields quantileMap,
  err, runtime, fast, err_tendsto_zero, accurate, plus
  marginalsCost bound. Status: accurate on F_exp single
  block (computed), runtime/marginals field UNGROUNDED,
  subsumed by MissingLemma_MidWireRestrictionHyp.
- MissingLemma_BlockPatternIndependenceHyp: fields
  blocks, err, crossMutualInfoBound (sum of cross-block
  I(y_i;y_j) <= err), tvBound (TV(joint, product of block
  marginals) <= err), err_tendsto_zero. Status: TRUE on
  disjoint-support stratum (err = 0 across blocks),
  FALSE forall (F_nested: cross sum Theta(m^2),
  TC Theta(m), TV -> 1).

Existing bound fields in the file already cover the
MidWireRestriction and MiddleDecorrelation forms; the three
above are refinements proposed in this record only. File
state unchanged: not edited, not built (records-only brief;
sister-room processes noted in prior rounds not disturbed).

## ITERATION LOG (dial vs zoom)

- A-R1 dial (cap exponent a, block size b, three maps):
  numeric parameter does not decide; bias terms 1/2, 0.4,
  0.25 are a-independent exact limits. Dial exhausted by
  constants, logged above with numeric trends.
- A-R2 zoom (structural: quantile recalibration replacing
  the threshold map): single-block bias answered (o(1) on
  F_exp), refusal relocates to m*(W+1) marginal cost and
  multi-block joint; tier variant recorded as
  spectrum-restricted pass. Two rounds on top candidate A
  met (R1 dial, R2 zoom).
- B-R1 mechanism (disjoint support): exact on stratum.
- B-R2 zoom (random restriction + product law): structural
  failure on F_nested, TC/TV/bias computed; zoom back to
  B-R1 form with support as named hypothesis.

## DOPPLER FIELDS (instrument per loop_doppler_retro_01 basis)

Counting rule: named open frontier terms for this cluster,
compounds counted once; route closures and spawned lemma
names listed separately so the count can be refused.
- N_before: 3 (C2'', C4'', C8'', quoted verbatim above).
- N_after: 3 (C2''', C4''', C8''', STOP below).
- Closed routes (maps refuted on named families):
  identity clip, proportional scaling forall-top,
  uniform quantization, product decorrelation forall:
  4 closed. Spawned named terms:
  MissingLemma_ClippedQuantileHyp,
  MissingLemma_BlockPatternIndependenceHyp (forall form
  refuted, stratum form retained),
  MissingLemma_BoundedWeightBlockWeightingHyp: 3 spawned.
  Net shift (closed minus spawned): +1 at route level;
  -0 at frontier-term level (3 -> 3). Read as: routes
  closed, frontier terms refined, no term discharged.
- Zoom depth: +1 (exact weights -> threshold-map stratum
  -> quantile/support strata).
- error_named: yes (every candidate ends on a quoted
  exact term: 1/2, 0.4, 0.25, m*(W+1) = 2^n, TC Theta(m),
  TV -> 1).
- Shift trajectory: flat N (3 -> 3), specificity up
  (three bias constants and three cost/correlation terms
  replace one W-table term).
- Chirp: none claimed; closures are refutations of named
  maps, not accelerations toward a forall mechanism.
- ETA: remaining forall terms (3) divided by forall
  closure rate this round (0) = unbounded, under the
  stated assumption that the rate is measured on forall
  terms only; stratum closures (4 routes) do not enter
  the rate. Triangulation: combinatorial (N flat),
  temporal (refutation rate steady), qualitative
  (error_named yes) disagree in the located way: the
  cluster narrows by refutation, not by approach.

## STOP CONDITION

No conditional survivor at check 3 (opened-only forall):
every bounded-weight map either has a computed Theta(1)
bias term on F_exp or F_domtail, or needs the original
marginals at table cost W+1, or is spectrum/support
restricted; the decorrelation claim is exact only under
disjoint support and refuted forall on F_nested. Outcome
(ii): refined frontier C2'''-C8''':

- C2''' Bounded-weight blockwise weighting: cap B = n^a
  makes the DP table polynomial (Wc+1 <= n^{a+1}+1) but
  the threshold map is the whole residual. Identity map:
  bias -> 1/2 on F_exp MAJORITY (thresholds t_j > Wc
  dead). Proportional map: bias -> 0 on F_exp MAJORITY
  (symmetry, shape pass only), -> +0.4 at the 0.4-quantile
  top THR on F_exp, -> +0.25 at t* on F_domtail. Uniform
  quantization: bias -> 0.25 on F_domtail (dominant-plus-
  tail atom collapse). Quantile recalibration: bias o(1)
  on single-block F_exp, cost m*(W+1) = 2^n on the
  exponential dial (MissingLemma_ClippedQuantileHyp,
  UNGROUNDED, subsumed by
  MissingLemma_MidWireRestrictionHyp). Tier quantization
  passes only superincreasing/geometric spectra. Next
  census: a threshold map computable in poly time from
  clipped weights alone, beating all three families
  (F_exp spread, F_domtail, F_nested), or a poly-range
  reweighting preserving every threshold event forall w.
- C4''' Weight bound: unchanged in status (skeleton-bound
  only, MissingLemma_WeightBoundHyp); clipping at n^a
  does not discharge it, since the cap introduces the
  C2''' bias terms and the quantile map reintroduces W.
  Load-bearing in C2''' (table vs bias tradeoff) exactly
  as in C2''. Next census: W <= poly for the class from
  an opened source, or the C2''' reweighting above;
  F_domtail (range ratio 2^{n-1} with conditional tail
  mass 1/4) is the named test family for both.
- C8''' Correlated middle variables: disjoint-support
  independence is exact (bias 0, cross-block TC 0) on its
  stratum only. Forall form
  (MissingLemma_BlockPatternIndependenceHyp with
  summable cross-block mutual information) is refuted on
  F_nested: TC >= 0.971m - log2(m+1) = Theta(m), cross-pair
  I sum Theta(m^2), TV(joint, product) >=
  1 - (m+1)2^{-m} -> 1, acceptance bias -> 0.5 in
  acceptance form (banked mean-gap form 0.1) for the
  0.6-marginal MAJORITY, influence 1 blocks interlayer
  contraction, copy padding carries the bias to all
  d >= 2. Next census: an independence mechanism whose
  hypothesis is derivable forall circuits (not a support
  exclusion), stated with its cross-block information
  budget as a named field, or acceptance that C8'''
  is discharged only inside the support stratum.

Tier A/B/C unchanged. No claim beyond generated shapes,
candidate-internal computations labelled as such (finite-n
DP trends computed this round: scaled-clip bias at
alpha = 0.4 for n = 10,20,40,80; product-majority values
for m = 5..101; F_domtail values for n = 11..101),
opened-source quotations, and the unchanged round-2/3
kernel state (file untouched this round).
