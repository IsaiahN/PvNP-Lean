# Loop tc0_candidates_03: TC0 candidates round 3, exact-term zooms (B3c)

Scope label: P VS NP VERDICT chain item B3c. Generated candidate
shapes only; conditional-shape survival would still name its
hypotheses. No P=NP claim, no P!=NP claim, no lower-bound
claim, no algorithm existence claim anywhere below.

DECIDES: if a v3 shape answers the exact round-2 failing term
(leaves < 2^n by construction for C1', computed bias for C2',
strictly decreasing progress measure for C3') and passes all
five ground checks, record CANDIDATE-SURVIVES-CONDITIONAL;
if the stratum itself provably cannot, record that proof as
the round result and refine the frontier.
HOURS: three v2-to-v3 zooms, minimum two rounds on C1', no
kernel rebuild (see Kernel note); held apart from results.
PRIOR CASE: loop_tc0_candidates_02 (round 2, frontier C1'-C8',
FrontierTC0Shadow EXIT=0 shape-binding only),
loop_tc0_candidates_01 (round 1 exact terms).
ANALOGUE: n/a (generated shapes against banked exact terms).
LIMIT: forall d >= 1, forall c, uniform saving; fixed-shape
or randomized-only passes are recorded as such, never as
quantifier passes.

CENSUS: round-2 frontier C1'-C8' verbatim from
loop_tc0_candidates_02 (C1' constructivity gap with three
exact terms; C2' middle-wire bias/weighted counts; C3'
relocated counting interaction; C4' weight bound field;
C5' real-degree route; C6' uniformity; C7' skeleton exists;
C8' correlated middle variables). Targets this round: C1'
(two rounds), C2', C3'. C4' enters as the W term in C2'/C3'.

## TETHER (opened watson/FIGURES_TEXT.md, cited from round-1 opening)

- Fig 6 :32 "An instrument is not built from a description. It
  is improved from a worse instrument already returning
  something." Use: each v3 shape improves the exact round-2
  instrument at its named residual term.
- Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions."
  Use: stratum proofs below separate "provably 2^n inside this
  stratum" (a bound, recorded) from "missing lemma" (named).
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM".
  Use: the C1' dichotomy is stated as a term (potential =
  estimator), so the refusal lands on a named field.

## WORLD (opened only, banked rounds 1-2, nothing added)

Same six items as rounds 1-2 (Tier B abstract shape;
deterministic user-supplied Thm 1.2 shape; Tier A decision
only, counting open; AC0 switching row silent on THR;
Razborov Claim 4 over F2; Williams slides Tier C open).
All derivations below are labelled candidate-internal.
Steps without support there are UNGROUNDED with
MissingLemma_* names verbatim.

## C1' ROUND 1-2 (minimum two rounds on the top item)

### A3v3-R1: cheap-potential single-path fixing (leaves answered)

DECIDES: if a poly-time potential with single-path fixing
(global leaves = path length, not a decision tree) keeps
total error o(1), the round-2 leaves term 2^n is answered;
else the error term becomes the refusal and we zoom to R2.

Exact shape. Potential Pot(C') for a partially restricted
circuit C': propagate mean and variance layer by layer. A THR
gate over inputs with means mu_j, variances sigma_j^2 (treated
as independent) gets output mean Phi((sum w_j mu_j - t) /
sqrt(sum w_j^2 sigma_j^2)) (Phi the normal CDF shadow),
output variance p(1-p). Estimator: fix variables one at a
time (each step evaluates 2 children, picks the child whose
Pot is closer to the parent Pot); output Pot at the root.
Runtime: n steps × 2 evaluations × poly(s,n) per evaluation
= poly(n,s) × 2n. Leaves: one path of length n by
construction. The round-2 term "leaves (2^k)^(n/k) = 2^n" is
answered: it applied to recursive-estimator potentials, not
to cheap explicit potentials. PASS check 4 at this dial.

Computed error on the round-2 counter-shape. Nested thresholds:
layer-1 gates y_j = 1[X >= t_j], X the input sum over n shared
inputs, thresholds spread with median t = median(X) and
mean_j Pr[y_j = 1] = 0.6; top gate MAJORITY of y_j. True
acceptance = Pr[X >= median] = 1/2. Pot at the root: inputs to
the top gate treated as independent Bernoulli(0.6) (means
propagated correctly, covariances Cov(y_i,y_j) dropped), so
Pot(root) = Pr[Maj of independent Bern(0.6)] -> 1. Bias =
0.1 + o(1), Theta(1), the same exact term as round 2 C2'
(unweighted middle-wire bias), now located in the covariance
drop. Fixing steps do not remove it: the estimator outputs
Pot(root); the path is a certificate attempt whose invariant
needs |Pot(child) - true(child)| contraction at every node,
and at the root that quantity is already 0.1.
FAIL check 2 exact term bias -> 0.1 on nested thresholds.
FAIL check 3: MissingLemma_CheapPotential_d (mean-variance
propagation accurate to o(1) forall depth-d circuits) is
refuted on this shape, not merely unopened-supported, for
the independent-propagation potential as stated.
Dial covariance correction: include pairwise Cov(y_i,y_j).
For layer-1 THR gates Cov needs joint probabilities
Pr[y_i = y_j = 1], a 2-gate counting problem over shared
inputs (cost per pair = exact/approximate Count_2, not poly
given in any opened source; Tier A counting open). Pairwise
correction also fails C2' below at higher order (third
pattern). Dial exhausted between R1-endpoint (bias 0.1) and
covariance endpoint (counting cost, next round's R2 form).

### A3v3-R2: stratum dichotomy (round result, not a new dial)

DECIDES: if some potential in the stratum escapes both horns,
adopt it; if every potential is either exact-at-root (cost =
the estimator problem itself) or cheap (bias on nested
thresholds), record the dichotomy as C1''s refined form.

Stratum definition (exact): deterministic estimators that
fix variables along one path (any block size, any pruning
rule), where each node value is a potential Pot(C') computed
from the restricted circuit alone, the output is Pot at the
root or at a pruned node, and correctness is argued by a
deviation invariant |Pot(node) - true(node)| <= err(node).
Claim (candidate-internal proof). (i) If Pot is err-accurate
at the root for all depth-d size-<=n^c circuits with err =
o(1) and cost T_Pot(n) <= 2^{n - n^delta}, then Pot itself,
ignoring the fixing path, is a deterministic CAPP estimator
for the class in Tc0RuntimeShape: the fixing process adds
nothing, and the candidate is exactly the missing estimator
(MissingLemma_PotentialIsEstimator_d, i.e. the Tc0EstimatorHyp
slot itself). (ii) If Pot is poly-time per node, then either
Pot factors through layerwise independent statistics (means,
variances, or bounded-order moments that treat gate outputs
as independent beyond that order), in which case nested
thresholds with (r+1) threshold levels give bias >= delta_r
> 0 constant for moment order r < number of levels (C2'/R1
computation: order-1 propagation bias 0.1; order-2 below),
or Pot computes joint pattern probabilities, in which case
per-node cost >= Count_m for m = top fan-in (2^m patterns
worst case, round-2 B1 term) and total cost >= 2^m · n,
failing check 4 at c with m = n^c, c > 1.
Leaves on iterated MAJORITY (brief's requested check):
exact-Pot dial (DP over block sums, poly on this shape):
pruning at the root, leaves = 1, error 0 -- passes only
because exact acceptance for this shape is poly by DP,
i.e. horn (i) with a shape-specific estimator, FAIL check 1
(forall circuits). Cheap-Pot dial: leaves = 1 (root output),
error 0.1 as computed. Single-path no-prune dial: leaves =
depth n, nodes evaluated 2n, error = root bias 0.1. In all
dials leaves < 2^n is achievable; the leaves term is NOT
the binding constraint in v3. The binding term is the
dichotomy: Pot accuracy at the root is the whole problem.
Checks R2: 1 FAIL (horn (i) quantified lemma = the slot);
2 FAIL horn (ii) bias / PASS horn (i) by definition;
3 FAIL UNGROUNDED MissingLemma_PotentialIsEstimator_d (no
opened source is a depth-d estimator; Tier B is depth 2);
4 FAIL horn (ii)-joint (2^m·n), PASS only on horn (i) shapes
with shape-specific DP; 5 shape PASS (Tc0EstimatorHyp field
already bound; no new field needed, file untouched).
C1' verdict: stratum exhausted by dichotomy. The round-2
leaves term is answered and shown non-binding; refined
constraint C1'' = Pot accuracy/cost at root (see STOP).

## C2' ROUND: blockwise pattern weighting (computed bias)

DECIDES: if weighting middle-wire patterns within identical-
weight blocks makes bias exactly 0 at poly cost on the
nested-threshold shape, adopt blockwise restriction; else
record the DP-table term as the refusal.

Shape: partition layer-1 gates into blocks sharing one weight
vector w. Restrict middle wires blockwise: enumerate block
patterns weighted by their true probabilities, computed by DP
over the weighted sum S = w·x (pattern of block gates is a
function of S when thresholds are nested over the same w).
Estimator uses exact block pattern weights, depth-(d-1)
estimator above the blocks.

Computed bias on nested-threshold MAJORITYs: 0 by
construction (identical weights 1, pattern = monotone in S,
weights Pr[S = s] exact by binomial DP, cost O(n^2)).
This answers the round-2 bias 0.1 term on that shape.
Exact failing term moves to cost/quantifier. DP table has
W + 1 entries, W = sum_j |w_j| (C4' weight range). Dial
weights w_j = 2^{j-1} (identical across the block's gates,
thresholds nested in S): W = 2^n - 1, table size 2^n,
runtime 2^n · poly: FAIL check 4, exact term W + 1 = 2^n.
Non-identical weight blocks: pattern is a function of the
vector of block sums (dimension = block size), table size
product of ranges or 2^n assignments: FAIL check 4 general
term (same 2^m/2^n locus as B1/B1v2), and grouping by
identical weights is a fixed-shape restriction: FAIL check 1.
Moment dial (order-r pattern approximation instead of exact
block weights): nested thresholds with r+1 levels and a
distribution matching all moments of order <= r that is not
the nested law (positive mass on non-monotone patterns,
e.g. r = 2, three levels at quartiles/median: Ising-type
pairwise law puts mass > 0 on pattern 101 whose true nested
mass is 0; top MAJORITY acceptance differs by a constant
delta > 0 for a fixed 3-level configuration, replicated to
m gates with the median level fixed so the true value stays
1/2 while the pairwise-law value varies continuously with
the threshold spread and is ≠ 1/2 for spread bounded away
from 0). Bias >= delta_r > 0 constant at every fixed order
r, raising r to m = fan-in recovers the full joint: FAIL
check 2 at fixed r, FAIL check 4 at r = m. Dial exhausted.
Checks: 5 shape PASS (MissingLemma_MidWireRestrictionHyp /
MiddleDecorrelationHyp already bound; no new field, file
untouched). C2' verdict: FAIL 1/2/4, UNGROUNDED 3. Refined
C2'' below.

## C3' ROUND: progress measure in the counting stratum

DECIDES: if any v3 counting recursion decreases a stated
measure (d, n, log alphabet, unfixed wires) on every branch
with branching factor paid by the decrease, adopt it; else
prove the stratum bound over the named operations.

Stratum (exact): exact/err-accurate counting recursions for
Count_d whose nodes are circuit transformations of four
kinds: (a) fix one input variable (Shannon), (b) fix one
middle output (Shannon on a wire), (c) add <= 2 threshold
constraint gates on existing gate outputs (sum-splitting /
interval grouping), (d) split inputs in half and aggregate
partial vectors through a statistic A (MITM).
Progress attempt: lexicographic measure mu = (d, n,
log2(alphabet) + h) with h = unfixed middle wires.
- (a) branches 2, n -> n-1: leaves >= 2^n along input-Shannon
  alone (round-2 term, unchanged).
- (b) branches 2, h -> h-1, conditioned subcircuit gains a
  constraint gate, so d -> d or d+1 by gate placement and n
  unchanged: leaves >= 2^h, h up to n^c: at h = n^c > n the
  term is 2^{n^c}, FAIL check 4 worse than brute force.
- (c) branches = number of groups G <= (2W+1)^L (L chunks,
  C4' bound), subproblem (d, n) unchanged, alphabet for the
  pair/group constraints grows: log alphabet -> L·log(2W+1),
  measure INCREASES on every branch. No decrease exists in
  this operation for any L (proved by the unchanged tuple).
- (d) subproblems 2 × Count at n/2 with internal measure
  halved, but aggregation statistic A must be injective on
  realized partial vectors for generic weights (round-2
  argument: thresholds quantified after A), so matching cost
  >= (distinct vectors)^2 worst case = (2^{n/2})^2 = 2^n and
  alphabet bits per half = n/2 · (bits per vector entry)
  does not decrease the pair-matching term.
Combined bound (candidate-internal): every leaf-to-root path
in this stratum either pays a branching factor >= 2 per unit
decrease of (n + h), or pays G >= 2 branches at unchanged
(d,n) with increased alphabet, or pays 2^n matching at the
MITM node. Hence total work >= 2^{min(n,h)} in cases (a)/(b)
and is non-terminating as a recursion in case (c) absent a
same-(d,n) oracle (MissingLemma_SumConstraintCountHyp), and
>= 2^n in case (d). No strictly decreasing measure exists
inside the stratum: the only operations that decrease a
component either branch >= 2 per unit (leaves 2^n) or keep
(d,n) (oracle). FAIL checks 1 (oracle quantified forall
(d,c)), 3 UNGROUNDED (MissingLemma_SumConstraintCountHyp;
MissingLemma_MITMFactor_d subsumed), 4 exact terms above.
Check 2 PASS (exact recursions, err 0 where they terminate).
Check 5 shape PASS (existing C3 field; untouched).
C3' verdict: stratum-bound proved as the round result;
refined C3'' below. C5'/C6'/C4' not re-generated this round
(targets were C1'-C3'); they carry into C5''-C7'' unchanged
in substance, renumbered in STOP.

## GROUND-TEST TABLE (v3)

1 forall (d,c) uniform; 2 error o(1); 3 opened support;
4 runtime recurrence in d; 5 kernel shape-binding.

- A3v3-R1 cheap potential: 1 FAIL; 2 FAIL bias -> 0.1 nested
  thresholds (exact term); 3 FAIL (refuted for independent
  propagation; MissingLemma_CheapPotential_d);
  4 PASS leaves=n path, poly nodes (round-2 term answered);
  5 shape PASS (Tc0EstimatorHyp; no new field).
- A3v3-R2 dichotomy: 1 FAIL horn (i) = slot lemma forall;
  2 horn (i) PASS by def / horn (ii) FAIL bias or 2^m;
  3 FAIL MissingLemma_PotentialIsEstimator_d UNGROUNDED;
  4 horn (i) shape-DP only / horn (ii) FAIL 2^m·n;
  5 shape PASS (existing fields).
- A3v3-C2 blockwise weighting: 1 FAIL (identical-weight
  restriction; exponential-weight dial);
  2 PASS bias 0 identical weights / FAIL delta_r > 0 at
  fixed moment order r; 3 FAIL UNGROUNDED
  MissingLemma_MidWireRestrictionHyp (pattern weights for
  general blocks; DP exactness is shape-specific);
  4 FAIL table W+1 = 2^n exponential weights, else 2^n
  assignments; 5 shape PASS (existing C2/C8 fields).
- A3v3-C3 stratum bound: 1 FAIL; 2 PASS exact (where
  terminating); 3 FAIL MissingLemma_SumConstraintCountHyp;
  4 FAIL leaves >= 2^{min(n,h)} / (d,n) unchanged / MITM 2^n;
  5 shape PASS (existing C3 field).

## ITERATION LOG

- C1' R1 zoom cheap potential: leaves term answered (path
  length n), refusal moves to bias 0.1 -> R2 zoom dichotomy.
- C1' R2 dichotomy proof: potential-at-root = estimator;
  stratum exhausted, two rounds on C1' met.
- C2' zoom blockwise weights: bias term answered (0) on
  identical weights, refusal moves to W-table 2^n and
  fixed-order moment bias delta_r > 0; dials exhausted.
- C3' zoom progress measure: no decreasing measure in the
  named 4-operation stratum (branch-per-unit, unchanged
  tuple, or 2^n matching); stratum bound recorded.

## KERNEL NOTE

FrontierTC0Shadow.lean UNTOUCHED this round, by the brief's
condition: no candidate survived check 3 at conditional
level (every v3 either refuted on a counter-shape or
UNGROUNDED under a named MissingLemma_*), so no new field
was added. Existing fields already bind every missing lemma
named above except MissingLemma_CheapPotential_d and
MissingLemma_DetPotential_d, which are refuted/unused forms
(R1/R2 results), not survivor hypotheses; binding a refuted
form would misstate the round. File remains at its round-2
state: EXIT=0, standard trio, 0 sorryAx, no instance.
Repo had sister lake processes running at round start;
no build was attempted (serialized rule), and none was
needed since the file is unchanged.

## STOP CONDITION

No conditional survivor. Outcome (ii): frontier C1''-C8'':

- C1'' Potential dichotomy: leaves < 2^n is achievable and
  non-binding (single path, n nodes). Binding term is root
  accuracy: exact Pot = the estimator problem itself
  (MissingLemma_PotentialIsEstimator_d = Tc0EstimatorHyp,
  open); cheap Pot = bias 0.1 nested thresholds at order 1,
  delta_r > 0 at fixed order r. Next census: an estimator
  whose root value is accurate without being a potential
  search -- i.e. the Tier B mechanism at depth >= 3, unnamed
  in opened sources.
- C2'' Blockwise decorrelation: exact block weights give
  bias 0 on identical-weight blocks at DP cost W+1 (2^n on
  exponential weights, C4''), and delta_r > 0 bias at every
  fixed moment order r < fan-in. Next census: pattern
  weights for general (non-identical) blocks at sub-2^n
  cost, or a bias notion vanishing on nested thresholds.
- C3'' Counting stratum bound: over {input Shannon,
  wire Shannon, constraint addition, MITM aggregation} no
  strictly decreasing progress measure exists; each
  operation branches >= 2 per unit decrease, keeps (d,n),
  or pays 2^n matching. Escape requires an operation
  outside the stratum (a same-(d,n) oracle =
  MissingLemma_SumConstraintCountHyp, or a reparametrization
  of the circuit not of the counting tree).
- C4'' Weight bound: still skeleton-bound only
  (MissingLemma_WeightBoundHyp); load-bearing in C1''
  (class finiteness), C2'' (W table), C3'' (group count).
- C5'' Real-degree route: unchanged from C5' (not targeted
  this round): affine error ≈0.21, degree n^alpha
  conditional on MissingLemma_RealThrApproxHyp, UNGROUNDED.
- C6'' Uniformity: unchanged; all v3 passes are
  shape-specific (identical weights, DP-friendly iterated
  MAJORITY) or conditional-cost only. Forall (d,c) unmet.
- C7'' Skeleton: exists, EXIT=0 banked round 2, untouched
  round 3 (no check-3 survivor). Next addition requires a
  survivor at check 3, not merely a new missing lemma.
- C8'' Correlated middle variables: binding in R1 cheap
  potential (covariance drop = bias 0.1), C2'' (block
  patterns), C3'' (constraint alphabet growth).

Tier A/B/C unchanged. No claim beyond generated shapes,
candidate-internal computations labelled as such,
opened-source quotations, and the round-2 kernel state.
