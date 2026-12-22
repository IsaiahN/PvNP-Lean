# Loop tc0_gen_01: TC0 open-math manufacture, cluster C1''+C6'' (B3c)

Scope label: P VS NP VERDICT chain item B3c. Generated candidate
shapes only, tested against ground constraints. No P=NP claim,
no P!=NP claim, no lower-bound claim about TC0 computation in
general, no algorithm existence claim anywhere below. Every
refutation below is inside a named stratum or dial (candidate
internal), exactly as in rounds 1-3.

DECIDES: if a manufactured v4 shape escapes the round-3 C1'
dichotomy (exact potential at root = the estimator problem;
cheap potential refuted at fixed order) and passes all five
ground checks, record CANDIDATE-SURVIVES-CONDITIONAL with its
remaining hypotheses verbatim; else record the refined frontier
C1'''.
HOURS: census/diff against rounds 1-3, two candidate families
(A growing-order potential, B outside-stratum potentials), two
rounds minimum on the top candidate (A: rounds R1-R2; B also
gets R1-R2), records only, no Lean edits.
PRIOR CASE: loop_tc0_candidates_03 (round 3: dichotomy proved,
leaves shown non-binding, frontier C1''-C8''),
loop_tc0_candidates_02 (round 2: A2 randomized pass and its
deterministic conversions; C5v2 amplification A_ell =
Theta(sqrt(m_ell)) for MAJORITY layers, union bound m_ell),
loop_tc0_candidates_01 (round 1: A2 entropy count
n*(H2(p)+1-p) > n).
ANALOGUE: n/a (generated shapes against banked exact terms).
LIMIT: forall d >= 1, forall c, uniform saving; a pass at
fixed (d,c), fixed alpha, or randomized-only reading is
recorded as such, never as a quantifier pass.

## CENSUS / DIFF (rounds 1-3)

Invariant core (unchanged across rounds 1-3):
- Estimator form: Tc0EstimatorHyp fields in
  lean/FrontierTC0Shadow.lean (estimate, err with Tendsto 0,
  runtime in Tc0RuntimeShape, accurate forall C). Target slot
  exists; no instance claimed.
- Bias terms: nested-threshold MAJORITY bias -> 0.1 at order 1
  (covariance drop, round 3 R1); delta_r > 0 at every fixed
  moment order r (round 3 C2' moment dial); joint-pattern cost
  2^m * n at full joint (round 3 horn (ii)); W + 1 = 2^n DP
  table on exponential weights (round 3 C2').
- Amplification convention (round 2 C5v2): per-layer error
  amplification A_ell <= m_ell by union bound, Theta(sqrt(m_ell))
  for MAJORITY layers, m_ell the layer fan-in.
Fell off (do not re-litigate): the leaves argument. Round 3
proved leaves < 2^n is achievable (single path, n nodes; exact
DP on iterated MAJORITY: 1 leaf, root error 0.1 for cheap Pot)
and non-binding. The binding term is root accuracy.
Attached this round (the dichotomy horns themselves, quoted
from round 3 STOP):
- C1'' horn (i): "exact Pot = the estimator problem itself
  (MissingLemma_PotentialIsEstimator_d = Tc0EstimatorHyp,
  open)".
- C1'' horn (ii): "cheap Pot = bias 0.1 nested thresholds at
  order 1, delta_r > 0 at fixed order r".
- C6'' exact text, round 3 STOP, verbatim: "- C6'' Uniformity:
  unchanged; all v3 passes are shape-specific (identical
  weights, DP-friendly iterated MAJORITY) or conditional-cost
  only. Forall (d,c) unmet."
Manufacture targets this round: A attacks horn (ii) by letting
the order grow with n (delta_r was only refuted at fixed r);
B attacks the horn (ii) classification itself (potentials
outside {mean-variance propagation, fixed-order moments}).

## TETHER (opened watson/FIGURES_TEXT.md, cited from round 1 opening)

Same three items as rounds 1-3 (Fig 6 :32 instrument improved
from a worse instrument; Fig 8 :40-41 underivable-in-principle
vs unreachable-at-this-budget; Fig 5 :65-66 make the sought-for
shape an ORDINARY TERM). Use: A improves the round-3 cheap
potential at its exact residual term delta_r; B tests whether
a statistics class outside the round-3 stratum definition
changes which term binds. Steps without support in the opened
sources (same six items as rounds 1-3, nothing added) are
UNGROUNDED with MissingLemma_* names verbatim.

## CANDIDATE A: GROWING-ORDER POTENTIAL Pot_r, r = r(n)

### A-R1 (ZOOM: sum-moment order r(n) = log n, then n^alpha)

DECIDES: if bias delta_r computed explicitly on the
nested-threshold iterated MAJORITY family tends to 0 uniformly
in d at cost < 2^n for r(n) = log n or r(n) = n^alpha, horn
(ii) is escaped; else the d-level composition recurrence is
the refusal and we zoom to R2 (r depending on (d,c)).

Exact shape. Pot_r propagates, for each gate, the moments of
its weighted input sum S = sum_j w_j y_j up to order r:
E[S], E[S^2], ..., E[S^r] (order 1 = mean propagation, order 2
= mean-variance propagation of round 3 R1). Gate output prob
is estimated from those moments <= r only; the estimator
output is Pot_r at the root (single path; leaves term already
answered round 3, not re-litigated).

Per-gate bias delta_r, explicit computation (candidate
internal). Take the nested-threshold family at the top gate:
L = r + 2 levels, S = number of firing level gates, so S
ranges over {0, ..., r+1}. Two laws on {0, ..., r+1}:
mu uniform, nu = mu + eps * v with v_j = (-1)^j C(r+1, j).
The (r+1)-th finite difference annihilates every polynomial
of degree <= r, so sum_j v_j q(j) = 0 for deg q <= r: mu and
nu have identical moments of S of order <= r. Positivity
holds for eps <= 1 / ((r+2) * C(r+1, floor((r+1)/2))) (largest
|v_j| against the uniform mass 1/(r+2)). The top acceptance
is a step Pr[S >= s0] at the median level; its change under
the perturbation is eps * (partial alternating sum of v over
j >= s0), of magnitude eps * C(r, floor(r/2)) up to the sign
convention. Pair difference (max minus min over the segment):
  delta_r = 2 * eps_max * |partial sum| = Theta(1/r)
  (computed values: r=1: 1/3, r=2: 1/3, r=3: 1/5, r=5: 1/7,
  r=9: 1/11, r=19: 1/21; ratio delta_r * r stays in
  [0.2, 0.35] over r <= 20, checked by execution this round).
Any Pot factoring through moments <= r of S gives one estimate
for both laws, so bias >= delta_r / 2 = Theta(1/r) on at least
one member of the pair, at a single gate. This is the
round-3 delta_r with its r-scaling now explicit. Note the
realizability of the perturbed member as a THR layer law is
NOT claimed; it is charged to check 3 below
(MissingLemma_GrowingMomentPotential_d). The check-2 failure
in R2 is at the level of the round-3 horn (ii) stratum
definition (Pot factors through bounded-order statistics of
the restriction distribution), same level as round 3.

Cost in r and size. Moments of S up to order r of an m-input
gate expand into C(m + r, r) input monomials. Per gate cost
C(m+r, r) * poly; over s = n^c gates and d layers:
  log2 T <= O(d * (c log n + r log(m + r))).
Dial r = log n: log2 T = O((log n)^2) per layer.
Dial r = n^alpha, 0 < alpha < 1, m <= n^c:
log2 T = O(n^alpha log n); for large n this is
< n - n^delta with delta = alpha/2. PASS check 4 at this dial,
fixed (d, c, alpha).

d-level composition (recurrence solved in d). On the iterated
MAJORITY family with disjoint blocks and thresholds offset to
the same side of each block median, the per-gate biases align
(all blocks copies of the same member of the pair above).
Banked amplification (round 2 C5v2): A_ell = Theta(sqrt(m_ell))
for MAJORITY layers, m_ell <= n^c. Recurrence
  E_{l+1} <= A_ell * E_l + delta_r,   E_1 = delta_r,
solved: E_d <= delta_r * sum_{l<d} prod A = Theta(min(1,
delta_r * n^{c(d-1)/2})) on the aligned family (CLT sensitivity
of MAJORITY to a common mean shift eps is Theta(sqrt(m) eps)
for eps << m^{-1/2}, saturating at Theta(1); candidate internal).
With delta_r = Theta(1/r):
  E_d = Theta(min(1, n^{c(d-1)/2} / r)).
Dial r = log n: E_d = Theta(1) after composition for every
d >= 2, c >= 1. FAIL check 2, exact term n^{c(d-1)/2} / log n.
Dial r = n^alpha: E_d -> 0 iff alpha > c(d-1)/2. Since cost
needs alpha < 1, this passes only in the fixed region
c(d-1) < 2 with c(d-1)/2 < alpha < 1. FAIL check 1 (forall
(d,c) unmet), exact term: exponent c(d-1)/2 - alpha > 0
outside that region; e.g. (d, c) = (3, 2) needs alpha > 2.
Checks R1: 1 FAIL; 2 FAIL outside c(d-1) < 2 region, PASS
inside it (fixed (d,c,alpha) only); 3 FAIL UNGROUNDED
MissingLemma_GrowingMomentPotential_d: growing-order
sum-moment propagation accurate to o(1) forall depth-d
size-<=n^c circuits (no opened source; Tier B is depth 2);
4 PASS conditional (2^{O(n^alpha log n)}, alpha < 1);
5 shape PASS (proposed field below, record only).
Zoom to R2: let alpha depend on (d,c).

### A-R2 (ZOOM: order dialled per (d,c), r = n^{alpha(d,c)})

DECIDES: if choosing alpha(d,c) = c(d-1)/2 + beta, beta > 0,
per class (d,c) makes error o(1) at cost inside
Tc0RuntimeShape for every (d,c), the candidate survives at
conditional level; else the two inequalities (error needs
r >> n^{c(d-1)/2}; cost needs r log n = o(n)) are jointly
unsatisfiable at some allowed (d,c) and A is recorded FAIL
with that exact pair as the failing term.

Error side: alpha(d,c) > c(d-1)/2 gives
E_d = Theta(n^{-beta}) -> 0. PASS check 2 per fixed (d,c).
Cost side: log2 T = Theta(r log n) = Theta(n^{alpha} log n).
Tc0RuntimeShape needs log2 T <= n - c0 n^delta eventually,
i.e. alpha < 1 (any c0, delta uniform). For classes with
c(d-1)/2 >= 1, e.g. (d,c) = (2,2) boundary and (3,2), (2,4)
interior: required alpha >= 1 + beta (for (3,2): alpha > 2),
so log2 T >= n^{1+beta} log n >> n. FAIL check 4, exact term
r log n with r = n^{alpha}, alpha - 1 >= beta > 0 at
(d,c) in {(3,2), (2,4)} (at the (2,2) boundary alpha > 1
up to the beta slack). Dial alpha -> 1 from below (r = n / log n):
cost log2 T = Theta(n) with no n^delta saving (exponent
n - Theta(n / log n * log n) = n - Theta(n), saving term
cancelled), and error exponent c(d-1)/2 - alpha >= 1 at
(3,2) still positive. FAIL checks 1 and 2 at that dial.
No other dial: r(d,c,n) must satisfy both
  r >> n^{c(d-1)/2}   (error, all (d,c))
  r = o(n / log n)    (cost, from log2 T = Theta(r log n))
and at (d,c) = (3,2) these read r >> n^2 and r = o(n / log n):
incompatible. Dial exhausted.
Checks R2: 1 FAIL (exact term above at (3,2)); 2 PASS per
fixed (d,c) with alpha(d,c) dialled, FAIL as a uniform
statement; 3 FAIL UNGROUNDED MissingLemma_GrowingMomentPotential_d
(same named lemma; the (d,c)-dialled accuracy statement is
exactly its forall-(d,c) form, no opened source); 4 FAIL at
alpha >= 1 (exact term r log n), PASS conditional_cost only
in region c(d-1) < 2; 5 shape PASS record-only (field below).
A verdict: FAIL. Horn (ii) is not escaped by growing order:
the fixed-r refutation delta_r > 0 is replaced by the
exponent incompatibility r >> n^{c(d-1)/2} vs r = o(n/log n).

Proposed Lean field for A (record only, check 5; file
FrontierTC0Shadow.lean untouched, owned elsewhere):
  structure MissingLemma_GrowingMomentPotentialHyp
      (Circ : Type) (inputLen : Circ -> Nat) (acceptProb : Circ -> R) where
    order : Nat -> Nat
    potR : Circ -> R
    err : Nat -> R
    runtime : Nat -> Nat
    fast : Tc0RuntimeShape runtime
    err_tendsto_zero : Tendsto err atTop (nhds 0)
    accurate : forall C, |potR C - acceptProb C| <= err (inputLen C)
with the order field required to satisfy the cost inequality
in Tc0RuntimeShape; the accuracy field at growing order is
the named missing step. No instance claimed.

## CANDIDATE B: OUTSIDE-STRATUM POTENTIALS

Stratum exit definition (exact): potentials whose statistic
of the restriction distribution is NOT moments of gate sums
up to any order: B-R1 uses the characteristic function of the
top weighted sum at sampled frequencies; B-R2 uses the
entropy of the layer-1 output columns over the restriction
distribution (the A2 randomized-pass statistic of rounds 1-2).
Each states which round-3 failing term it answers: B answers
the covariance drop (bias 0.1) in form, because both
statistics see dependence; the test is which term replaces it.

### B-R1 (ZOOM: Fourier / characteristic-function potential)

DECIDES: if the K-sample characteristic function of the top
sum determines acceptance to o(1) at depth >= 2 with K(n)
samples at sub-2^n cost, adopt it; else aliasing or per-sample
joint cost is the exact refusal.

Exact shape. Let S = sum_j w_j y_j be the top gate weighted
sum over the restriction distribution (uniform remaining
inputs), t its threshold, zeta_k = exp(2 pi i k / K),
k = 0..K-1. Statistic: M_k = E[zeta_k^S]. Estimate: inverse
DFT gives the aliased law p_hat(s mod K); output
est = sum_{s >= t} p_hat(s mod K). No independence assumption:
M_k is a joint statistic, so the round-3 covariance-drop term
(bias 0.1 from treating y_j as independent) is answered in
form. K = K(n) is the dial.

Aliasing term (exact). Pair of laws, both realizable by one
fair middle bit each:
  Law A: S = K*y, y fair. Acceptance at t = K: 1/2.
  Law B: S = K*(y1 + y2), y1, y2 independent fair.
         Acceptance at t = K: 3/4.
Every sample is M_k = 1 for all k in both laws (S is always a
multiple of K, zeta_k^S = 1). Pot_F, a function of (M_k) and
(t, K), outputs one estimate for both: error >= 1/8 on at
least one, pair difference 1/4. Adversary sets the weight
equal to K(n) (weights unbounded, C4''), so aliasing persists
at every dial K(n). FAIL check 2, exact term: M_k identical
for all k, Pr[accept] differs by 1/4.
Dial K >= W (full DFT over the sum range, W = sum |w_j|):
aliasing vanishes, but K >= W + 1 samples, and W + 1 = 2^n on
exponential weights (round 3 C2'' table term, unchanged).
FAIL check 4, exact term W + 1 = 2^n.
Per-sample cost at depth >= 2 (the other horn): computing
M_k(C') = E_x[zeta_k^{S(x)}] exactly is a depth-d partition
function over uniform x. No layerwise propagation through THR
gates for joint characteristic functions is in any opened
source. Computing it by middle-pattern enumeration costs
2^m per sample, total K * 2^m: FAIL check 4, exact term
2^m * K (round-3 horn (ii) joint term, with the K factor).
Computing it by treating layer outputs as independent beyond
sampled statistics returns to horn (ii). Missing lemma named:
MissingLemma_FourierPotential_d: K(n) joint characteristic
samples of every depth-d circuit computable deterministically
inside Tc0RuntimeShape with aliased-law acceptance accurate
to o(1) forall (d,c). UNGROUNDED, check 3.
Checks B-R1: 1 FAIL (adversary weight = K(n), forall dials);
2 FAIL aliasing 1/4 (K < W) / PASS only at K >= W;
3 FAIL UNGROUNDED MissingLemma_FourierPotential_d;
4 FAIL exact terms 2^m * K (per-sample joint) and W + 1 = 2^n
(full DFT); 5 shape PASS record-only (field below; the
aliased form would need a samples field, still hypotheses
only). Dial exhausted between aliasing and W.

### B-R2 (ZOOM: entropy-of-columns potential, round-2 A2 statistic)

DECIDES: if the total correlation D of the layer-1 columns
determines a surrogate law whose acceptance is accurate to
o(1) at deterministic sub-2^n cost, adopt it; else the
entropy evaluation cost is the exact refusal.

Exact shape. Columns y_j(x) are layer-1 gate outputs over
uniform x (the A2 restriction distribution). Statistic:
multi-information (total correlation)
  D = sum_j H(y_j) - H(y_vector),
H binary entropy as in round 1 A2 (n * H2(p) term). Surrogate
law: maximum-entropy law matching the marginals p_j and the
value D. Output: surrogate acceptance of the remaining
depth. This answers the covariance-drop bias 0.1 on the
nested family in form (candidate internal): nested thresholds
have D = sum_j h(p_j) - log(m + 1) (near-maximal), the maxent
law at that D concentrates near monotone patterns, and its
MAJORITY acceptance tends to the true 1/2 instead of the
independent-propagation limit 1 (round 3 R1 computation with
correlation restored as one scalar constraint).

Failing terms (exact).
(i) Evaluating D needs H(y_vector) = sum over all 2^m middle
patterns of p(pattern) log p(pattern), each p(pattern) a
depth-(d-1) count. Cost >= 2^m counts before any maxent step:
FAIL check 4, exact term 2^m (round-3 horn (ii) joint term,
relocated from acceptance patterns to entropy patterns).
The maxent surrogate acceptance itself is a partition
function over the same 2^m patterns: same term again.
(ii) Estimating D from R sampled restrictions (the randomized
A2 pass): deterministic enumeration needs an explicit
restriction family; search space (2^n)^R, verification 2^n
per circuit (round 2 R2a exact terms, unchanged). FAIL
check 4. Randomized reading passes existence (round 2 R2a
positive sub-result) but the skeleton estimate field has no
coins (round 1 A2 verdict): FAIL check 1 on the deterministic
reading.
(iii) One scalar D does not determine the surrogate acceptance
in general: laws with identical marginals and identical D but
different MAJORITY acceptance exist already at m = 3 bits
(maxent is then a choice, and the choice is the potential;
its accuracy forall circuits is the named lemma below, not a
computation). UNGROUNDED MissingLemma_EntropyPotential_d:
entropy-of-columns surrogate accurate to o(1) forall depth-d
size-<=n^c circuits, deterministically, inside
Tc0RuntimeShape.
Checks B-R2: 1 FAIL (deterministic quantifier; randomized
pass is existence only); 2 PASS on the nested shape only
(bias 0.1 answered there), UNGROUNDED forall circuits;
3 FAIL UNGROUNDED MissingLemma_EntropyPotential_d;
4 FAIL exact terms 2^m pattern counts and (2^n)^R search /
2^n verification; 5 shape PASS record-only (field below).
Dial exhausted: exact D costs 2^m, sampled D costs the
round-2 constructivity gap, scalar D under-determines the
surrogate.
B verdict: FAIL. Both outside-stratum statistics answer the
covariance-drop term in form and relocate the binding term to
aliasing (1/4 pair difference at any K < W), per-sample joint
cost 2^m * K, entropy pattern cost 2^m, or the round-2
explicit-family search. Horn (ii) classification is not
escaped: every statistic tested either sees only bounded
information about the law of S (aliasing / scalar D) or costs
the full joint (2^m patterns, 2^n verification).

Proposed Lean fields for B (record only, check 5):
  structure MissingLemma_FourierPotentialHyp
      (Circ : Type) (inputLen : Circ -> Nat) (acceptProb : Circ -> R) where
    samples : Nat -> Nat
    potF : Circ -> R
    err : Nat -> R
    runtime : Nat -> Nat
    fast : Tc0RuntimeShape runtime
    err_tendsto_zero : Tendsto err atTop (nhds 0)
    accurate : forall C, |potF C - acceptProb C| <= err (inputLen C)
  structure MissingLemma_EntropyPotentialHyp
      (Circ : Type) (inputLen : Circ -> Nat) (acceptProb : Circ -> R) where
    potH : Circ -> R
    err : Nat -> R
    runtime : Nat -> Nat
    fast : Tc0RuntimeShape runtime
    err_tendsto_zero : Tendsto err atTop (nhds 0)
    accurate : forall C, |potH C - acceptProb C| <= err (inputLen C)
Hypotheses only; no instance claimed; file untouched.

## GROUND-TEST TABLE (v4)

1 forall (d,c) uniform; 2 error o(1) after d-level
composition; 3 opened support only; 4 runtime recurrence in d
solved; 5 kernel shape (record-only skeleton field).

- A-R1 Pot_r, r(n): 1 FAIL; 2 FAIL exact term
  n^{c(d-1)/2} / r after composition (r = log n: Theta(1)
  for all d >= 2, c >= 1; r = n^alpha: passes only in region
  c(d-1) < 2, alpha > c(d-1)/2); 3 FAIL UNGROUNDED
  MissingLemma_GrowingMomentPotential_d; 4 PASS conditional
  (log2 T = O(n^alpha log n), alpha < 1); 5 shape PASS
  record-only (MissingLemma_GrowingMomentPotentialHyp).
- A-R2 Pot_r, alpha(d,c): 1 FAIL at (d,c) = (3,2), (2,4);
  2 PASS per fixed (d,c) at alpha(d,c) > c(d-1)/2, FAIL
  uniform; 3 FAIL same named lemma; 4 FAIL exact term
  r log n = n^{alpha} log n with alpha > 2 at (3,2);
  5 shape PASS record-only.
- B-R1 Fourier potential: 1 FAIL (weight = K(n) adversary);
  2 FAIL aliasing: M_k = 1 all k both laws, acceptance
  differs 1/4 (pair A/B above); 3 FAIL UNGROUNDED
  MissingLemma_FourierPotential_d; 4 FAIL exact terms
  2^m * K per-sample joint and W + 1 = 2^n at full DFT;
  5 shape PASS record-only (MissingLemma_FourierPotentialHyp).
- B-R2 entropy-of-columns: 1 FAIL deterministic (randomized
  existence only); 2 PASS nested shape (bias 0.1 answered),
  UNGROUNDED forall; 3 FAIL UNGROUNDED
  MissingLemma_EntropyPotential_d; 4 FAIL exact terms 2^m
  pattern counts for H(y), (2^n)^R search, 2^n verification;
  5 shape PASS record-only (MissingLemma_EntropyPotentialHyp).

## ITERATION LOG

- A-R1 zoom r(n): per-gate bias scaling delta_r = Theta(1/r)
  computed (finite-difference pair); cost passes; refusal
  moves to d-level amplification n^{c(d-1)/2} / r -> R2 zoom.
- A-R2 zoom alpha(d,c): error inequality r >> n^{c(d-1)/2}
  vs cost inequality r = o(n / log n) incompatible at
  (d,c) = (3,2) and (2,4); dials exhausted, two rounds on
  the top candidate A met.
- B-R1 zoom Fourier samples: covariance term answered in
  form; refusal moves to aliasing pair (1/4) at K < W and
  2^m * K / W + 1 costs at K >= W -> R2 zoom entropy.
- B-R2 zoom entropy-of-columns: nested bias answered on
  shape; refusal moves to 2^m entropy patterns and the
  round-2 explicit-family search; dials exhausted.

## DOPPLER FIELDS

Counting rule (per doppler retro convention): N counts named
open terms; closed minus spawned is net shift (positive =
blueshift); depth is the stratum zoomed; error_named yes iff
the loop ends on a specific failing term.

- C1'': N_before 3 -> N_after 4. Before (round 3 C1'' named
  terms): (i) MissingLemma_PotentialIsEstimator_d =
  Tc0EstimatorHyp, open; (ii) fixed-order cheap potential
  refuted (bias 0.1 order 1, delta_r > 0 fixed r); (iii) next
  census: Tier B mechanism at depth >= 3 unnamed. Closed
  this loop: (ii) as a dial question, refined by growing
  order (delta_r = Theta(1/r), amplification exponent
  c(d-1)/2, incompatibility at (3,2)). Spawned: (iv)
  growing-order exponent term n^{c(d-1)/2} / r vs cost
  r log n; (v) outside-stratum statistics term (aliasing
  1/4 at K < W, entropy 2^m patterns) with horn (i) and
  (iii) unchanged. Net shift: closed 1 - spawned 2 = -1
  (redshift by 1 named term; the stratum is more completely
  fenced, not closer to a survivor). Depth: potential
  stratum, extended from fixed order to growing order and
  to non-moment statistics. error_named: yes (exact terms
  above).
- C6'': N_before 1 -> N_after 1. Before: forall (d,c)
  unmet (exact text quoted in census). After: still 1 term,
  sharpened by the exponent threshold: every v4 pass lies
  in region c(d-1) < 2 (A, alpha in (c(d-1)/2, 1)), on the
  nested shape only (B-R2), or randomized/existence only
  (B-R2 sampled D); forall (d,c) unmet. Net shift 0.
  Depth: uniformity stratum. error_named: yes (exponent
  c(d-1)/2 - alpha at (3,2)).
- Total frontier: 8 -> 9 named terms (C1''' carries one
  extra named sub-term; C2''-C5'', C7'', C8'' carried
  unchanged in substance, C6'' renumbered to C6''').

## STOP CONDITION

No conditional survivor (no candidate passes check 3; A and
B fail checks 1, 2, 4 on exact terms above, in addition).
Outcome (ii): refined frontier C1'''-C8''':

- C1''' Potential dichotomy, extended: leaves < 2^n remains
  achievable and non-binding. Exact Pot = the estimator
  problem itself (MissingLemma_PotentialIsEstimator_d =
  Tc0EstimatorHyp, open). Cheap Pot at fixed order r: bias
  0.1 (order 1), delta_r > 0. Growing order r(n): per-gate
  bias delta_r = Theta(1/r) on the (r+2)-point nested sum
  family, d-level composition E_d = Theta(min(1,
  n^{c(d-1)/2} / r)) under banked amplification
  A_ell = Theta(sqrt(m_ell)); error o(1) needs
  r >> n^{c(d-1)/2} while cost log2 T = Theta(r log n)
  needs r = o(n / log n): incompatible at (d,c) = (3,2)
  and (2,4) (MissingLemma_GrowingMomentPotential_d, open,
  failing term named). Outside-stratum statistics tested
  and fenced: characteristic-function samples (aliasing
  pair difference 1/4 at any K < W; per-sample joint cost
  2^m * K; full DFT cost W + 1 = 2^n) and entropy-of-columns
  total correlation (answers the 0.1 nested bias on that
  shape only; evaluation cost 2^m pattern counts, sampled
  form costs (2^n)^R search / 2^n verification).
  Remaining hyps verbatim: MissingLemma_PotentialIsEstimator_d
  (= Tc0EstimatorHyp slot, open);
  MissingLemma_GrowingMomentPotential_d;
  MissingLemma_FourierPotential_d;
  MissingLemma_EntropyPotential_d. Next census: a statistic
  of the restriction distribution that is (a) exactly
  propagatable through THR layers at depth >= 3 inside
  Tc0RuntimeShape and (b) determines the top step prob to
  o(1) uniformly: no opened source names such a statistic;
  Tier B depth-2 mechanism is the only banked instance.
- C2'' Blockwise decorrelation: unchanged from round 3.
- C3'' Counting stratum bound: unchanged from round 3.
- C4'' Weight bound: unchanged (skeleton-bound only,
  MissingLemma_WeightBoundHyp); load-bearing again in
  B-R1 (adversary weight K(n), W dial).
- C5'' Real-degree route: unchanged from round 3.
- C6''' Uniformity: before and after text quoted and
  compared in census/Doppler above; v4 passes are confined
  to region c(d-1) < 2 with alpha in (c(d-1)/2, 1), to the
  nested shape, or to randomized/existence readings.
  Forall (d,c) unmet, exact failing exponent
  c(d-1)/2 - alpha at (d,c) = (3,2).
- C7'' Skeleton: exists, EXIT=0 banked round 2, untouched
  rounds 3-4 (no check-3 survivor). Three proposed fields
  recorded above (GrowingMomentPotentialHyp,
  FourierPotentialHyp, EntropyPotentialHyp); next addition
  requires a survivor, not merely a new missing lemma.
- C8'' Correlated middle variables: unchanged; now also
  charged in B-R1 (joint samples) and B-R2 (total
  correlation evaluation).

Tier A/B/C unchanged. No claim beyond generated shapes,
candidate-internal computations labelled as such (the
delta_r = Theta(1/r) pair values and the (3,2) exponent
arithmetic were executed this round), opened-source
quotations from rounds 1-3, and the round-2 kernel state.
FrontierTC0Shadow.lean untouched (owned elsewhere; proposed
fields are record-only above).
