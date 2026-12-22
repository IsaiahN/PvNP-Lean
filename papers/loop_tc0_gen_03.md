# Loop tc0_gen_03: TC0 open-math manufacture round 4, outside-stratum operations for C3'' and C5'' (B3c)

Scope label: P VS NP VERDICT chain item B3c. Generated candidate
shapes only, tested against the round-3 stratum bound itself.
No P=NP claim, no P!=NP claim, no lower-bound claim, no
algorithm existence claim anywhere below. "Bound extends"
below means stratum-internal leaf and cost accounting for the
manufactured operations as defined, nothing about circuits
in general.

DECIDES: if a manufactured operation outside the round-3
stratum {input Shannon, wire Shannon, constraint addition,
MITM aggregation} provably escapes the branch-per-unit-decrease
term, record it with its named hypotheses; if the round-3
bound re-applies to each manufactured operation by its mode
(branching, single-path potential, or same-(d,n) oracle),
record the extended stratum bound as the round result.
HOURS: census re-read, two C3'' families (two dial/zoom
rounds on the top family A), one C5'' family with product
and sum/fresh degree modes; no kernel rebuild (see Kernel
note); held apart from results.
PRIOR CASE: loop_tc0_candidates_03 (round 3, frontier
C1''-C8'', C3' stratum bound, C5' carried to C5''),
loop_tc0_candidates_02 (round 2, C5v2 degree dial),
loop_tc0_candidates_01 (round 1 exact terms).
ANALOGUE: n/a (generated shapes against banked exact terms).
LIMIT: forall d >= 1, forall c, uniform saving; fixed-shape
or fixed-(d,c) passes are recorded as such, never as
quantifier passes.

CENSUS (exact round-3 texts targeted, quoted verbatim):

- C3'' (loop_tc0_candidates_03 STOP, lines 338-345):
  "C3'' Counting stratum bound: over {input Shannon,
  wire Shannon, constraint addition, MITM aggregation} no
  strictly decreasing progress measure exists; each
  operation branches >= 2 per unit decrease, keeps (d,n),
  or pays 2^n matching. Escape requires an operation
  outside the stratum (a same-(d,n) oracle =
  MissingLemma_SumConstraintCountHyp, or a reparametrization
  of the circuit not of the counting tree)."
- C5'' (loop_tc0_candidates_03 STOP, lines 349-351):
  "C5'' Real-degree route: unchanged from C5' (not targeted
  this round): affine error ≈0.21, degree n^alpha
  conditional on MissingLemma_RealThrApproxHyp, UNGROUNDED."
  (The ≈ symbol above is as in the round-3 file.)

## TETHER (cited from the round-3 opening, not re-opened here)

- Fig 6 :32 "An instrument is not built from a description. It
  is improved from a worse instrument already returning
  something." Use: families A and B improve the round-3
  counting instrument at its named residual (no decreasing
  measure outside the four operations).
- Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions."
  Use: extensions below separate "bound re-applies inside
  the enlarged stratum" (recorded) from "named lemma with
  no opened support" (MissingLemma_*_v2 names).
- Fig 5 :65-66 "make the sought-for shape an ORDINARY TERM".
  Use: each new missing step is stated as an ordinary
  quantified statement ready to bind (check 5), which is
  separate from passing check 3.

## WORLD (opened only, banked rounds 1-3, nothing added)

Same six opened items as rounds 1-3 (Tier B abstract shape;
deterministic user-supplied Thm 1.2 shape; Tier A decision
only, counting open; AC0 switching row silent on THR;
Razborov Claim 4 over F2; Williams slides Tier C open).
All Fourier, rank, and polynomial computations below are
labelled candidate-internal derivations, not world claims.
Steps without support there are UNGROUNDED with
MissingLemma_* names verbatim.

## DOPPLER FIELDS (instrument readings, not evidence)

Counting rule (stated so the counts can be refused): N is
the number of distinct named open terms for the targeted
cluster at the round boundary; net shift is closed minus
spawned named terms, positive is blueshift; ETA is
remaining terms divided by net closure rate under the
stated assumption, and is recorded as undefined when the
rate is 0. Error_named is yes when the round ends on a
named failing term.

- C3'' cluster: N_before 4 ESTIMATE (branch-per-unit term,
  unchanged-(d,n) term, 2^n matching term, escape-operation
  term, from the quoted C3'' text); N_after 3 ESTIMATE
  (FourierWeightCompute term, AffineSliceCount term,
  LowDegAbsorptionCount term, spawned in families A and B
  below); net shift +1 by count (the escape-operation term
  is closed for the two manufactured families as defined,
  three narrower terms spawn); zoom depth +2 (stratum,
  then manufactured operation, then mode dichotomy);
  error_named yes (decrease exactly 0 at odd t in family A,
  rank decrease 0 for m-1 steps per block in family B).
- C5'' cluster: N_before 2 ESTIMATE (affine error term,
  degree-uniformity term); N_after 2 ESTIMATE
  (product-degree uniformity term, whole-circuit fresh
  approximation term); net shift 0; zoom depth +1
  (per-gate degree, then composed degree budget);
  error_named yes (recurrence term D1 = n^(alpha/d)).
- Combined ETA: undefined under the stated rule. The
  survivor closure rate for the TC0 estimator slot is
  still 0 across rounds 1-4 (no check-3 survivor), with
  named terms remaining, so no finite ETA is recorded.
  This is a Fig 8 budget reading, not a verdict.

## FAMILY A (C3'' top candidate): Fourier-weight restriction

DECIDES: if restricting variables to decrease the Fourier
weight above degree t, W^{>t}(f) = sum_{|S|>t} fhat(S)^2
(or the L1 analogue F^{>t}(f) = sum_{|S|>t} |fhat(S)|),
pays less than 2 branches per unit of decrease on iterated
MAJORITY, family A escapes the round-3 term (a); else the
exact decrease formula decides which stratum case re-applies.

### A-R1: decrease per restriction step (exact formula)

Candidate-internal algebra (all functions { -1,1 }-valued
on { -1,1 }^n, f_b the restriction x_i = b). Pairing each
S not containing i with S union {i}, the restricted
coefficients are a_S + b*a_{S union {i}}, hence

  (1) E_b W^{>t}(f_b) = W^{>t}(f) - W_{=t+1, i in S}(f),
  (2) E_b F^{>t}(f_b) = F^{>t}(f)
        - sum_{|T|=t} |a_{T union {i}}|
        - sum_{|T|>t} min(|a_T|, |a_{T union {i}}|).

Derivation: the b-average of (a + b*c)^2 is a^2 + c^2, and
the b-average of |a + b*c| is max(|a|, |c|); sets at level
exactly t+1 containing i drop out of the >t sum after
restriction. This is exact, no approximation.

Iterated MAJORITY counter-shape (m = B = sqrt(n), both odd;
depth 2, in the class). The function is odd, so fhat(S) = 0
for every even |S|. All inputs are symmetric. Therefore:

- t odd: level t+1 is even, weight 0. By (1) the average
  decrease is 0, and negation symmetry (f_{-b} is, up to
  negating the remaining variables, -f_b) makes the two
  branches equal, so both branches decrease W^{>t} by
  exactly 0 at the first step. Same for F^{>t} by (2):
  the level-(t+1) sum is 0 and every pair has one even
  member, so every min term is 0. Decrease exactly 0.
- t even: decrease at the first step, both branches, is
  exactly ((t+1)/n) * W_{=t+1}(f).

Computed level weights (candidate-internal, exact rational
arithmetic by block symmetry; iterated MAJORITY, m = B):

- n = 25 (m = B = 5): W_{>2} = 0.505615 initial;
  first-step decrease at t = 2 is 0.019701
  (= 3 * 0.164178 / 25), ratio 0.0390 of W_{>2}.
  At t = 1 and t = 3 the decrease is 0.000000, both
  branches, for W and for F (F_{>1} = 253.5977 unchanged).
- n = 49 (m = B = 7): t = 2 decrease 0.008396
  (W_{=3} = 0.137134), ratio 0.0158; t = 12 decrease
  0.008444, ratio 0.0767. Odd t: 0.
- n = 81 (m = B = 9): t = 2 decrease 0.004641, ratio
  0.0085; t = 12 decrease 0.004536, ratio 0.0279.
- n = 121 (m = B = 11): t = 2 decrease 0.002942, ratio
  0.0053; t = 12 decrease 0.003011, ratio 0.0152.

Reading: at the first step the decrease is either exactly
0 (odd t dial) or (t+1)/n times one level weight (even t
dial). For t = n^alpha with alpha < 1 the factor (t+1)/n
is o(1) and the level weight W_{t+1} is at most the whole
remaining mass, so no constant-fraction decrease per step
is forced by (1) on this shape; the computed ratios fall
as n grows at fixed t. The dial is not exhausted yet:
after one restriction symmetry breaks, and greedy steps
on the small case n = 9 (m = B = 3, t = 1) decrease
W^{>1} by 0, then 0.0625, then 0.109375, reaching a
constant function at step 4. That is a fixed-shape
absorption (small case, exact spectrum by brute force),
recorded as such; it does not meet check 1.

### A-R2 (zoom on A): what computing a decreasing step costs

DECIDES: if the decreasing branch (or the value W^{>t}
itself) can be computed deterministically inside
Tc0RuntimeShape for every depth-d circuit, the single-path
form survives; if computing it is coefficient counting,
families A re-enter stratum case (a) or the C1'' dichotomy.

Two modes, exhaustive for operation A as stated.

Mode A-branch: recursion branching on both values of the
chosen variable until W^{>t} = 0 (absorption). This is
syntactically stratum operation (a), input Shannon, with
t an extra leaf predicate. Leaf count is governed by the
minimum absorption depth over root-to-leaf paths. On
MAJORITY_n itself (depth 1, in the class, n odd), any
restriction sequence leaves a threshold function on the
m = n - k live variables. Its full-degree Fourier
coefficient is nonzero for every interior or boundary
nonconstant threshold (candidate-internal alternating
binomial sum: magnitude
C(m-1, (m-s-2)/2) / 2^m for odd m, twice that for even m,
at threshold sum > s; checked exactly for m up to 11 and
all s, the stated identity is the partial alternating
binomial sum), so its degree is m and W^{>t} > 0 while
m > t and the function is nonconstant. Nonconstancy holds
while k <= n/2 (the fixed bias cannot exceed the live
count), and m > t holds while k < n - t. Hence every path
has length at least min(floor(n/2) + 1, n - t), and for
t <= n/2 leaves >= 2^(floor(n/2) + 1). Exact failing term
for check 4: leaves >= 2^(n/2), saving zero against
2^n up to the exponent constant. The round-3 term (a)
re-applies verbatim, with t changing only the leaf
predicate. FAIL checks 1 and 4 in this mode.

Mode A-single-path: one path, at each node evaluate
W^{>t} (or F^{>t}) on both children and fix the argmin.
Leaves = 1, nodes evaluated 2n (the round-3 leaves term is
answered, as in C1' R1). Costs and correctness now sit
exactly in the round-3 C1'' dichotomy with potential
Pot = W^{>t}:

- Exact Pot horn: one Fourier coefficient fhat(S) is an
  expectation over the cube, i.e. a difference of two
  counts divided by 2^n. Exact evaluation of all
  coefficients above degree t costs the full transform
  (n * 2^n arithmetic operations by the naive Walsh sum
  per coefficient, same order by fast transform), and
  coefficients up to degree t+1 alone do not determine
  W^{>t} (the tail above t+1 is exactly the mass being
  measured). So exact Pot is a counting computation at
  every node, cost 2^n * poly(s) per node naive, and the
  accurately-computed potential at the root is the
  estimator problem in spectral form.
- Cheap Pot horn: level weights up to any fixed degree
  are moments over the cube; a truncated-spectrum
  potential cannot certify W^{>t} <= eps (the tail is
  invisible to it), and on iterated MAJORITY at odd t the
  true first-step decrease is 0 for every variable and
  value, so no choice rule gets a progress certificate
  at step 1 from any potential, exact or truncated.
  Absorption (W^{>t} = 0 along the path) reached in the
  n = 9 greedy computation took exact spectra at every
  child (2n evaluations per step by brute force there).

Named missing steps (ordinary statements, check 5 below):
MissingLemma_FourierWeightCompute_{d,t}: a deterministic
algorithm computing W^{>t}(f_C) (or F^{>t}) for every
depth-d size-<=n^c circuit C in Tc0RuntimeShape time;
MissingLemma_LowDegAbsorptionCount_d: counting acceptance
of a Boolean function whose Fourier degree is at most t,
in Tc0RuntimeShape time, forall (d,c). Neither is stated
in any opened source (Tier A counting is open; Claim 4
over F2 bounds correlation of F2 polynomials with Maj and
computes no real Fourier weight). UNGROUNDED.

Checks A: 1 FAIL (absorption on MAJORITY_n needs depth
>= n/2 in branch mode; single-path accuracy is the named
lemma quantified forall (d,c)); 2 FAIL as a progress
claim at odd t on iterated MAJORITY (decrease exactly 0,
exact term above), UNGROUNDED in single-path mode (the
lemma, not an error bound, is what fails first);
3 FAIL UNGROUNDED MissingLemma_FourierWeightCompute_{d,t}
and MissingLemma_LowDegAbsorptionCount_d; 4 FAIL branch
mode leaves >= 2^(floor(n/2)+1) on MAJORITY_n, FAIL
single-path mode per-node cost 2^n * poly naive / full
transform, PASS only on the fixed shape iterated
MAJORITY where block-symmetry DP computes the spectrum
in poly time (that DP is what produced the tables above
and is shape-specific); 5 shape PASS as statements
(ordinary quantified fields: circuit in, spectral weight
and runtime bound out; no new kernel field added, records
only, see Kernel note).
Family A verdict: stratum bound extends. Two dial/zoom
rounds on the top C3'' candidate are met (R1 decrease
formula and dials t odd/even and W/F, R2 mode dichotomy).

## FAMILY B (C3'' second family): rank / alphabet pivot

DECIDES: if a linear-algebraic rank measure over F2 (or
over R) of the gate-constraint matrix decreases by at
least 1 per pivot with leaves paid by the decrease, the
same-(d,n) oracle is made concrete; else record which
round-3 case the pivot operation is.

Shape B1 (rank as progress measure, branching). Bottom
layer weight matrix M (rows = bottom gates, columns =
inputs, entries = weights mod 2, or over R). Measure:
rank(M_restricted) under column deletion (fixing a
variable deletes its column and folds its contribution
into thresholds). Pivot = fix one variable, branch on
both values, as in stratum (a).

Computed trajectory (candidate-internal, exact):
iterated MAJORITY m = B = 3 (n = 9): rank over F2 and
over R both equal B = 3 initially (disjoint block
supports), and under column deletion in block order the
rank sequence by live columns 9,8,...,0 is
3,3,3,2,2,2,1,1,1,0: rank decreases by 1 every m-th
deletion and by 0 on the other m-1 deletions. Rank 0
requires deleting all n columns. Branching leaves to
rank 0: exactly 2^n along the full tree, and the
rank-decrease-per-branch ratio is 0 on most steps.
Generic-weight example (candidate-internal, 4 bottom
rows over 12 inputs, weights in [-3,3], one recorded
seed): rank R = 4 and rank F2 = 4 initially, rank stays
4 under the first 8 column deletions (live columns
12 down to 5), then falls. General bound: deleting one
column lowers rank by at most 1, and rank can stay
constant until more than (live columns - rank) columns
are deleted in the worst case, so rank is a progress
measure only after a deficit phase of length
n - rank(M) in which the decrease is 0. FAIL as a
strictly decreasing measure; as a branching recursion it
is stratum case (a) with a weaker decrease certificate
than (n,h) itself.

Shape B2 (Gaussian elimination pivot, single child,
reparametrization). Pivot on one variable and eliminate
it: over F2 substitute a parity form, over R substitute
a linear form, into the threshold sums. The counting
problem becomes counting Boolean points of an affine
slice (codimension growing by 1 per pivot, slice size
2^(n-rank) at the end) on which the gates are no longer
threshold gates in the remaining variables: an F2 parity
substituted into an integer weighted sum is a monomial
of degree equal to the parity support (in { -1,1 }
coordinates), so gate type changes from THR to
polynomial threshold, and alphabet size (distinct
partial-sum vectors to be summed over) grows exactly as
in stratum case (c). The remaining problem is
same-(d,n) in counting content: an affine-slice count
oracle. Named step:
MissingLemma_AffineSliceCountHyp_v2: for every depth-d
size-<=n^c circuit and every affine subspace of the cube
of codimension up to n, the number of slice points
accepted by C is computable to err o(1) in
Tc0RuntimeShape time. This is the SumConstraintCountHyp
slot of round 2 restated on slices; no opened source
states it (Tier A counting open). UNGROUNDED.

Shape B-rank-as-statistic check (injectivity, as in
round-2 MITM): rank of M does not determine acceptance.
Two circuits with the same bottom weight matrix and
different top thresholds have identical rank trajectories
under every deletion order and different acceptance
probabilities (top MAJORITY at different thresholds on
the same nested-threshold bottom layer). So rank alone
is not a sufficient statistic; carrying the thresholds
reintroduces the alphabet term. This is the round-2
aggregation argument applied to the rank statistic.

Checks B: 1 FAIL (rank decrease quantified forall
circuits is false as stated: decrease 0 for m-1 of every
m steps on iterated MAJORITY, exact term above);
2 PASS exact where the recursion terminates (B1 err 0;
B2 err 0 as an exact reparametrization, oracle aside);
3 FAIL UNGROUNDED MissingLemma_AffineSliceCountHyp_v2
(B2), and B1 needs no lemma but fails check 4;
4 FAIL B1 leaves 2^n to rank 0 and decrease 0 on the
deficit phase, B2 non-progress as a counting recursion
(slice dimension falls by 1 per pivot, gate type and
alphabet grow, oracle unpaid); 5 shape PASS as a
statement (matrix, rank function, slice count fields;
no kernel field added, records only).
Family B verdict: stratum bound extends. B1 is case (a)
with a non-decreasing-on-most-steps measure; B2 is case
(c) (same-(d,n) oracle, alphabet growth) after a change
of variables. The guessed escape (reparametrization of
the circuit, C3'' parenthetical) lands in case (c), not
outside it, for the elimination pivot as defined.

## FAMILY C5'' (C family): real polynomials, degree budget enforced

DECIDES: with total composed degree budgeted at n^alpha,
does the error recurrence over d levels close to o(1)
uniformly in the quantifiers, and what exact lemma is
needed; else record the recurrence term that fails.

### C5''-R1: product mode (naive substitution)

Shape: per layer l, real polynomial q_l of degree D_l
approximating gate_l on Boolean inputs with sup error
eta_l, composed by substitution without intermediate
rounding. Total degree is the product D_tot = prod_l D_l
(polynomial composition multiplies degrees; this is the
enforced-budget correction to the round-2 C5v2 dial,
which priced moments at the per-gate degree). Budget
D_tot <= n^alpha. With D_l = D_1 for all l:
D_1 <= n^(alpha/d). Error recurrence in the acceptance
metric (candidate-internal, union bound over layers):
E_l <= A_l * E_{l-1} + eta_l, with A_l the layer
amplification (A_l <= m_l by union bound over fan-in;
A_l = Theta(sqrt(m_l)) for MAJORITY layers by the
pivotal-probability computation: one input is pivotal
with probability C(m-1,(m-1)/2)/2^(m-1), and B blocks
contribute B * Theta(1/sqrt(B)) = Theta(sqrt(B)) at a
MAJORITY top). Solved:
E_d <= sum_l eta_l * prod_{k>l} A_k.
Required: eta_l = o(1 / (d * prod_{k>l} A_k)) at every l.

At fixed (d, c, alpha) the cost side passes: moment cost
n^{O(D_tot)} = 2^{O(n^alpha log n)} is inside
Tc0RuntimeShape, and the recurrence is algebra. The
uniformity side fails by the product: for each fixed
n and alpha, D_1 = n^(alpha/d) tends to 1 as d grows
(quantifier order in check 1 is forall d). At D_1 = 1
the per-gate benchmark is the affine error: best affine
(in L2, the level-1 truncation) error squared for
MAJORITY_m is W_{>1}(Maj_m), computed exactly:
m = 5: 0.296875; m = 7: 0.316406; m = 9: 0.327087;
m = 11: 0.333817 (level-1 weight W_1 tends to 2/pi by
the Stirling computation on the pivotal coefficient,
candidate-internal; the four values are exact). So
eta_1 stays above a constant (L2 error >= 0.54 at
m = 11, before amplification) whenever the budget
forces D_1 = O(1), and E_d is not o(1). Exact failing
term: D_1 = n^(alpha/d) with d unbounded in check 1
versus eta(D_1) >= c > 0 at bounded D_1 on MAJORITY
layers. If alpha is allowed to depend on d, each fixed
d is a separate conditional shape, which is check 1
FAIL by the standing rule (same disposition as round-2
C5v2-R2).

### C5''-R2 (zoom): sum / fresh mode (budget the sum, or approximate the whole circuit)

Shape R2-sum: re-approximate after each layer so degrees
add, D_tot = sum_l D_l <= n^alpha. Enforced form: each
layer-l gate, as a function of the original inputs, is
approximated directly at degree D_l (fresh approximation
per depth level, no substitution). Then the average
D_l <= n^alpha / d and the same collapse as R1 applies
when d grows at fixed n, alpha, now through the sum
instead of the product. If instead D_l is degree in the
previous layer's outputs and outputs are substituted,
degrees multiply and the mode is R1 mispriced; the sum
budget is valid only in the fresh reading.

Shape R2-fresh (whole-circuit form): one real polynomial
P_C of degree <= n^alpha approximating the acceptance
probability (equivalently sign(P_C) approximating C) to
err o(1), with coefficients computable in
Tc0RuntimeShape. This is a well-formed conditional
shape at fixed (d, c, alpha): cost passes as in R1.
Benchmark on iterated MAJORITY (candidate-internal,
exact level weights): the best degree-D L2 error squared
is W_{>D}; smallest D with W_{>D} < 0.01 computed
exactly: n = 25: D = 15; n = 49: D = 23; n = 81: D = 31;
n = 121: D = 41 (W_{>D} at D one less is >= 0.01 in each
case; truncation values are labelled benchmark, not a
necessity claim for sign approximation). Any degree-D
polynomial with L2 norm 1 has correlation at most
sqrt(W_{<=D}(f)) with f (projection onto levels <= D,
candidate-internal), so at D = n^(1/4) rounded values on
iterated MAJORITY the normalized correlation is bounded
by sqrt(1 - W_{>D}) with W_{>D} = 0.4375 at n = 121,
D = 3: correlation <= 0.75. The fresh lemma must
therefore supply degrees growing at least along the
computed benchmark on this shape; no opened source does
(Claim 4 is over F2, its correlation bound does not
transfer as support for a real approximation, round-2
disposition unchanged).

Exact missing lemma (v2 statement, ordinary term):

MissingLemma_RealThrApproxHyp_v2: for every d >= 1,
every c >= 1, and some alpha in (0,1) fixed before n,
for every n and every depth-d THR circuit C of size
<= n^c on n inputs (weights as in the sister datatype,
weight range handled by the C4'' field), there exist
real polynomials q_l, one per layer, and numbers
eta_l, A_l, lambda_l such that: (i) deg q_l <= D_l with
prod_l D_l <= n^alpha (product mode) or, in the fresh
reading, the single whole-circuit polynomial has degree
<= n^alpha; (ii) sup over Boolean layer inputs of
|q_l - gate_l| <= eta_l; (iii) per-coordinate discrete
derivative of q_l is at most lambda_l, and
sum_l eta_l * prod_{k>l} (sum_j lambda_{k,j}) = err(n)
with err(n) -> 0, the amplification factors in the sum
being part of the statement, not absorbed into eta;
(iv) all coefficients are computable and the acceptance
probability is evaluable from monomial moments in
Tc0RuntimeShape time, deterministically, with constants
independent of n (dependence on (d,c,alpha) allowed
only as fixed parameters, which is the fixed-(d,c)
reading recorded here); (v) the same alpha and the
same err shape work for all C at that (d,c). The
forall-(d,c) uniform version (alpha, constants, and
err independent of d) is a strictly stronger statement
and is not asserted: R1 shows the product budget makes
it fail on MAJORITY layers at D_1 = O(1) unless eta at
bounded degree is o(1), which the computed W_{>1}
values refute for the L2 benchmark.

Checks C5'': 1 FAIL (uniform forall (d,c) version is
refuted at the benchmark level by the product term
D_1 = n^(alpha/d); fixed-(d,c,alpha) conditional shape
only); 2 UNGROUNDED (eta(D) at the required amplified
rate is clause (ii)-(iii) of the v2 lemma; benchmark
values above are counter-terms at bounded degree, not
the lemma); 3 FAIL UNGROUNDED MissingLemma_RealThrApproxHyp_v2
(no opened source for real THR approximation at any
degree; F2 Claim 4 is silence on R, and on iterated
MAJORITY it is an obstruction in its own field);
4 PASS conditional at fixed (d,c,alpha) by the moment
cost 2^{O(n^alpha log n)} in both modes, with the
product-versus-sum degree accounting of R1/R2 enforced;
5 shape PASS as a statement (fields: polynomials,
degree bounds, eta, lambda, runtime, accuracy; mirrors
MissingLemma_RealThrApproxHyp of round 2 with the
composition clauses (i) and (iii) made explicit; no new
kernel field added, records only).
C5'' verdict: no survivor at check 3. Refined form in
STOP. The round-2 conditional cost pass survives only
after the degree budget is read as a composed budget,
which moves the failing term from per-gate eta to the
product D_1^d and to the freshness clause (i).

## GROUND-TEST TABLE (round 4)

1 forall (d,c) uniform; 2 error o(1) / progress;
3 opened support only; 4 runtime recurrence in d;
5 kernel-shape statement (records only this round).

- A Fourier branch mode: 1 FAIL; 2 decrease 0 at odd t
  on iterated MAJORITY (exact), leaves predicate only;
  3 FAIL (no opened spectral counting);
  4 FAIL leaves >= 2^(floor(n/2)+1) on MAJORITY_n;
  5 shape PASS (statement only).
- A Fourier single-path mode: 1 FAIL (lemma is the
  forall statement); 2 UNGROUNDED (progress certificate
  at step 1 is exactly 0 on the counter-shape);
  3 FAIL MissingLemma_FourierWeightCompute_{d,t},
  MissingLemma_LowDegAbsorptionCount_d;
  4 FAIL per-node exact spectrum 2^n * poly naive,
  PASS fixed-shape DP on iterated MAJORITY only;
  5 shape PASS (statement only).
- B1 rank branching: 1 FAIL (decrease 0 on deficit
  phase, exact sequence 3,3,3,2,2,2,1,1,1,0 at n = 9);
  2 PASS err 0 where terminating; 3 n/a (internal
  computation), FAIL via cost; 4 FAIL leaves 2^n to
  rank 0; 5 shape PASS (statement only).
- B2 elimination pivot: 1 FAIL (oracle quantified
  forall (d,c) and all slices); 2 PASS exact
  reparametrization, oracle aside; 3 FAIL
  MissingLemma_AffineSliceCountHyp_v2; 4 FAIL
  non-progress: (d,n) counting content unchanged,
  alphabet 2^(n-rank); 5 shape PASS (statement only).
- C5'' product mode: 1 FAIL (D_1 = n^(alpha/d), d
  unbounded); 2 FAIL at bounded D_1 on MAJORITY layers
  (W_{>1} = 0.333817 at m = 11, exact) before
  amplification, UNGROUNDED at the required eta;
  3 FAIL MissingLemma_RealThrApproxHyp_v2;
  4 PASS conditional fixed (d,c,alpha);
  5 shape PASS (statement only, v2 clauses explicit).
- C5'' sum/fresh mode: 1 FAIL (average D_l <= n^alpha/d
  collapses, or freshness is whole-circuit lemma);
  2 UNGROUNDED (benchmark D for W_{>D} < 0.01:
  15, 23, 31, 41 at n = 25, 49, 81, 121, exact);
  3 FAIL same v2 lemma; 4 PASS conditional fixed
  (d,c,alpha); 5 shape PASS (statement only).

## ITERATION LOG

- A-R1 zoom Fourier weight: odd-t dial gives decrease
  exactly 0 (both branches, W and F); even-t dial gives
  ((t+1)/n) * W_{t+1}, computed ratios 0.0390 (n = 25)
  down to 0.0053 (n = 121) at t = 2 -> R2 zoom modes.
- A-R2 zoom mode dichotomy: branch mode leaves
  >= 2^(floor(n/2)+1) on MAJORITY_n (stratum (a)
  re-applies); single-path mode is C1'' potential
  dichotomy with Pot = W^{>t} (exact = counting,
  cheap = no certificate, step-1 decrease 0 on the
  counter-shape). Two rounds on top candidate met.
- B zoom rank pivot: B1 rank sequence computed
  (decrease every m-th step on iterated MAJORITY, flat
  for 8 deletions on the generic example); B2 dial to
  elimination pivot lands in stratum case (c). Dial
  exhausted between branching (a) and oracle (c).
- C5'' R1 product budget: recurrence solved,
  D_tot = D_1^d, failing term D_1 = n^(alpha/d) -> R2
  zoom sum/fresh: sum budget collapses the same way or
  becomes the whole-circuit lemma v2 with explicit
  amplification clauses. Dials exhausted.

## KERNEL NOTE

FrontierTC0Shadow.lean UNTOUCHED this round, by the
brief (records only, no Lean edits) and by the standing
condition: no candidate survived check 3 (every family
is either refuted on a counter-shape inside its mode or
UNGROUNDED under a named MissingLemma_*_v2 statement),
so no new field was added. The v2 statements above are
recorded as ordinary quantified statements ready to
bind; binding them would not change any check outcome.
Existing fields already bind the round-2 forms
(MissingLemma_SumConstraintCountHyp,
MissingLemma_RealThrApproxHyp). No build attempted and
none needed, file unchanged. Unrelated dirty files in
the tree at round start were left untouched; only
papers/loop_tc0_gen_03.md is committed this round.

## STOP CONDITION

Outcome (ii) in extended form: no conditional survivor
at check 3, and the C3'' stratum bound is recorded as
EXTENDED to the two manufactured operation families.

Extended bound statement (candidate-internal, for the
operations as defined): over the enlarged stratum
{input Shannon, wire Shannon, constraint addition, MITM
aggregation, Fourier-guided restriction (branching or
single-path), rank pivot / Gaussian elimination}, every
operation either (1) branches >= 2 per restricted
variable with a counter-shape leaf term (MAJORITY_n
absorption depth >= floor(n/2) + 1 for Fourier branch
mode; 2^n leaves to rank 0 for rank pivot branch mode),
(2) has decrease exactly 0 on a named counter-shape
(odd t Fourier on odd iterated MAJORITY, both branches,
W and F; rank on the deficit phase of length n - rank),
(3) keeps the (d,n) counting content and grows the
alphabet (elimination pivot: affine-slice oracle,
alphabet 2^(n-rank), gate type THR to polynomial
threshold after substitution), or (4) is a single-path
potential evaluation whose exact form is coefficient
counting (FourierWeightCompute) and whose cheap form
has no progress certificate. No strictly decreasing
measure with sub-brute-force branching exists inside
the enlarged stratum for the manufactured operations;
escape now requires an operation outside the enlarged
stratum, or discharge of one of the three named v2
lemmas below. This is stratum-internal accounting for
the defined operations, not a claim about algorithms
or circuits in general.

Refined frontier:

- C1'' unchanged (potential dichotomy); family A
  single-path is its instance with Pot = W^{>t}.
- C2'' unchanged (blockwise decorrelation).
- C3''' Extended counting stratum bound: enlarged
  stratum above; new named terms
  MissingLemma_FourierWeightCompute_{d,t},
  MissingLemma_LowDegAbsorptionCount_d,
  MissingLemma_AffineSliceCountHyp_v2 (subsumed in
  shape by MissingLemma_SumConstraintCountHyp, sharper
  in content: slices, not sums). Next census: an
  operation outside the enlarged stratum, or a
  discharge route for one v2 term from opened sources.
- C4'' unchanged (weight bound skeleton only).
- C5''' Real-degree route with composed budget:
  product degree D_tot = prod D_l <= n^alpha forces
  D_1 <= n^(alpha/d); sum/fresh reading forces the
  whole-circuit clause. MissingLemma_RealThrApproxHyp_v2
  stated with degree, eta, Lipschitz/amplification, and
  moment-cost clauses explicit. Fixed-(d,c,alpha)
  conditional cost pass only; uniformity over d is the
  failing term (benchmark: W_{>1}(Maj_11) = 0.333817
  exact; fresh benchmark D for W_{>D} < 0.01 is
  15/23/31/41 at n = 25/49/81/121, exact).
- C6'' unchanged (uniformity unmet; all passes this
  round are fixed-shape DP, fixed-(d,c,alpha), or
  exact-reparametrization only).
- C7'' unchanged (skeleton exists, untouched; next
  addition requires a check-3 survivor).
- C8'' unchanged (correlated middle variables binding
  in the Fourier tail, the slice oracle, and the
  amplification product alike).

Tier A/B/C unchanged. No claim beyond generated
shapes, candidate-internal computations labelled as
such, opened-source quotations, and the round-3 kernel
state.
