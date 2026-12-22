# Loop tc0_candidates_02: TC0 candidates round 2, zoom on C1-C8 (B3c)

Scope label: P VS NP VERDICT chain item B3c. Candidates are
GENERATED CANDIDATE SHAPES tested against ground constraints.
A pass at conditional-shape level records named remaining
hypotheses only. No P=NP claim, no P!=NP claim, no lower-bound
claim, no algorithm existence claim anywhere below.

DECIDES: if a v2 shape generated against C1, C2 or C3 passes
all five ground checks with its unproven steps bound as named
kernel hypotheses, record it CANDIDATE-SURVIVES-CONDITIONAL;
if every v2 shape dies on a named constraint or an
UNGROUNDED missing lemma, record the refined frontier C1'-C8'.
HOURS: census re-read, three v2 families (two rounds on C1),
one kernel skeleton build; held apart from what it tells us.
PRIOR CASE: loop_tc0_candidates_01 (round 1, stop outcome (ii),
frontier C1-C8), loop_frontiertier_01 (Tier B shape, Tier C
open), loop_mktp_tc0 Claim 4 (opened degree bound).
ANALOGUE: n/a (candidate generation against banked constraints).
LIMIT: forall d >= 1 and forall size exponent c, with saving
uniform enough to beat simulation overhead; fixed (d,c) or
randomized-only passes do not meet ground check 1 as briefed.

CENSUS (round-1 frontier C1-C8, verbatim substance, targeted in
order): C1 deterministic-restriction gap (sampling term
1/(2·sqrt(R)) unspendable by a deterministic estimator;
enumeration costs n·(H2(p)+1-p) > n). C2 ThrTopCollapse refuted
by iterated MAJORITY at every p in (0,1). C3 joint-distribution
break at depth >= 3 (JointCount(d-1) UNGROUNDED; counting open
already at Tier A). C4 unbounded weight range W (no bound
field in the sister datatype). C5 degree obstruction at THR
(polylog degree killed by opened Claim 4; large degree
UNGROUNDED). C6 quantifier uniformity unmet. C7 missing Tier C
skeleton slot (Tc0OpenHyp = openStatement only). C8 correlated
middle variables as a typechecking constraint. Top three
unresolved items C1, C2, C3 are generated against below, plus
C5 (the brief's third example) and the C4/C8 side conditions.
C7 is answered by the skeleton built this round (Kernel note).

## TETHER (primary, verbatim, watson/FIGURES_TEXT.md opened in
round 1 and re-cited from that opening)

- Fig 6 :32 "An instrument is not built from a description. It
  is improved from a worse instrument already returning
  something." Use: v2 shapes improve the round-1 instruments
  (A2 randomized recursion, B1 grouping, B2 polynomial) at
  exactly the residual each returned.
- Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions."
  Use: a missing lemma with no opened support is
  underivable-from-slot (named, not assumed); the round-1
  kernel NOT RUN was unreachable-at-this-budget and is cured
  this round by a quiet repo, not by a new atom.
- Fig 5 :65-66 "The remedy is a discipline rather than a branch:
  make the sought-for shape an ORDINARY TERM." Use: the v2
  missing lemmas are bound as ordinary hypothesis structures
  in lean/FrontierTC0Shadow.lean (check 5), which is separate
  from passing the opened-source check 3.

Per-move DECIDES lines are recorded with each round below.

## WORLD (opened sources only; all banked in round 1, none added)

Same six opened items as loop_tc0_candidates_01 (Tier B
abstract shape; user-supplied deterministic Thm 1.2 shape;
Tier A decision-only clone scope with counting open; AC0
switching-lemma inventory row, silent on THR; Razborov
Claim 4 "Pr[p(x) = Maj(x)] ≤ 1/2 + O(t/√n)"; Williams slides
Tier C open statement). No new world source is quoted.
Every step below with no support in those items is marked
UNGROUNDED with its MissingLemma_* name verbatim.

TARGET SHAPE (unchanged from round 1): estimator fields in
CappThrThrHyp form (deterministic estimate, err Tendsto 0,
Tc0RuntimeShape runtime, accurate forall C) at arbitrary
depth d and size exponent c. This round the target slot
exists in kernel form (Tc0EstimatorHyp, FrontierTC0Shadow).

## FAMILY A v2: derandomization of A2, targeting C1 (top item)

Round A2v2-R1 (ZOOM: conditional-expectation derandomization).
DECIDES: if fixing variables block-by-block against a
potential keeps runtime below 2^(n - n^delta), derandomize
inside the A2 stratum; if the potential search itself costs
2^n, zoom to an explicit restriction family (R2).

Shape: estimator defined by recursion on live count. At each
block of k variables, evaluate the recursive estimator on all
2^k children (restricted circuits) and fix the block value
minimizing |potential(child) - potential(parent)|, potential
= the recursive estimator itself; leaves (t live vars) exact.
Error recurrence the candidate needs:
  E(n) <= E(n-k) + min_b |pot(child_b) - pot(parent)|
with the min term <= E(n) required for contraction.
Runtime recurrence: T(n) <= 2^k · T(n-k) + poly(s,n) per level,
levels n/k. Leaf count of the block decision tree is
(2^k)^(n/k) = 2^n for every dial k (k = 1: T(n) = 2·T(n-1);
k = n: brute force). Exact failing term: leaves 2^n, saving
n^delta = 0.
Dial within stratum: k ∈ {1, n^{beta}, n/2, n} all give leaf
count 2^n by the same product; no k survives. Dial exhausted.
Checks: 1 FAIL (contraction quantified over all circuits is
the missing lemma); 2 UNGROUNDED (MissingLemma_DetPotential_d:
min_b deviation contracts the error at every node, forall
depth-d size-≤n^c circuits; no opened source); 3 FAIL by
that missing lemma (no THR restriction or potential lemma is
opened); 4 FAIL exact term 2^n leaves; 5 PASS shape-binding
only (MissingLemma_ExplicitRestrictionFamilyHyp field bounds
the R2 form needed below; the potential form is not bound
because check 4 already kills it -- recorded, conservative).

Round A2v2-R2 (ZOOM: explicit family / seed block).
DECIDES: if a good restriction block can be found in
deterministic sub-brute-force time, C1 is answered by an
explicit family; if finding or verifying the block costs the
exact acceptance probability, C1 stays open as constructivity.

Shape R2a (seed block by union bound): sample R restrictions
iid; estimator = average of recursive estimates. Candidate
derivation, with C4 side condition made explicit: GIVEN a
weight bound (MissingLemma_WeightBoundHyp, exponent k), the
number of depth-d size-s=n^c circuits is 2^{O(s log n)} up to
the weight range, so log N = O(n^c log n). Per-circuit Hoeffding
failure ≤ 2·exp(-2R·err^2); union bound over N circuits needs
R >> n^c log n / err^2; at err = n^{-a}, R = n^{c+2a+1}
suffices: a good block EXISTS. Exact failing term: finding
it. Search space of blocks is (2^n)^{R} candidates; verifying
one block on the given circuit requires its exact acceptance
probability, cost 2^n (brute force over assignments, the
quantity being estimated). Deterministic runtime therefore
>= 2^n per circuit before any recursive call: FAIL check 4,
saving cancelled by verification. Without the C4 weight
bound the class at fixed (n,s) is not even finite as
modelled (weights unbounded integers), so the union bound
itself needs MissingLemma_WeightBoundHyp as a hypothesis:
check 3 FAIL, MissingLemma_ExplicitRestrictionFamily:
an explicitly generable (poly-time in n) family of
R = poly(n) restrictions whose average approximates every
depth-d size-≤n^c circuit to o(1), with generation time
inside Tc0RuntimeShape. Existence by union bound is recorded
as the round's positive sub-result; it is not an explicit
family and not an algorithm.

Shape R2b (fixed live pattern, dial p): fix one live set L,
| L | = p·n; estimator averages the recursive estimate over
ALL 2^{(1-p)n} assignments to the fixed part. Runtime
recurrence T(n) <= 2^{(1-p)n} · T(p n), leaf brute 2^t at
n_L = t. Solved: log2 T(n) = Σ_k (1-p)·p^k·n + t
= (1-p^L)·n + t = n - n_L + t ≈ n, since n_L ≈ t. Telescoping
is exact for every dial (p, t): FAIL check 4, exact term
Σ_k (1-p)p^k n + t - n = 0, saving identically zero. This
generalizes round 1's p→1 cancellation to all p.
Checks R2: 1 FAIL (explicit family quantified forall (d,c)
is MissingLemma_ExplicitRestrictionFamily, unproved);
2 PASS for R2a-randomized and R2b (R2b is exact averaging,
err = recursive err only), FAIL as a deterministic algorithm
(R2a verification, R2b telescoping); 3 FAIL UNGROUNDED as
named; 4 FAIL exact terms above; 5 PASS shape-binding
(MissingLemma_ExplicitRestrictionFamilyHyp, EXIT=0 below).
C1 verdict after two rounds: FAIL. Refined as C1' below.

Family A v2 zoom on C2 (middle-wire restriction).
DECIDES: if restricting middle wires (not primary inputs)
gives a collapse MAJORITY satisfies, C2 is answered; if the
bias or the pattern-weighting cost is Theta(1) / 2^{h1},
record and stop A.

Shape A2v2-C2: replace a random subset of layer-1 gate outputs
by constants in the DAG (live prob p per middle wire); estimate
by the depth-(d-1) estimator on the restricted DAG, either
unweighted (average over constant assignments) or weighted by
pattern probabilities Pr[middle pattern].
Unweighted dial: counter-shape nested thresholds. Layer-1
gates are MAJORITY over all inputs with thresholds t_j spread
so the median threshold equals the median input sum (true
acceptance of a majority top gate = 1/2), but mean_j Pr[gate_j
= 1] = 0.6. Replacing middle bits by independent uniform
constants moves the top majority's mean from the nested
0.5 quantile to 0.6, so the restricted acceptance probability
tends to a constant ≠ 1/2: bias ≥ 0.1 - o(1), Theta(1).
FAIL check 2, exact term bias→0.1 on the nested-threshold
shape. Further dial (fix only k middle wires): bias ≤
Σ_{fixed j} influence_j(top gate); a top gate with one
dominant weight has influence 1 for that wire, so k ≥ 1
already gives bias ≤ k = useless bound and bias = Theta(1)
on the dominant-weight shape: FAIL check 1 (forall circuits),
dial exhausted (k = 0 is no zoom).
Weighted dial: weighting needs Pr[pattern] for fixed middle
wires, a joint count over h1 ≤ s = n^c layer-1 gates:
2^{h1} patterns worst case, FAIL check 4 exact term 2^{h1}
(the B1 2^m term moved one layer down). With k = n^{beta}
fixed wires: 2^{n^{beta}} pattern terms pass check 4, but
each term is a joint count of k correlated THR outputs:
MissingLemma_MidWireRestrictionHyp (weighted form), bound in
the skeleton; UNGROUNDED check 3 (no opened source counts
correlated middle patterns at any depth ≥ 2 beyond the Tier B
depth-2 estimator shape, whose inputs are primary variables).
MissingLemma_MiddleDecorrelationHyp (C8) is the same step
stated as acceptProb preservation; also bound, also open.
C2 verdict: FAIL checks 1, 2 (unweighted), 3, 4 (weighted
full); check 5 PASS shape-binding for both missing lemmas.

## FAMILY B v2: counting repair, targeting C3 (and C4)

Round B1v2-R1 (ZOOM: sum-splitting convolution).
DECIDES: if splitting the top sum removes the 2^m term
without keeping depth d, C3 is repaired; if each group count
is again a depth-d count, zoom to input splitting (R2).

Shape: split top fan-in into halves; group assignments by
(S1, S2), partial weighted sums of middle outputs. Group
count ≤ (2W+1)^2, polynomial GIVEN MissingLemma_WeightBoundHyp
(C4, W ≤ n^{O(1)}). Each group count is #{x : S1(x) = a and
S2(x) = b}: two THR constraints over depth-(d-1) outputs, a
counting problem for a depth-d circuit (size s + O(1), same
n). Recurrence: Tcount_d(n,s) ≤ poly(W) · Tcount_d(n, s+O(1))
with (depth, n) unchanged: no progress measure decreases.
Exact failing term: progress tuple (d, n) → (d, n). Dial
split into L chunks: groups ≤ (2W+1)^{L-1}, depth still d for
every L ≥ 2; dial exhausted. Checks: 1 FAIL (recursion never
reaches a (d-1) base); 2 PASS (exact counts, err = 0);
3 FAIL UNGROUNDED MissingLemma_SumConstraintCountHyp
(skeleton-bound this round); 4 FAIL by the unchanged
recurrence (no solution inside Tc0RuntimeShape is derivable);
5 PASS shape-binding.

Round B1v2-R2 (ZOOM: meet-in-the-middle on inputs).
DECIDES: if bottom-layer partial sums admit a polynomial-size
sufficient statistic, MITM replaces 2^m; if generic gate
weights force 2^{n/2} distinct partial vectors per half with
2^n pair matching, C3 stays open.

Shape: enumerate halves x1, x2 (2^{n/2} each); bottom partial
vector v(x_half) ∈ Z^{h1} of per-gate weighted sums; combine
by componentwise addition, thresholds, top sum.
Counter-shape (generated): h1 gates with generic independent
weights over all inputs. The 2^{n/2} partial vectors of one
half are generically distinct (no collapse to a low-dimensional
statistic: thresholds t_j are quantified after any aggregation
map A, and the top function of v1 + v2 depends on each
coordinate separately, so A must be injective on realized
vectors). Pair matching cost = 2^{n/2} · 2^{n/2} = 2^n:
FAIL check 4, exact term 2^n pairs, saving zero. Positive
sub-shape recorded: shared-weight gates (all MAJORITY) collapse
v to one integer partial sum and MITM groups collapse -- but
that is a fixed-shape saving, FAIL check 1 (forall circuits).
Missing lemma named: MissingLemma_MITMFactor_d (a poly-size
aggregation sufficient for every depth-d circuit), subsumed
in skeleton form by MissingLemma_SumConstraintCountHyp.
Checks: 1 FAIL, 2 PASS (exact), 3 FAIL UNGROUNDED as named,
4 FAIL exact term 2^n, 5 PASS shape-binding via the C3 field.

## FAMILY C v2 (B2 replacement): real polynomials, targeting C5

Round C5v2-R1 (ZOOM from F2 to real affine substitution).
DECIDES: if substituting real affine forms for THR gates and
composing keeps acceptance error o(1), the F2 Claim-4
obstruction is bypassed; if the composed form is a single
affine threshold with Theta(1) disagreement on iterated
MAJORITY, dial degree up (R2) under a named missing lemma.

Shape: each THR gate = sign of an affine form over R (exact,
degree 1 before rounding). Substitute affine forms upward
without rounding: the composed polynomial is affine in x, a
single THR gate. Counter-shape: depth-2 iterated MAJORITY,
√n blocks of size √n. Candidate-internal CLT derivation: per
block, correlation between block sum and its majority sign is
sqrt(2/pi) ≈ 0.798; the aggregate single-threshold gate vs
iterated majority disagreement tends to
arccos(sqrt(2/pi))/pi ≈ 0.21. Exact failing term: error
≈ 0.21, not o(1). FAIL check 2. (Labelled generated
derivation, not a world claim; the symmetric affine dial is
the best case by block symmetry, unequal weights do not
restore o(1) because a single threshold gate's correlation
with the iterated function stays bounded below 1.)
Checks: 1 FAIL, 3 FAIL (MissingLemma_RealThrApproxHyp, real
composition through ≥ 2 THR layers; no opened source --
Claim 4 is over F2 and does not transfer as support),
4 PASS (affine substitution is poly-time), 5 PASS
shape-binding.

Round C5v2-R2 (dial degree D over R).
DECIDES: if degree-D real approximation of each THR gate at
D = n^{alpha} composes to o(1) total error within
Tc0RuntimeShape moment cost, record conditional survival
subject to the named lemma; else C5' records the exact
uniformity term that fails.

Shape: degree-D real polynomial p_j approximating gate j with
per-gate error eta; compose with rounding absorbed into eta
per layer; acceptance prob from monomial moments, cost
n^{O(D)}. Error recurrence: E_d ≤ (∏_ell A_ell) · eta + eta
form, A_ell = amplification of layer ell (≤ fan-in m_ell by
union bound; = Theta(sqrt(m_ell)) for MAJORITY layers).
Dial D = n^{alpha}, alpha ∈ (0,1): moment cost
2^{O(n^{alpha} log n)} inside 2^{n - n^delta}: check 4 PASS
conditional on the lemma. Error: eta(D) for arbitrary-weight
THR gates at D = n^{alpha} with eta = o(n^{-c} · d^{-1} ·
∏ A_ell^{-1}) simultaneously at every layer is exactly
MissingLemma_RealThrApproxHyp quantified over all (d, c):
check 2 UNGROUNDED, check 3 FAIL UNGROUNDED (no opened source
for real-field THR approximation at any degree; the F2 bound
of Claim 4 is an obstruction there, silence here), check 1
FAIL (the forall-(d,c) uniformity is the lemma itself; as d
grows the required eta shrinks by ∏ A_ell while D = n^{alpha}
is dialled per fixed (d,c) only). Check 5 PASS shape-binding
(field bound, EXIT=0 below). Conditional-shape survival is
NOT recorded: check 3 as briefed requires opened support,
and naming the lemma in kernel form (check 5) does not supply
it. This distinction is the round's C5' residue.

## GROUND-TEST TABLE (v2 candidates, all checks)

1 quantifier forall (d,c) uniform; 2 error o(1) after d
levels; 3 gate behaviour, opened sources only; 4 runtime
recurrence solved in d; 5 kernel skeleton shape-binding.

- A2v2-R1 conditional expectation: 1 FAIL; 2 UNGROUNDED
  MissingLemma_DetPotential_d; 3 FAIL (missing lemma);
  4 FAIL leaves 2^n all k; 5 shape PASS (C1 field; potential
  form unbound, conservative).
- A2v2-R2a seed block: 1 FAIL; 2 PASS randomized/existence
  (R = n^{c+2a+1} given C4 bound), FAIL deterministic;
  3 FAIL MissingLemma_ExplicitRestrictionFamily (also needs
  MissingLemma_WeightBoundHyp for finiteness of the class);
  4 FAIL verification 2^n, search (2^n)^R; 5 shape PASS.
- A2v2-R2b fixed pattern: 1 FAIL; 2 PASS (exact averaging);
  3 n/a restriction lemma, FAIL via C7/C8 fields at depth d;
  4 FAIL telescoping sum = n exactly, all (p,t);
  5 shape PASS (same C1 field).
- A2v2-C2 middle-wire: unweighted 1 FAIL (dominant-weight
  influence 1), 2 FAIL bias→0.1 nested thresholds (full) /
  k·1 bound (k wires), 3 FAIL, 4 PASS at k=n^{beta} unweighted
  (cost trivially poly in estimator calls) but error already
  failed; weighted 4 FAIL 2^{h1} full / PASS conditional
  2^{n^{beta}} at k=n^{beta}, 3 FAIL
  MissingLemma_MidWireRestrictionHyp +
  MissingLemma_MiddleDecorrelationHyp; 5 shape PASS.
- B1v2-R1 sum splitting: 1 FAIL ((d,n) unchanged);
  2 PASS exact; 3 FAIL MissingLemma_SumConstraintCountHyp;
  4 FAIL non-progress recurrence all L; 5 shape PASS.
- B1v2-R2 MITM: 1 FAIL (shared-weight sub-shape only);
  2 PASS exact; 3 FAIL MissingLemma_MITMFactor_d (subsumed
  by C3 skeleton field); 4 FAIL 2^n pairs generic weights;
  5 shape PASS via C3 field.
- C5v2-R1 affine over R: 1 FAIL; 2 FAIL error ≈0.21
  iterated MAJORITY; 3 FAIL MissingLemma_RealThrApproxHyp;
  4 PASS; 5 shape PASS.
- C5v2-R2 degree D=n^{alpha}: 1 FAIL uniformity = lemma;
  2 UNGROUNDED eta(D) forall (d,c); 3 FAIL UNGROUNDED;
  4 PASS conditional (2^{O(n^{alpha} log n)});
  5 shape PASS.

## KERNEL (lean/FrontierTC0Shadow.lean, BUILT this round)

Repo quiet at build check (no lean/lake processes before the
single serialized build). Standalone: imports SlotIIAtom only;
`lake env lean FrontierTC0Shadow.lean` from lean/, EXIT=0.
Axiom audit printed in file, standard trio
[propext, Classical.choice, Quot.sound] on all projections
except weightBound_conditional ([propext] only); 0 sorryAx;
no instance of any hypothesis structure claimed. Contents:
Tc0RuntimeShape and NoTc0Shape mirrors; Tc0EstimatorHyp slot
fields (estimate/err/runtime/fast/err_tendsto_zero/accurate)
-- the C7 slot, hypotheses only; Tc0TransferHyp.transfer and
tc0_slot_conditional (transfer shape only); and one named
structure per refused step:
MissingLemma_ExplicitRestrictionFamilyHyp (C1),
MissingLemma_MidWireRestrictionHyp (C2),
MissingLemma_MiddleDecorrelationHyp (C8),
MissingLemma_SumConstraintCountHyp (C3),
MissingLemma_WeightBoundHyp (C4),
MissingLemma_RealThrApproxHyp (C5), each with a conditional
projection theorem. Check 5 verdict: PASS as shape-binding
for every v2 candidate above; this is a statement that the
missing lemmas are now ordinary terms (Fig 5 :65-66), not
that any is true. Round 1's NOT RUN is cured; no candidate
gains a check-3 pass from it.

## ITERATION LOG

- C1/R1 zoom conditional expectation: dial k exhausted
  (leaves 2^n all k) -> R2 zoom explicit family.
- C1/R2 dial p in fixed-pattern averaging: telescoping exact
  for all (p,t) -> stratum exhausted; seed-block existence
  recorded positive, constructivity missing.
- C2 zoom middle wires: unweighted dial k exhausted by
  dominant-weight influence; weighted dial k=n^{beta} passes
  cost, fails opened-support check. Stratum exhausted.
- C3/R1 zoom sum splitting: dial L exhausted (depth unchanged
  all L) -> R2 zoom MITM; generic-weight counter-shape gives
  2^n pairs. Stratum exhausted.
- C5/R1 zoom real affine: error ≈0.21 -> R2 dial D=n^{alpha}:
  cost passes conditional, uniformity is the missing lemma.
Two rounds minimum on C1 met (R1, R2); two rounds each on
C3 and C5 as well.

## STOP CONDITION

No v2 candidate passes all five checks; conditional-shape
survival is NOT recorded for any candidate (check 3 fails by
UNGROUNDED missing lemma or by opened counter-bound in every
case, and check 5 shape-binding does not cure check 3).
Outcome (ii) again: refined frontier C1'-C8':

- C1' Deterministic conversion is a constructivity gap, not
  an existence gap: union bound gives a good restriction
  block of size n^{c+2a+1} GIVEN C4' (weight bound), but
  finding/verifying it costs exact counting 2^n, potential
  search has 2^n leaves, and fixed-pattern averaging
  telescopes to exponent n exactly. Next census: explicit
  family construction or a verification-free estimator.
- C2' Middle-wire restriction: unweighted bias Theta(1)
  (nested thresholds 0.1; dominant-weight influence 1);
  weighted form needs correlated pattern counts
  (MissingLemma_MidWireRestrictionHyp /
  MissingLemma_MiddleDecorrelationHyp, skeleton-bound, open).
- C3' Counting interaction at depth ≥ 3 relocated, not
  repaired: sum-splitting keeps (d,n) fixed (MissingLemma_
  SumConstraintCountHyp); MITM needs an aggregation that
  generic weights force to be injective on 2^{n/2} partial
  vectors, giving 2^n pairs (MissingLemma_MITMFactor_d).
- C4' Weight bound is now a named skeleton field
  (MissingLemma_WeightBoundHyp) and is load-bearing already
  for class finiteness in C1'; still unproved for the
  sister datatype, which does not model weight bit-length.
- C5' Real-field degree route: affine composition error
  ≈0.21 on iterated MAJORITY (candidate-internal CLT);
  degree n^{alpha} passes cost conditional on
  MissingLemma_RealThrApproxHyp quantified forall (d,c),
  which no opened source supports (Fail 3, not refuted).
- C6' Uniformity: every conditional pass remains at fixed
  (d,c), fixed alpha, or randomized/existence reading;
  forall d, forall c uniform saving still unmet.
- C7' Skeleton slot EXISTS (FrontierTC0Shadow, EXIT=0,
  trio, 0 sorryAx, no instance): Tc0EstimatorHyp +
  Tc0TransferHyp + six MissingLemma_* structures. Next
  census item is discharging or refuting a named field,
  not creating the slot.
- C8' Correlated middle variables now a named field
  (MissingLemma_MiddleDecorrelationHyp) and the binding
  constraint in A2v2-C2, B1v2-R1 and B1v2-R2 alike.

Tier A/B/C statuses unchanged from round 1. No claim beyond
candidate shapes, recurrences computed in-room, opened-source
quotations, and the kernel build result above.
