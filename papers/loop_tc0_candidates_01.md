# Loop tc0_candidates_01: TC0 candidate generation and ground testing (B3c)

Scope label: P VS NP VERDICT chain item B3c. Candidates below are
GENERATED CANDIDATE SHAPES tested against ground constraints.
Survival would mean conditional-shape survival only. No P=NP claim,
no P!=NP claim, no lower-bound claim, no algorithm existence claim
is made anywhere in this record.

DECIDES: if a generated depth-recursion or counting shape survives
all five ground checks at conditional level, record it as
CANDIDATE-SURVIVES-CONDITIONAL with named remaining hypotheses;
if every generated shape dies on a named attached constraint,
record that constraint list as the refined frontier.
HOURS: census plus two families, minimum two dial/zoom rounds each,
one optional kernel skeleton; held apart from what it tells us.
PRIOR CASE: loop_frontiertier_01 (Tier B depth-2 CAPP shape, Tier C
open), loop_frontiertier_02 (Tier B2 does not move Tier C),
loop_bridgeequiv_03 (Williams transfer fields), loop_mktp_tc0
Razborov Claim 4 (opened degree bound for MAJORITY).
ANALOGUE: n/a (candidate generation against banked constraints;
no analogue is evidence).
LIMIT: at arbitrary constant depth d and size exponent c the
candidate constants must still beat simulation overhead; a
fixed-d or fixed-c saving does not meet the stated ground check.

QUESTION (effect terms): Tier B banks a depth-2 THR-THR CAPP shape
at USER-SUPPLIED-VERBATIM provenance with abstract corroboration.
Tier C full TC0 (arbitrary constant depth d) is open. Effect if
candidates are not generated and tested in the open: a depth-2
shape could be quoted at arbitrary depth by silently dropping the
depth restriction, or a candidate could fail on an unnamed term
and be retried unchanged.

DOMAIN CENSUS (before any candidate):
- R: arity 5 (depth d, size exponent c, input length n, error
  budget, runtime budget); symmetry: none between d and c (depth
  composes layers, c bounds gate count); scale: one candidate per
  (d,c) pair, asymptotic in n.
- Tier B domain: actors = depth-2 THR-THR circuits, CAPP estimator,
  Williams transfer field; currency = opened record text;
  anchor = lean/FrontierTierShadow.lean fields quoted below.
- Tier C domain: actors = arbitrary constant depth threshold
  circuits, hypothetical estimator, hypothetical transfer;
  currency = same fields, missing at arbitrary d; anchor = none
  in repo (Tc0OpenHyp is a separation shape only, quoted below).
- Counting domain: actors = ACC0-THR decision decider, #SAT
  oracle shape, joint-distribution step; currency = clone scope
  note (decision only, counting open); anchor = AccThrDeciderHyp.
- Union: Tier B and Tier C overlap on the estimator and transfer
  fields; the union domain is the arbitrary-depth estimator, its
  own loop: that is what generation below tests.
- Order by dependency (Fig 3 shape): estimator shape first, error
  composition second, runtime-versus-overhead race third,
  transfer field last. A candidate fails at the first broken link.

## TETHER (primary, verbatim from watson/FIGURES_TEXT.md, opened)

- Fig 6 :32 "An instrument is not built from a description. It is
  improved from a worse instrument already returning something."
  Use: Tier B CAPP is the worse instrument already returning a
  depth-2 shape; candidates must extend that instrument, and the
  extension step is where the test bites.
- Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget
  are different facts, and they issue different instructions."
  Use: a missing THR restriction lemma is underivable-from-slot
  (go outside: name the lemma); ECCC full text blocked in
  loop_frontiertier_01 is unreachable-at-this-budget.
- Fig 5 :65-66 "The remedy is a discipline rather than a branch:
  make the sought-for shape an ORDINARY TERM. Write down what an
  answer would look like, bind it, and let it accrue a residual
  like anything else."
  Use: each candidate below is written as an ordinary term with
  named fields, so a ground check can refuse it by field name.

No figure line governs threshold-gate restriction behaviour; that
quantity is sent to the opened world record below, per domain,
never averaged with a figure verdict.

## WORLD (opened sources only, quoted from repo records)

1. Tier B abstract (loop_frontiertier_01 lines 87-92, Semantic
   Scholar API opened in that room): "designing a new
   2^(n-n^Omega(eps))-time algorithm for estimating the acceptance
   probability of an XOR of two n^2.5-eps-size THR-THR circuits,
   and apply Williams' algorithmic method to obtain the desired
   lower bound" (exponent grouping as rendered there; not relied
   on beyond shape). Predicts: a depth-2 estimator plus transfer
   is the banked shape. Status: corroborates Tier B shape only.
2. Tier B user-supplied Thm 1.2 shape (loop_frontiertier_01 lines
   166-168): "deterministic algorithm for CAPP for
   Phi2-THR_{O(n^2.5-eps)}-THR, error o(1), in O(2^(n-n^O(eps)))
   time". Predicts: the estimator field is deterministic.
   Status: provenance stays USER-SUPPLIED-VERBATIM.
3. Tier A clone scope (loop_frontiertier_01 lines 148-150): the
   clone decider is DECISION form only; "the counting (#SAT)
   theorem of Williams 2014 Thm 1.2 via 2l symmetric Bit_i
   circuits remains open upstream" (wording as banked there).
   Predicts: no counting field exists at Tier A to extend for
   free. Status: corroborates the counting gap.
4. Switching-lemma inventory row (loop_instrument_inventory line
   148): "random restrictions / switching lemma (Furst-Saxe-Sipser
   1984; Yao 1985; Hastad 1986, as classified in Razborov-Rudich
   1997)" with effect "width/depth collapse under a random
   restriction" and result "PARITY not in AC0". Predicts: the
   opened switching material is about AC0 width/depth collapse.
   It states nothing about threshold gates at depth above 2.
   Status: silent on THR restriction (used as such below).
5. Razborov degree bound (loop_mktp_tc0 lines 138-140, Rutgers
   lecture notes opened in that room): Lemma 3 degree
   "deg(p) ≤ (log(s/ϵ))^d always" for AC0 circuits over F2, and
   Claim 4: "For all polynomials p(x1,...,xn), deg(p) = t,
   Pr_{x∈{0,1}^n}[p(x) = Maj(x)] ≤ 1/2 + O(t/√n)." Predicts: a
   low-degree F2 polynomial route pays agreement at most
   1/2 + O(t/sqrt(n)) on a MAJORITY (threshold) gate. Status:
   corroborates the Family B degree obstruction at polylog t.
6. Tier C open statement (loop_frontiertier_01 lines 173-181,
   Williams slides opened in loop_williams_sources_01):
   "ACC0 is contained in TC0 is contained in NC1" and "Big Open
   Problem: NEXP not in TC0, or even E^NP not in TC0 (Although we
   believe P is not in TC0)". Predicts: no full-TC0 estimator is
   banked. Status: corroborates Tier C open.

No other world source is quoted in this record. Steps with no
opened support are marked UNGROUNDED with the exact missing lemma
named, per ground check 3.

## CENSUS DIFF (Tier B depth-2 vs Tier C arbitrary d)

Exact skeleton fields relied on (lean/FrontierTierShadow.lean,
read-only sister, opened this pass):

CappRuntimeShape (lines 230-233):
  def CappRuntimeShape (t : Nat → Nat) : Prop :=
    ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ M : Nat, ∀ n,
        (t n : ℝ) ≤ M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M

CappThrThrHyp (lines 255-262):
  structure CappThrThrHyp where
    estimate : ∀ {n h : Nat}, XorThrThr2 n h → ℝ
    err : Nat → ℝ
    runtime : Nat → Nat
    fast : CappRuntimeShape runtime
    err_tendsto_zero : Filter.Tendsto err Filter.atTop (nhds 0)
    accurate : ∀ {n h : Nat} (C : XorThrThr2 n h),
      |estimate C - C.acceptProb| ≤ err n

AccThrDeciderHyp (lines 116-122):
  structure AccThrDeciderHyp (Circ : Type) (inputLen : Circ → Nat)
      (evalSat : Circ → Prop) where
    exists_decider : ∃ (ε δ c₀ : ℝ), 0 < ε ∧ ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∃ (decideSAT : Circ → Bool) (T : Circ → Nat),
        (∀ c, decideSAT c = true ↔ evalSat c) ∧
        ∃ M : Nat, ∀ c,
          (T c : ℝ) ≤ M * (2 : ℝ) ^ ((inputLen c : ℝ) - c₀ * (inputLen c : ℝ) ^ δ) + M

Tc0OpenHyp (lines 314-325):
  def Tc0SeparationShape (hasTc0 : Nat → Prop) : Prop :=
    ¬ ∀ n, hasTc0 n
  structure Tc0OpenHyp (hasTc0 : Nat → Prop) where
    openStatement : Tc0SeparationShape hasTc0

CORRECTION TO THE ROOM BRIEF, recorded from opened text: the
brief speaks of a "forall d forall c" quantifier shape inside
Tc0OpenHyp. The banked Tc0OpenHyp has no d field, no c field, no
estimator field, and no runtime field. Its only field is
openStatement : ¬ ∀ n, hasTc0 n. Ground check 1 below therefore
tests candidates against the brief's stated quantifier demand
(forall d ≥ 1, forall size exponent c, saving uniform enough to
beat simulation overhead), and separately records that the
skeleton field to receive such a candidate does not yet exist.
That absence is itself an attached obligation (A-item 5).

Williams transfer fields (read-only sister
lean/BridgeEquivShadow.lean, lines 97-99 and 130-131):
  def FastSatShadow (t : Nat → Nat) : Prop :=
    ∃ (k M : Nat), 0 < k ∧ ∀ n,
      (t n : ℝ) ≤ M * (2 : ℝ) ^ n / ((n : ℝ) + 2) ^ k
  structure WilliamsSepTransferHyp (t : Nat → Nat) (hasPoly : Nat → Prop) where
    transfer : FastSatShadow t → NoPolySizeShape hasPoly
and FrontierTierShadow lines 280-281:
  structure ThrThrLowerHyp (t s : Nat → Nat) where
    transfer : CappRuntimeShape t → NoThrThrSizeShape s

INVARIANT (transfers unchanged from Tier B to Tier C):
- I1 CAPP estimator form: an estimate function, an err function
  with err_tendsto_zero, an accurate field
  |estimate C - acceptProb| ≤ err n. Same form at any depth; the
  circuit type feeding it is what changes.
- I2 Williams implication shape: a runtime-shape antecedent and
  a named transfer field (ThrThrLowerHyp.transfer above;
  WilliamsSepTransferHyp.transfer in the sister file). The
  diagonalization step is carried by the field, not proved by
  either skeleton.
- I3 Runtime-versus-overhead race shape: CappRuntimeShape form
  M * 2^(n - c₀ n^δ) + M against a simulation overhead that the
  transfer field absorbs. A candidate must still land in this
  form (or in FastSatShadow form) for the transfer to typecheck.
- I4 Decision-versus-counting boundary at Tier A: AccThrDeciderHyp
  has a decideSAT correctness field and no counting field.

FELL OFF (present at Tier B, absent or false at arbitrary d):
- F1 The depth-2 restriction: XorThrThr2 is one hidden THR layer
  plus one output THR gate (lines 162-165). No depth-d datatype
  exists in the sister file.
- F2 Depth-2-specific estimation content: the Tier B estimator's
  correctness is exactly the user-supplied Thm 1.2 shape at
  depth 2 (world item 2). Nothing in the banked record states
  the estimator step at depth ≥ 3.
- F3 The size exponent 2.5 - eps: ThrThrSizeShape (lines
  236-237) is ∃ ε > 0, s n ≤ n^(5/2 - ε). At arbitrary depth the
  size bound a candidate must respect is n^c for general c, and
  every c ≥ 1 must be covered (ground check 1).

ATTACHED (new obligations at arbitrary d):
- A1 Error accumulation over d levels: a per-level error term
  must compose to o(1) after d levels with constants in d shown.
- A2 Restriction/switching behaviour of threshold gates at
  depth > 2: the exact lemma that a restricted top THR layer
  collapses, or that a restricted depth-d circuit re-enters the
  estimator class at depth d-1. No opened source states this
  for THR (world item 4 is AC0 switching only).
- A3 Uniformity of constants and saving in d: CappRuntimeShape
  constants (ε, δ, c₀, M) may a priori depend on (d,c); ground
  check 1 as briefed demands a saving uniform enough to beat
  simulation overhead for every d ≥ 1 and every c. A saving
  that exists only for one fixed d or one fixed c fails it.
- A4 Correlated middle variables: gates above layer 1 take as
  inputs outputs of lower gates, deterministic functions of the
  primary inputs. An estimator recursion that assumes
  independent layer-2 inputs does not typecheck against the
  circuit semantics (ThrGate.eval shape, lines 148-156, lifted
  level by level).
- A5 Missing skeleton slot: Tc0OpenHyp carries only
  openStatement : ¬ ∀ n, hasTc0 n (quoted above). A surviving
  candidate would need new fields (estimator at depth d, err,
  runtime, accurate) that do not exist yet; Tier B2 sine nets
  were recorded in loop_frontiertier_02 as not moving Tier C,
  and that ruling stands.

## TARGET SHAPE A CANDIDATE MUST MATCH

A Tier C estimator candidate, to feed any transfer at depth d
and size exponent c, would need fields of the CappThrThrHyp
form, generalized: estimate_d for depth-d circuits of size
≤ n^c, err_d : Nat → ℝ with Tendsto err_d atTop (nhds 0),
runtime_d with CappRuntimeShape runtime_d (constants may be
allowed to depend on (d,c) only where a check explicitly
permits it), and accurate: ∀ C, |estimate_d C - acceptProb C|
≤ err_d n. Note C.acceptProb at depth d is itself a missing
definition (A5): only the depth-2 acceptProb exists in the
sister file (lines 192-194). Each family below is tested
against this target.

## FAMILY A: random-restriction recursion (ZOOM to depth elimination)

Round A1 (dial within stratum: restriction rate p).
Candidate shape: restrict each primary input independently with
live probability p; claim the top THR layer collapses (gates
become constant or depth drops) with probability ≥ 1 - q_d(p,n);
estimate by averaging R restrictions of the depth-(d-1)
estimator. Error shape assumed by the candidate:
  E_d(n) ≤ E_{d-1}(p n) + s · q_d(p,n) + 1/(2·sqrt(R))
where s = n^c is a union bound over top gates and the last term
is the sampling RMS for an average of R values in [0,1].
Runtime shape assumed:
  T_d(n) ≤ R · poly(s,n) + R · T_{d-1}(p n).

Dial settings tested:
- A1.p1: p = n^{-a}, 0 < a < 1 (live count ≈ n^{1-a}).
- A1.p2: p = 1 - n^{-b}, 0 < b < 1 (live count ≈ n - n^{1-b}).
Counter-shape (generated, exact): the iterated-majority depth-d
circuit, every gate a MAJORITY of its fan-in, top fan-in m with
1 ≤ m ≤ s. Under any restriction with 0 < p < 1, a MAJORITY gate
on a nonempty live set restricts to a MAJORITY gate on the live
inputs (threshold shifted by the fixed part); it does not become
constant and the total depth does not drop. Depth drop occurs
only on the event that every top-gate fan-in is fully fixed.
So on this shape the collapse-failure term is q_d(p,n) = 1 for
depth purposes at both dial settings, and at the endpoints
p = 0 (no live inputs, restricted acceptance prob is a single
0/1 value, sampling term is Theta(1) per restriction) and
p = 1 (no restriction, no saving). The dial space p ∈ [0,1] is
therefore exhausted for A1 by direct inspection of the
counter-shape: FAIL ground check 3 (gate behaviour), exact
failing term q_d(p,n) = 1 on iterated MAJORITY, at every p.
Missing lemma named: ThrTopCollapse(d,p): for every depth-d
THR circuit of size ≤ n^c, Pr_restriction[top layer collapses
or depth drops] ≥ 1 - q with s·q = o(1). UNGROUNDED: no opened
source states any THR restriction collapse (world item 4 covers
AC0 switching only), and the counter-shape refutes the lemma as
stated for MAJORITY top gates.

Zoom A2 (new stratum: same-depth recursion on fewer variables).
Drop depth elimination. Restrict primary inputs (live prob p),
recurse on the SAME depth d at p·n inputs, average R
restrictions, stop at n_L = t = n^{beta} with exact enumeration
over t inputs at leaves. Recurrences (candidate-internal):
  E(n) ≤ E(p n) + 1/(2·sqrt(R(n))),  R(n) = ceil(n^{2a}), a > 0
  T(n) ≤ R(n)·T(p n) + poly(s,n),    T(t) ≤ 2^t · poly(s)
Solved explicitly. Error: with L = ceil(log(n/t)/log(1/p))
levels, E(n) ≤ Σ_{k=0}^{L-1} 1/(2·(n·p^k)^a), a geometric sum
dominated by its last term, ≤ Theta(t^{-a}) = Theta(n^{-a·beta})
= o(1). Runtime: log2 T(n) ≤ t + Σ_k log2 R(n_k) + L·log2 poly(s)
≤ n^{beta} + O((log n)^2 / log(1/p)) + O(c·(log n)^2), i.e.
T(n) = 2^{n^{beta} + O((log n)^2)} · poly factors. So on a
RANDOMIZED reading (fresh random restrictions at each node,
union bound over exp(O((log n)^2)) nodes absorbed by taking
R larger by a constant factor in the exponent), checks 2 and 4
pass for each fixed (d,c,p,a,beta).
Dial derandomization (the zoom's own dial): replace fresh
random restrictions by a deterministic estimator, as the target
field requires (estimate : XorThrThr2 n h → ℝ is a function;
accurate is ∀ C, no coins, no success-probability field; world
item 2 says "deterministic algorithm"). Two deterministic
routes, both computed:
- Enumerate all restrictions at the top node: count
  C(n, p n) · 2^{(1-p)n}, log2 count = n·H2(p) + (1-p)·n - O(log n)
  where H2 is binary entropy (counting identity, candidate
  internal). For 0 < p < 1, H2(p) + 1 - p > 1 (at p = 1/2 it is
  1.5), so this route costs ≥ 2^{n(1+delta)}·T(p n) before any
  recursion: FAIL check 4, exact term n·(H2(p) + 1 - p) > n.
  Dial p → 1 (p = 1 - n^{-b}): H2(p) + 1 - p → 1 from above and
  the enumeration log is ≈ n^{1-b}·(log terms), which exactly
  cancels the recursion saving n - p n = n^{1-b}: net exponent
  ≥ n - o(n^{1-b}), no n^δ saving survives. Dial exhausted.
- Enumerate assignments exactly (brute force over fixed and
  live parts): 2^n total, saving term n^δ = 0: FAIL check 4.
The sampling bound in the randomized reading is a statement
about the choice of restriction set; a deterministic estimator
must either enumerate (costed above) or locate a good
restriction set for the given circuit, and verifying goodness
costs the exact acceptance prob it is trying to estimate.
Missing lemma named: DetRestrictionSet(d,c,p,R): a
deterministically computable set of R restrictions whose
average restricted acceptance prob approximates every depth-d
size-≤n^c circuit to o(1), at the stated runtime. UNGROUNDED
(no opened source), and check 5 fails structurally: the target
estimate field has no randomness to budget the 1/(2·sqrt(R))
term against.
A2 verdict: FAIL checks 1, 4, 5 on the deterministic reading
the skeleton demands; PASS checks 2, 4 only on a randomized
reading the skeleton cannot express. Gate check 3: no
restriction lemma for THR is used in A2 (same-depth recursion
needs none), but recursion legality at depth d for p·n inputs
is exactly A4/A5: the depth-d estimator and acceptProb do not
exist in the skeleton, so the recursion has no base fields to
land on. Recorded as FAIL check 3 by missing-lemma, not by
counter-shape.

## FAMILY B: counting route (ZOOM to algebraic/counting)

Round B1 (dial within stratum: grouping of the joint count).
Candidate shape: exact acceptance prob via the joint
distribution of the layer below the top gate. Let m = top-gate
fan-in, weights w_j, W = Σ_j |w_j|. Top gate accepts iff
Σ_j w_j·y_j ≥ t over middle outputs y_j.
- B1.dial1 (output-vector grouping): enumerate all 2^m middle
  output vectors; for each, one (#SAT/counting) call at depth
  d-1. Runtime factor ≥ 2^m. A size-s=n^c depth-d circuit may
  have m = s = n^c: factor 2^{n^c}. For c = 2 (admitted by
  "forall c"), 2^{n^2} ≫ 2^n: FAIL check 1 (forall c) and
  check 4, exact term 2^m with m = n^c, c > 1. Error is 0:
  check 2 passes. Dial m ≤ (1-δ)·n·log 2 would pass runtime
  but that is a fixed-c-shaped restriction (m ≤ s = n^c forces
  c < 1 with room), i.e. it fails the same forall-c check by
  construction; recorded, not retried.
- B1.dial2 (weighted-sum grouping): group by the integer
  S = Σ_j w_j·y_j; at most 2W+1 groups. Each group count is
  #{x : S(x) ∈ interval}, a counting problem for
  IntervalTHR ∘ (depth d-1), which is again depth d (an
  interval is two threshold gates): the recursion depth does
  not drop and n is unchanged, so the recurrence
  Tcount_d(n,s) ≤ (2W+1)·Tcount_d(n, s+O(1)) does not
  terminate. Exact enumeration per group costs (2W+1)·2^n:
  FAIL check 4, exact term 2W+1. Worse, W is unbounded in the
  skeleton datatype: the sister file header (lines 141-145)
  states fan-in, weight bit-length and size measure are NOT
  modelled, so no field bounds W ≤ n^{O(1)}; a candidate must
  add that field and prove the estimator inside it. Missing
  lemma named: JointCount(d-1): counts of middle-output
  patterns / weighted sums for depth-(d-1) circuits at
  CappRuntimeShape cost. At d = 2 this is the Tier B content;
  at d ≥ 3 UNGROUNDED (no opened source; world item 3 records
  counting open even at Tier A, where the decider is decision
  only, AccThrDeciderHyp field exists_decider, no count field).
- B1 also needs the middle outputs treated jointly (A4): per-gate
  marginal counts do not determine the distribution of S when
  gates share inputs. That joint step is the exact break point
  at depth ≥ 3: at depth 2 the hidden gates read primary inputs
  directly and the Tier B estimator is stated for that shape
  (world item 2); one layer up, the top gate reads correlated
  gate outputs and marginal #SAT per gate is insufficient.
B1 verdict: FAIL checks 1, 3, 4; PASS check 2 (exact, err = 0);
check 5 FAIL (no JointCount field exists to bind).

Round B2 (zoom: new stratum, polynomial approximation).
Candidate shape: replace every THR gate by a degree-t
polynomial over F2 approximating it with per-gate error η over
uniform inputs; compose over d layers; compute the acceptance
prob of the composed polynomial exactly by summing monomial
expectations. Error recurrence assumed by the candidate (union
bound over all s gates, amplification ≥ 1 per layer):
  E_d ≤ s · η,   so the candidate needs η = o(1/s) = o(n^{-c}).
Dial B2.p1 (t = polylog): t = (log(s/η))^{O(1)} per layer, the
Razborov shape of world item 5 Lemma 3. But world item 5
Claim 4, quoted verbatim above, bounds agreement with MAJORITY
by 1/2 + O(t/sqrt(n)) for every degree-t F2 polynomial. A
MAJORITY gate is a THR gate (weights 1, threshold ceil(n/2)),
so at this dial η ≥ 1/2 - O(t/sqrt(n)) → 1/2, and
E_d ≥ s·η is not o(1): FAIL check 2, exact term
1/2 - O(t/sqrt(n)) at t = polylog. This is not a missing
lemma; it is an opened upper bound killing the dial.
Dial B2.p2 (large t): take t = n^{alpha}, 0 < alpha < 1, hoping
η = o(n^{-c}). No opened source gives any agreement bound for
MAJORITY beyond Claim 4, whose RHS exceeds 1 (vacuous) once
t ≫ sqrt(n): the step is UNGROUNDED with exact missing lemma
LowDegThrApprox(d,η,t): every THR gate has a degree-t F2
polynomial with error ≤ η at t = n^{alpha} and moment-counting
cost C(n,≤t) inside CappRuntimeShape. Cost side computed:
number of monomials ≥ C(n,t) ≥ (n/t)^t, log2 cost ≥
t·log2(n/t) = Theta(n^{alpha}·log n), which is inside
2^{n - n^δ} for alpha < 1, so check 4 would pass IF the lemma
held; check 3 FAIL (UNGROUNDED) is the binding failure, and
check 1 fails with it because the needed alpha/c relation
(η = o(n^{-c}) at degree n^{alpha}, uniform in d) is exactly
the unproved uniformity. Amplification note (candidate
internal): even granting per-gate η, an upper THR gate flips
when its weighted sum is within the perturbation of threshold;
a union bound s·η already assumes worst-case amplification
absorbed into η, so B2 needs η = o(1/s) at EVERY layer
simultaneously, which is the form LowDegThrApprox must take.
B2 verdict: FAIL checks 1, 2 (at B2.p1), 3 (at B2.p2,
UNGROUNDED); check 4 passes only conditionally on the missing
lemma; check 5 FAIL (no polynomial-approximation field exists).

## GROUND-TEST TABLE (all checks, every candidate)

Checks: 1 quantifier (forall d,c, uniform saving), 2 error
(o(1) after d levels), 3 gate behaviour (opened support or
UNGROUNDED), 4 complexity (recurrence solved in d), 5 kernel
(deterministic fields, EXIT=0 if skeleton written).

- A1 (p = n^{-a} and p = 1 - n^{-b} dials):
  1 FAIL (depth never drops, saving is in depth not runtime);
  2 FAIL, term s·q_d with q_d = 1 on iterated MAJORITY;
  3 FAIL, ThrTopCollapse refuted on MAJORITY top gates,
  UNGROUNDED in opened sources (AC0 switching only);
  4 FAIL (T_{d-1} never reached); 5 FAIL (no depth-d fields).
- A2 (same-depth restriction recursion):
  1 FAIL (deterministic quantifier: estimate field is a
  function, accurate is forall C with no coins);
  2 PASS randomized only (E ≤ Theta(n^{-a·beta})), FAIL
  deterministic (sampling term unbudgeted);
  3 FAIL by missing fields (depth-d acceptProb/estimator
  absent, A5/A4), no THR restriction lemma needed or available;
  4 PASS randomized (2^{n^{beta}+O((log n)^2)}), FAIL
  deterministic, exact terms n·(H2(p)+1-p) > n (enumerate all)
  and saving cancellation n^{1-b} - n^{1-b} = 0 at p → 1;
  5 FAIL structural (no coin/success field in CappThrThrHyp
  shape; skeleton not written, see Kernel note).
- B1.dial1 (output-vector joint count):
  1 FAIL at c = 2, term 2^m = 2^{n^c};
  2 PASS (err = 0 exact);
  3 FAIL, JointCount(d-1) UNGROUNDED at d ≥ 3 and counting
  open even at Tier A (world item 3);
  4 FAIL, term 2^{n^c}, c > 1; 5 FAIL (no count field).
- B1.dial2 (weighted-sum grouping):
  1 FAIL (recursion depth stays d, no (d,c) coverage);
  2 PASS (err = 0 exact);
  3 FAIL, JointCount plus unbounded W (weight bit-length not
  modelled, sister lines 141-145), term 2W+1;
  4 FAIL, (2W+1)·2^n with W unbounded in the datatype;
  5 FAIL (no interval-count field).
- B2.p1 (polylog degree):
  1 FAIL (eta cannot reach o(n^{-c}));
  2 FAIL, exact term eta ≥ 1/2 - O(t/sqrt(n)), t = polylog,
  per opened Claim 4; E_d ≥ s·eta not o(1);
  3 FAIL (Claim 4 is an opened bound against the step);
  4 PASS at this dial (moment cost polylog-degree);
  5 FAIL (no approximation field).
- B2.p2 (degree n^{alpha}):
  1 FAIL (uniformity in (d,c) is the missing lemma itself);
  2 UNGROUNDED (no opened eta bound at t ≫ sqrt(n));
  3 FAIL UNGROUNDED, LowDegThrApprox named above;
  4 PASS conditional on the lemma (cost 2^{Theta(n^{alpha} log n)}
  inside 2^{n-n^δ}, alpha < 1);
  5 FAIL (no approximation field).

Per-domain verdicts (never averaged): estimator domain FAIL
(A1, A2-deterministic, B1, B2 all lack a bindable estimator
field at depth ≥ 3); transfer domain INVARIANT but inert (the
transfer fields typecheck only against a runtime shape no
candidate reached); counting domain FAIL (decision exists at
Tier A, counting open, joint distribution at depth ≥ 3
ungrounded); skeleton domain FAIL/A5 (Tc0OpenHyp has only
openStatement : ¬ ∀ n, hasTc0 n).

## ITERATION LOG

- Round A1 dial p ∈ {n^{-a}, 1-n^{-b}}: both fail on iterated
  MAJORITY (q_d = 1, depth unchanged); endpoints p ∈ {0,1}
  give Theta(1) error resp. zero saving. Dial exhausted.
- Zoom to A2 (same-depth recursion): randomized recurrences
  solved pass checks 2/4; derandomization dial
  (enumerate-all vs exact) fails check 4 with exact terms
  recorded; estimator-form check 5 fails structurally.
- Round B1 dial grouping ∈ {output vectors, weighted sums}:
  fails check 1 at c = 2 resp. check 4 via 2W+1 and
  non-terminating depth-d recurrence. Dial exhausted.
- Zoom to B2 (polynomial stratum): polylog dial killed by
  opened Claim 4 with exact term; large-degree dial recorded
  UNGROUNDED (LowDegThrApprox) rather than passed. Round
  space at named dials exhausted for both families at the
  stated ground checks; two full rounds per family done.

## KERNEL NOTE

Check 5 (skeleton): NOT RUN in this pass. At pass start and at
last check, sister-room lean/lake processes were running in
this repo (multiple lake/lean PIDs observed), and the room
brief requires a SERIALIZED build with no lean/lake running
first. No lean/FrontierTC0Shadow.lean was therefore written or
built; no EXIT=0, axiom print, or 0-sorryAx claim is made for
any candidate shape. A skeleton, when the repo is quiet, must
bind exactly the named missing fields (ThrTopCollapse or
DetRestrictionSet for A; JointCount with a W bound, or
LowDegThrApprox, for B) as hypotheses over a new depth-d
datatype, with no instance claimed. Until then check 5 stands
FAIL/NOT RUN for every candidate, which is recorded rather
than papered over.

## STOP CONDITION

Outcome (ii): every generated candidate dies on a named
attached constraint. No candidate is recorded as
CANDIDATE-SURVIVES-CONDITIONAL. The refined frontier (each
item = next census) is:

- C1 Deterministic-restriction gap: a deterministic estimator
  (CappThrThrHyp.estimate form) cannot spend the sampling term
  1/(2·sqrt(R)); derandomization by enumeration costs
  n·(H2(p)+1-p) > n at the top node (A2 exact term).
- C2 ThrTopCollapse refuted shape: iterated MAJORITY keeps
  depth under every restriction rate p ∈ (0,1); any
  depth-elimination candidate must name a collapse notion
  that MAJORITY satisfies, or restrict a measure other than
  primary inputs.
- C3 Joint-distribution break at depth ≥ 3: top-gate counting
  needs the joint law of correlated middle outputs, not
  per-gate marginals or Tier A decision calls; JointCount(d-1)
  is UNGROUNDED and counting is open already at Tier A.
- C4 Unbounded weight range: W = Σ|w_j| has no bound field in
  the skeleton datatype (weight bit-length not modelled), so
  weighted-sum grouping has no runtime field to land in.
- C5 Degree obstruction at THR: per-gate error o(1/s) needs
  either t ≫ polylog with no opened agreement bound
  (LowDegThrApprox UNGROUNDED), while t = polylog is killed
  by opened Claim 4 (eta ≥ 1/2 - O(t/sqrt(n))).
- C6 Quantifier uniformity: every passing sub-result above is
  at fixed (d,c) or on a randomized reading; forall d ≥ 1,
  forall c, uniform saving against simulation overhead is
  unmet by all candidates (A2 constants, B1 c = 2 term,
  B2 alpha/c relation).
- C7 Missing Tier C skeleton slot: Tc0OpenHyp =
  { openStatement : ¬ ∀ n, hasTc0 n } has no estimator, err,
  runtime, or depth-d acceptProb field (A5); the next room
  must create that slot (hypotheses only, no instance) before
  any candidate can even be stated in kernel form.
- C8 Correlated middle variables (A4) as a typechecking
  constraint on any future recursion: layer-by-layer input
  independence is false for depth ≥ 3 circuits.

Tier B status unchanged (depth-2 shape, USER-SUPPLIED-VERBATIM
with abstract corroboration); Tier A status unchanged
(decision decider formalized upstream, counting open);
Tier C status unchanged (open). No claim in this record goes
beyond candidate shapes, recurrences computed in-room, and
opened-source quotations.
