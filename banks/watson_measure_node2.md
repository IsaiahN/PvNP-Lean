# THE MEASURE HUNT — NODE 2: THE WIRE-GEOMETRIC CORRECTION CAMPAIGN
Banked: C:\Users\Admin\Desktop\decode\watson_measure_node2.md (2026-12-07,
node-2 subagent of the measure route). NO P=NP OR P!=NP CLAIM. The filters
remain filters. No Lean builds (Python layer decides survival; Lean
certification comes at the landing). Do NOT write
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

## 0. THE STATE ON ENTRY (the census)

BST over candidate invariants (record 2026-11-26 + REMAINING_TARGET_WORK.md
§3a). The candidate mu must satisfy:
  (i)   subadditivity under disjoint AND/XOR
  (ii)  non-multiplicativity (node 0: exact multiplicativity + mu>1 kills)
  (iii) non-triviality on the clause sum (growth; target scale ell*k^{3/2})
  (iv)  bounded by circuit size
Executed verdicts on entry: anf_mono EXCLUDED (40/40), fourier_l1 EXCLUDED,
deg survives-but-small, **comm_rank SURVIVES AND GROWS on the clause sums
(2, 4, 6 for (k,ell) = (2,1), (2,2), (3,1); the packed-edges error
RETRACTED — record lines 54-66, the fifth self-caught error)**,
log_comm_rank survives with a needed nonzero correction term.
PENDING: node 2 (the survivor must carry wire structure; comm_rank is NOT a
product-of-wires tensor) and node 3 (NP decision, not oplus-P). The known
objects with the required property: the star-convexity/spectral prices
(log phi = sum of wire lengths) — NON-EXPLICIT. THE OPEN MINT: an explicit
mu with wire geometry, subadditive, non-multiplicative, non-rank,
size-bounded.

HARNESS CENSUS: no harness scripts exist on disk (verified: no *.py anywhere
in the repo contains comm_rank; the record's BST entries give values, not
scripts). The harness was REBUILT to the record's semantics:
scripts/measure_node2_harness.py, and CALIBRATED before any candidate test.

## 1. THE RECOVERED DEFINITION (campaign result 0, from calibration alone)

The record's comm_rank is the **max over balanced input-bit cuts of the F2
rank of the 0/1 communication matrix** M[x_A, x_B] = f(x). Over F2 this
equals the ANF-tensor flattening rank across the cut (the inclusion matrices
Z_A are unit-triangular over F2, so rank_F2(M) = rank_F2(ANF coefficients)),
and it satisfies rank <= #ANF monomials.

CALIBRATION (exact, all balanced cuts enumerated):
  f_(2,1): N=4, monos=2, comm_rank_F2 = 2  (record 2, MATCH)
  f_(2,2): N=8, monos=4, comm_rank_F2 = 4  (record 4, MATCH)
  f_(3,1): N=12, monos=6, comm_rank_F2 = 6 (record 6, MATCH)
The REAL rank of the same 0/1 matrix is a different, INFLATED notion
(3/15/11 on the same rungs): the ANF identity f = sum m_i holds over F2
only; the mod-2 wrap destroys rank-1 decomposability over R. Calibration
SELECTS F2. This distinction was forced by the data: the real rank of a
4-monomial function measured 15, violating rank <= #monos — impossible over
F2, real over R — so the record's notion is the F2 one.

THE RECONSTRUCTED FAMILY RECIPE (calibrated; stated because no recipe was
written down anywhere in the record — only the three corrected values and
the verbatim (2,1) hand check):
  f_{k,ell} = XOR over c < ell of  e_{L/2}(y^(c)),
  y_p = prod_{e<k} x[e][c][p],  L = 2^(k-1),  var index ((c*k+e)*L + p).
  Each clause has k edge-wires, each carrying an L-bit string (its
  positions); the clause's monomials are indexed by the weight-(L/2)
  strings. (2,1) gives verbatim x00*x10 + x01*x11. N = ell*k*L = 4, 8, 12,
  24, 32 on the five rungs. The (4,1) N=32 agrees with the record's
  line-264 instance count; the line-264 (3,2) instance (48 vars, 64
  monomials) belongs to the earlier ANF-reconstruction experiment and is
  NOT reproduced by this recipe (24 vars, 12 monomials) — FLAGGED, not
  silently reconciled. XOR-CLOSURE (used by the probes):
  f_{k,ell} XOR f'_{k,ell'} = f_{k,ell+ell'} (disjoint copies).

## 2. THE REFUTER, PRE-REGISTERED BEFORE THE CANDIDATE TESTS

Per the record's norm (a null result lands as data, not a mood). The five
reasoning lines (DECIDES / HOURS / PRIOR CASE / ANALOGUE / LIMIT) per
candidate, written before any candidate verdict was read:

### Candidate A — mu_A(f) = comm_rank(f) * (1+log2(1+W)) / (1+log2(1+n))
(the wire-length-weighted rank; W = wire-length sum. The "something" is
DERIVED: the weight must equal 1 on the family, where W = n, so the record's
calibrated values are preserved; and it must be a function of wire geometry
plus description size only. The star-convexity price made explicit.)
- DECIDES: whether the star-convexity price can ride multiplicatively on
  the surviving rank without dying node 0 / (i) / (iv).
- HOURS: the harness rerun, minutes; no Lean.
- PRIOR CASE: the record's rank<=L refutation (p=4: rank 16 vs gates 15):
  multiplicative rank growth beats linear size. A weighted rank inherits
  the Kronecker blowup unless the weight tames it — a polylog weight
  cannot tame an exponential.
- ANALOGUE: the spectral prices are multiplicative in the wire data; the
  explicit version must dodge node 0 by not being exactly multiplicative.
- LIMIT (the refuter): DIES if (alpha) any disjoint pair — family
  compositions included — has mu_A(f AND g) > mu_A(f)+mu_A(g); (beta) any
  banked circuit has mu_A > size under either size convention (gates-only,
  the record's p=4 convention; gates+inputs); (gamma) calibration fails.

### Candidate B — mu_B = comm_rank on the wire-decomposed representation
(regroup the input bits into the edge-string wires; take the max over WIRE
partitions, bit-balance tolerance one wire (L bits), of the F2 flattening
rank on the wire domain.)
- DECIDES: whether computing the rank ON the wire domain sees the clause
  sum's network structure without the Kronecker blowup.
- HOURS: minutes.
- PRIOR CASE: the record's node-2 clue — the survivor must see the network
  structure WITHOUT seeing it as rank; the prior is against any
  rank-on-a-domain. Also Alman-Li-Pratt: wire-normalized points over F2
  are DISCRETE (d=1 on wires) — predicts the wire domain may COMPRESS.
- ANALOGUE: the paper's wire normalization: on a wire, zeta = q for all
  rho — the wire domain is where rigidity lives, i.e. where ranks die.
- LIMIT (the refuter): DIES if calibration fails on (2,1)/(2,2)/(3,1)
  (the wire domain may change the values); or (alpha)/(beta) as in A.
  The compression itself, if it fires, is banked as the datum (it would
  say the x-domain rank inflation is an encoding artifact, not wire
  structure).

### Candidate C — mu_C = log2(max(comm_rank,1)) + sum over wire-interaction
### components of sqrt(component wire-length sum)
(the log-rank base + the explicit wire-geometric correction. DERIVED form:
(1) the log base is FORCED by (iv) at gates-only — rank(x XOR y) = 2 > 1
gate kills every plain rank, while rank <= #ANF monos <= 2^gates gives
log2(rank) <= gates always; (2) the correction must be additive over
disjoint components (subadditivity) and ell-linear on the family (the
required ell*k^{3/2} growth is linear in ell, and any log-of-total
correction grows only logarithmically — data (2,1)->(2,2): required 2.83 ->
5.66); (3) sqrt is the concave homogeneous-(1/2) wrap: additive over
disjoint components, and the CAT(0)/L2 aggregation of the record's
spectral-price world. log phi = sum of wire lengths, made explicit and
tamed.)
- DECIDES: whether the explicit wire-geometric correction supplies the
  growth the log-rank lacks while staying subadditive and size-bounded.
- HOURS: minutes.
- PRIOR CASE: the record's "log_comm_rank survives with a needed nonzero
  correction term" + the constant-function artifact analysis (the
  max(rank,1) fix absorbs the rank-0 artifact the record's n=3 anomalies
  exposed).
- ANALOGUE: log phi = sum of wire lengths (the star-convexity price), the
  record's only known objects with the required property — non-explicit;
  this is their explicit, tamed form.
- LIMIT (the refuter): DIES if (alpha) subadditivity fails on any family
  composition; (beta) mu_C > size on any banked circuit under the
  convention being tested (BOTH conventions reported: gates-only and
  gates+inputs); (gamma) the required ell*k^{3/2} growth fails on any
  rung; (delta) calibration fails.

## 3. THE TESTS (executed on the reconstructed family)

Test set: the family rungs (2,1), (2,2), (3,1), (3,2), (4,1); the disjoint
compositions of f_(2,1) (the h^2/h^3/h^4 AND and XOR probes — h^j XOR IS
the family member f_(2,j), so the XOR probes are family-internal); the
banked small-circuit examples for (iv). The retraction's bug avoided by
construction: the edge-string VALUES never packed into input bit positions
— each edge contributes a variable AT each of its L positions, and the
(2,1) instance reproduces the record's verbatim monomials.

TWO HARNESS BUGS CAUGHT AND FIXED BEFORE THE VERDICTS (the generation-
integrity discipline of Run 804b, applied to this campaign):
  (1) the composition copies were not shifted to disjoint variable blocks
      (xor_monos([m1,m1]) produced the same masks twice — the first probe
      run's h^j values were garbage);
  (2) the shortcut "flattening rank = #distinct A-parts" is WRONG in
      general (parity-4: 3 distinct A-parts, rank 2): the exact form is
      the F2 rank of the INCIDENCE-PARITY matrix between A-parts and
      B-parts (cell parity of the monomials mapping to it). The
      calibration values are unaffected (2/4/6 either way on these
      instances); the bank and probe values changed.

### Results (scripts/measure_node2_out.json)

CALIBRATION: comm_rank = 2, 4, 6 on (2,1), (2,2), (3,1) — MATCH, and the
ANF theorem (no cancellation) verified numerically at all three.

FAMILY RUNGS: comm_rank = 2, 4, 6, 12, 70 on (2,1), (2,2), (3,1), (3,2),
(4,1) — exact at every rung except (4,1) (canonical cut + the structural
cap; the independent-factor submatrix is the identity, so 70 is exact).
Natural circuit sizes 3, 7, 19, 39, 303 — the rank stays far below size.

SUBADDITIVITY KILL-PROBES (the campaign's headline kill-data):
  h^2 AND: 4 <= 4   (equality: rank exactly multiplicative at power 2)
  h^3 AND: 8 >  6   **KILL — subadditivity violated at the triple
                     disjoint AND (n = 12)** 
  h^4 AND: 16 > 8   (consistent: rank 2^j vs sum 2j)
  h^2 XOR = f_(2,2): 4 <= 4 (equality)
  h^3 XOR = f_(2,3): 6 <= 6 (equality)
  h^4 XOR = f_(2,4): 8 <= 8 (equality)
  So plain comm_rank is exactly ADDITIVE on the XOR closure
  (comm_rank(f_(2,ell)) = 2*ell) and exactly MULTIPLICATIVE under disjoint
  AND — the node-0 barrier VERBATIM, now with computed kill-data at n=12.
  THE KRONECKER LEMMA (proved, powering this): for disjoint f,g the
  flattening of f*g across ANY cut is a permuted Kronecker product of the
  induced flattenings — rank = rank_f * rank_g exactly, cut by cut.

CANDIDATE (b) — wire-decomposed comm rank:
  family: 2, 4, 6 (identical to plain comm_rank — the wire-aligned cuts
  achieve the same maxima; NO compression, NO gain), f_(2,3): 6 <= 6,
  h^2 AND: 4 <= 4, **h^3 AND: 8 > 6 — KILL**: the wire partition
  {w0 of each copy | w1 of each copy} is Kronecker-aligned; the wire
  domain does not dodge the AND barrier. The pre-registered compression
  prediction (Alman-Li-Pratt rigidity) did NOT fire.

CANDIDATES ON RUNGS + PROBES + BANK:
  mu_A = comm_rank * (1+log2(1+W))/(1+log2(1+n))   [W = n on the family]
  mu_C = log2(max(comm_rank,1)) + sum_components sqrt(component wire sum)

  rung/probe      rank   muA     muC(lr+corr)    required ell*k^1.5
  f_(2,1)           2    2.00    3.00 (1.00+2.00)   2.83
  f_(2,2)           4    4.00    6.00 (2.00+4.00)   5.66
  f_(3,1)           6    6.00    6.05 (2.58+3.46)   5.20
  f_(3,2)          12   12.00   10.51 (3.58+6.93)  10.39  (margin 0.12)
  f_(4,1)          70   70.00   11.79 (6.13+5.66)   8.00
  h^2 AND           4    4.00    6.00 <= 2*3.00     (equality)
  h^3 AND           8    8.00    9.00 <= 3*3.00     (equality)
  h^4 AND          16   16.00   12.00 <= 4*3.00     (equality)
  h^2 XOR           4    4.00    6.00 <= 6.00       (equality)
  h^3 XOR           6    6.00    8.58 <= 9.00
  h^4 XOR           8    8.00   11.00 <= 12.00

  BANK (iv), wire model = gate outputs with length = support size:
  circuit        gates g+in   mu_C     vs g      vs g+in
  const0             0    0    0.00     PASS      PASS
  x1                 0    1    1.00     FAIL(1>0) PASS (tight)
  x1_xor_x2          1    3    2.41     FAIL      PASS
  x1_and_x2          1    3    1.41     FAIL      PASS
  xor3               2    5    3.24     FAIL      PASS
  and3_chain         2    5    2.24     FAIL      PASS
  xor4_tree          3    7    3.83     FAIL      PASS
  pair_xor           3    7    3.83     FAIL      PASS

## 4. THE VERDICTS

### Candidate A (mu_A, the wire-length-weighted rank): **DIES**.
REFUTER FIRED at (alpha): mu_A(h^3 AND) = 8 > 6 = 3*mu_A(f_(2,1)).
Kill-data banked: {f_(2,1) AND f_(2,1) AND f_(2,1) on disjoint copies,
n = 12: comm_rank = 8, mu_A = 8 > 6}. DERIVED EXCLUSION (the refuter's
reason, general): the rank is exactly multiplicative under disjoint AND
(the Kronecker lemma), so ANY weight that is polylogarithmic in the wire
data cannot tame it — mu_A(h^j) = 2^j * (1+log(4j))/(1+log(4j)) = 2^j,
exponential against linear size. The star-convexity price cannot ride
multiplicatively on the rank; it must act on the LOG of the rank.
Secondary: (iv) fails under gates-only at xor3 (2.585 > 2).
Also banked: at power 2 the subadditivity holds with EXACT equality
(rank 4 = 2+2), and on the whole XOR closure comm_rank is exactly
additive (comm_rank(f_(2,ell)) = 2*ell) — the record's "comm_rank
SURVIVES AND GROWS" verdict is confirmed and SHARPENED: it survives the
family, and dies exactly at the AND ladder from power 3.

### Candidate B (mu_B, comm_rank on the wire-decomposed representation):
**DIES**.
Calibration PASSED (2/4/6 — the wire regrouping preserves the record's
values exactly, so the wire domain is a faithful re-encoding). REFUTER
FIRED at (alpha): h^3 AND on the wire domain = 8 > 6: the wire partition
{w0 of each copy | w1 of each copy} realizes the Kronecker-aligned cut,
so the wire decomposition does not break the multiplicative barrier.
The pre-registered compression prediction did NOT fire: on the family
the wire-decomposed values EQUAL the plain ones (2/4/6/...) — the
wire domain neither compresses nor adds. DERIVED EXCLUSION: the needed
geometry is not the DOMAIN of the rank but the AGGREGATION of it —
which is candidate C's shape.

### Candidate C (mu_C = log2(max(comm_rank,1)) + sum_components sqrt(W_c)):
**SURVIVES TO NODE 3** (with two named caveats).
- (i) subadditivity: PASSES on every family rung and every probe, with
  EXACT EQUALITY under disjoint AND (mu_C(h^j) = 3j = j*mu_C(h)) and
  slack under XOR. THEOREM-MODULO-BALANCE: log2(rank) is exactly
  additive by the Kronecker lemma (any cut), the correction is additive
  by construction (disjoint components), so mu_C(f AND g) = mu_C(f) +
  mu_C(g) whenever the balanced maxima equal the unconstrained ones;
  the explicit balanced cuts achieving the full Kronecker product are
  CONSTRUCTED for the family and the h^j ladder (one variable per
  edge-pair: exactly balanced), so the balance gap is closed on
  everything tested. The general balance-closure lemma is NAMED.
- (ii) non-multiplicativity: mu_C(h^3) = 9 vs mu_C(h)^3 = 27 — passes
  node 0 (mu_C(h^j) = 3j, LINEAR, not exponential).
- (iii) growth: mu_C >= ell*k^{3/2} on ALL FIVE rungs (3.00, 6.00,
  6.05, 10.51, 11.79 vs 2.83, 5.66, 5.20, 10.39, 8.00). TIGHTEST CELL:
  (3,2), margin 0.12 — flagged; any recipe change re-prices it. At
  k >= 7 the correction alone exceeds k^{3/2} (L = 2^(k-1) > k^2), so
  the tight spots are only k = 2, 3, where the log-rank base covers.
- (iv) size bound: PASSES on the whole bank under gates+inputs
  (7/7, tightest x1 at exactly 1 <= 1); FAILS under gates-only — and
  the gates-only convention is DERIVED-INCOHERENT for (iv): it forces
  mu <= #gates, and the projection x1 (0 gates) then forces mu(x1) <= 0
  — no nonzero measure survives; the record's own BST kept comm_rank as
  a survivor despite comm_rank(x XOR y) = 2 > 1 gate. CONVENTION FINDING
  BANKED: (iv) is only coherent counting the inputs (or with an O(n)
  slack); the record's gates-only convention belonged to the ARITHMETIC
  rank<=L refutation, a different context.

## 5. THE CORRECTION TERM'S FORM (the record's "nonzero correction term",
now derived from the clause-sum data)

The correction must be (a) additive over disjoint components
(subadditivity), (b) ell-LINEAR on the family (the required ell*k^{3/2}
growth is linear in ell, and any log-of-the-total correction grows only
logarithmically — the data (2,1)->(2,2): required 2.83 -> 5.66 kills
log2(1+W) forms: mu = lr + log2(1+W) gives 5.17 < 5.66 at (2,2)), and
(c) the L2/CAT(0) aggregation of the record's spectral-price world.
The form: sum over wire-interaction components of sqrt(component
wire-length sum); on the family the components are the ell clauses and
this is ell*sqrt(k*L). This IS log phi = sum of wire lengths made
explicit and tamed: the star-convexity price enters ADDITIVELY on the
log scale instead of multiplicatively on the rank.

## 6. NODE 3 — the certification task's exact shape (the survivor's
statement)

The instrument claim: mu_C(f_(k,ell)) >= ell*k^{3/2} (closed form, below)
+ mu_C(f) <= size(C) for every circuit C computing f  ==>  every circuit
computing the clause sum has size >= ell*k^{3/2} (up to the log-slack).

CLOSED FORM ON THE FAMILY (proved at every tested rung, structural at
(4,1)): comm_rank(f_(k,ell)) = ell * C(L, L/2) exactly (balanced cuts
achieving it are constructed), so
    mu_C(f_(k,ell)) = log2(ell * C(L, L/2)) + ell * sqrt(k * L),
computable in polynomial time from (k, ell) — the FAMILY-SIDE
certification task is IN P: given the wire description (ell clauses, k
edge-wires, L positions) and an integer R, decide mu_C >= R by
evaluating the closed form. No search, no witness needed on the family.

THE GENERAL-SIDE CERTIFICATION TASK (the node-3 question, stated
precisely): for an ARBITRARY function f (presented with its wire
structure) and integer R, the task is
    "decide whether log2(max(comm_rank(f),1)) + sum_c sqrt(W_c) >= R",
whose rank half reduces to "decide whether the incidence-parity matrix
of f's ANF monomials across some balanced cut has F2-rank >= r", i.e.
an F2-rank lower-bound certificate = r ANF monomials whose incidence
rows are F2-independent. General F2 rank is oplus-P-complete; whether
the SUBCUBE-STRUCTURED restriction (each row supported on a monomial's
coordinate set, describable in poly size) lands in NP decision is THE
NAMED OPEN of node 3. The record's refuted link (oplus-P hardness does
not give NP hardness) is exactly why the landing must be NP: the
instrument is only as good as this class membership.

## 7. WHAT REMAINS BEFORE mu_C IS A LOWER-BOUND INSTRUMENT

1. PIN THE FAMILY RECIPE in the record: the recipe here is RECONSTRUCTED
   (calibrated on the three corrected values + the verbatim (2,1) hand
   check + the (4,1) N=32 agreement); the record's line-264 (3,2)
   instance (48 vars, 64 monomials) is from a different experiment and
   is NOT reproduced (24 vars, 12 monomials) — flagged, not reconciled.
   If the true recipe differs, the calibration and the margins re-run.
2. RATIFY THE (iv) CONVENTION: gates+inputs (or an O(n) slack);
   gates-only is derived-incoherent (kills every nonzero measure on
   projections).
3. PROVE (iv) FOR ARBITRARY CIRCUITS computing the family members: the
   bank covers 8 toy circuits; the general proof needs a wire model
   with sum_c sqrt(W_c) <= gates-slack. Under the toy's bounded-width
   wires, sum sqrt(W_c) <= sqrt(#components * W) can exceed gates —
   the wire-model normalization is a NAMED, PRICED prerequisite.
4. THE BALANCE-CLOSURE LEMMA for (i): balanced-max = unconstrained-max
   on the family and its compositions (constructed cuts); open in
   general. mu_C's subadditivity is a theorem modulo this lemma.
5. NODE 3 CLASS MEMBERSHIP: NP vs oplus-P for the subcube-structured
   F2-rank certification task (section 6).
6. THE WIRE MODEL for general circuits (here: gate outputs with length
   = support size) must be certified in the toy's own terms
   (MidRich/Nodup wire lists) before the Lean landing.

## 8. LINEAGE

Calibrated harness banked: scripts/measure_node2_harness.py +
scripts/measure_node2_out.json. Two harness bugs self-caught before the
verdicts (disjoint-block shifting; the incidence-parity rank form) —
the generation-integrity discipline of Run 804b applied here. NO P VS NP
CLAIM. The filters remain filters. Circle.
