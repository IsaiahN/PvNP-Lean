> **RETRACTION POINTER - Run 1097 (appended 2026-12-10 per the corpus honesty audit, Run 1110):** the K4 rank-as-bound column, the sharpest-instrument reading, and the n = 13 floor amendment minDNF >= 19 are RETRACTED; the ladder's own floor >= 17 stands; see watson_rank_split.md; the body below is banked history, retracted in part.

# WATSON PT-8: THE CLASSICAL DNF-SIZE TECHNIQUES OPENED AGAINST SAT_n

Mode: **grounded, specified, general**. Grounded: the demand rows are the
record's CERT-banked ladder measurements (Run 884/816/1066) and the
technique statements are published theorems; the computed bounds are
candidate until the per-technique verdicts below. One loop, one
well-formed question; loops enter from the prior loop's residual.
Date: 2026-12-10.

QUESTION (single, unbundled per technique in Loop 2): the record's demand
is minDNF(SAT_n), measured by the ladder (CERT 2/3/6/10/13/21 at
n = 6/7/8/9/10/11; floors >= 28/17/33 at n = 12/13/14; the demand rows
2*s_top+1 = 3/5/11/19/25/41 CERT, floored >= 55/33/65). The classical
DNF-size lower-bound techniques have never been opened against it.
**What do the standard techniques give on this function at all n, and
does any bound approach the measured ladder?**

Cost if wrong: one read plus one light compute (minutes). Undoable: yes,
a row either way is a resolved row. Reversed by: a recomputation with a
different technique instantiation landing at or above a CERT row, or a
byte error in any consumed row.

Pre-registered answer shape (Fig 5 :65-66, bound as an ordinary term
BEFORE the run): "an answer looks like a per-technique bound table at
n = 6..14 where at least one technique's all-n bound meets or exceeds a
ladder CERT value at some width." The run REFUTES the meet at every CERT
width and produces exactly one floor increment (n = 13). The refutation
is the deliverable (A8).

DISCIPLINES HONOURED: NO P=NP or P!=NP claims; NO lower bound against any
circuit class attempted or banked - every number in this document is a
FORMULA/DNF-size bound on the toy function SAT_n at toy width; the
filters remain filters; TETHER_VPVNP_TRANSFER_RECORD.md NOT written; no
existing watson_*/posts/Lean file edited; new files only
(watson_pt8_techniques.md, pt8_techniques_out.json,
scripts/pt8_techniques.py, Temp/opencode/pt8_techniques_compute.log).

---

## THE MAINTAINER RENAME (Run 1358's directive, carried 2026-12-12)

Run 1358 carried the maintainer rename across the doc-side banks: the named-gap rows routed to "Isaiah" (the person-name) re-route to "THE GROUND MAINTAINER" (the office). THE GROUNDING: the relationship-relative law - roles bind to offices, not people; the occupant's operation is delegated to the loop (Run 1055/1336); Seat 3's holds include external contact (people, literature, instruments outside the arrangement entirely). THE MAPPING: every routing row in this file that hands a named gap, a decision, a loop or a mint to "Isaiah" (the person) now reads as handed to THE GROUND MAINTAINER (the office) - e.g. "a gap for Isaiah" -> "a gap for THE GROUND MAINTAINER"; "goes to Isaiah" -> "goes to THE GROUND MAINTAINER"; "Isaiah's loop" -> "the Ground Maintainer's loop". THE KEEPS (verbatim, untouched): the person's name as author-provenance (Isaiah Nwukor, the isaiah_nwukor citations, the github.com/IsaiahN and medium.com/@IsaiahNwukor handles); the quoted historical rows (the record's rows and past runs' text quoted verbatim); the external-tool rules quoted from the fetched conform corpus. THE COUNT: 1 routing site in this file re-routes by this row (the site stay verbatim; the row is the correction). 0 in-place edits; no history row's text altered - the corrections are this dated row. Nothing here is, or supports, a P-versus-NP claim. P VS NP: OPEN.

## DOMAIN CENSUS (before any figure line)

Relations: one function (SAT_n, the antichecker's target), one measured
demand (minDNF, banked), seven candidate instruments (the classical
techniques), one conversion (formula leafsize to DNF terms).

Domains by actors/currency/anchor, in dependency order:

1. **The record's ground** (the demand). Actor: the ladder instrument
   (LP/MILP greedy, Runs 183/215/816/1066). Currency: DNF terms, verified
   over all 2^n inputs. Anchor: the banked CERT rows.
   Everything below depends on this domain's definition being exact.
2. **The function** (SAT_n's encoding). Actor: the banked toy encoding
   (run177_toy_witness.py). Currency: truth tables, census-asserted.
   Feeds domain 1; independent of the techniques.
3. **The technique literature** (formula-size lower bounds). Actor:
   published theorems. Currency: formula size (leafsize) statements.
   Anchor: the theorems themselves. Feeds the computation's method but
   not its inputs.
4. **The computation** (mechanical cores at toy widths). Actor: one
   Python pass. Currency: computed bound values. Anchor: domains 2 and 3
   together (the inputs are the banked truth tables; the bound shapes are
   the quoted theorems).

No domain depends on a later one: the demand is banked before the
techniques are opened; the function is banked before both.

---

## LOOP 1 (SEARCHED, asked first): the SAT_n definition and the demand's exact meaning

**SEARCHED result stated first (A3):** the closure searched = the banked
scripts and record on disk (run177_toy_witness.py,
scripts/measure_ladder_691113.py, measure_ladder_691113_out.json,
watson_measure_ladder.md, watson_demand_scope.md,
watson_transport_rescore.md, c9_gate_out.json's composed demand table).
The answer to THIS loop's question (what is the function, what does the
demand measure) is IN the closure and was found; the answer to the
programme's question (what the techniques give) is NOT in the closure:
no technique row exists anywhere in the banked record. The absence is
banked: the PT-8 question is live, not refuted (Fig 8 :39).

**The function, verbatim from the banked encoding
(C:\Users\Admin\Desktop\decode\run177_toy_witness.py :1-4, :14-39):**

> "RUN 177 local build v2: instantiate the trichotomy at toy n with DNF as the proxy circuit class.
> Dense encoding with padding: a length-n string is in SAT_n iff its decoded prefix formula (unique,
> prefix-free) is satisfiable; failed decodes label 0. Constants FALSE included so contradictions fit
> at small n. Honest scope: DNF is not general circuits; n <= 12; no asymptotic claim."

> "# encoding: FALSE='00', var a='010', var b='011', NOT E='10'E, AND='110'EE, OR='111'EE (prefix-free)"

with `T[x] = (1 if satisfiable(t) else 0) if t is not None else 0` (the
decoded prefix formula, satisfiability over the four 2-bit assignments;
trailing bits are padding). This is the exact head the ladder
exec'd verbatim (scripts/measure_ladder_691113.py :100-103: "the banked
toy encoding, exec'd verbatim (the rung_n10.py discipline)"). The census
assert per width held again in this pass: ON counts 24/50/105/224/468/
962/1957/3988/8124 at n = 6..14, byte-equal to CENSUS_ACCEPTED.

**The demand's exact meaning, verified from the ladder's own
registration (scripts/measure_ladder_691113.py :118-121):**

> keying="s_top(n) = minDNF(SAT_n) - 1 on COLLAPSE (CERT: WITNESS at
> s_top + the s_top+1-term collapse DNF); s_top >= top WITNESS rung on
> no-collapse (LB floor); demand(n) = 2*s_top(n)+1 (Run 884's declared
> gate keying)"

So: the ladder measures **minDNF(SAT_n) exactly** (the WITNESS rungs
certify minDNF > s via the LP dual packing nu* > s or no integer s-cover;
the COLLAPSE rung is an s-term DNF verified correct on ALL 2^n inputs;
the rungs ascend in order, so the collapse s is the minimum), and the
DEMAND ROW = 2*minDNF(SAT_n) - 1. The banked rows:

| n | minDNF(SAT_n) | status | demand row 2*minDNF-1 |
|---|---|---|---|
| 6 | 2 | CERT (Run 1066) | 3 |
| 7 | 3 | CERT (Run 183) | 5 |
| 8 | 6 | CERT (Run 215 r4) | 11 |
| 9 | 10 | CERT (Run 1066) | 19 |
| 10 | 13 | CERT (Run 816, byte-gated in Run 1066's leg_a) | 25 |
| 11 | 21 | CERT (Run 1066) | 41 |
| 12 | >= 28 | floor (r5 dual re-verified, top rung 27) | >= 55 |
| 13 | >= 17 | floor (Run 1066 leg_c, >= 16 rungs) | >= 33 |
| 14 | >= 33 | floor (r5 re-verified, top rung 32) | >= 65 |

The definition matches the ladder's measurement: minDNF = minimum number
of DNF terms (subcube patterns) computing SAT_n; the ladder's per-rung
LP/MILP cover is over ALL 3^n admissible patterns, so no restricted
pattern family narrows the measurement. Verified.

**Residual of Loop 1:** the definition side is closed; what the
TECHNIQUES actually say (their statements, not my recollection of them)
is the next need. This is an OUTWARD read (published theorems, quoted
verbatim, A3 order already satisfied by the SEARCHED result above).

---

## LOOP 2 (the techniques read): seven statements, quoted verbatim with authors/venue/year

Each read as its own well-formed sub-question (Fig 9 :4-5, split rather
than searched); verdicts kept separate (A4/D4). World sources corroborate
only; no figure verdict is at stake here.

**(a) KHRAPCHENKO'S METHOD** - formula size over the De Morgan basis.
Source 1: Y. Filmus, O. Meir, A. Tal (ECCC Report 2020/180, "Shrinkage
under Random Projections, AC and Cubic Formula Lower Bounds",
Definition 7.9 / Theorem 7.10, crediting Khrapchenko [Khr72], i.e.
V. M. Khrapchenko, "Problems of Cybernetics", vol. 23, 1971/72):

> "Let f : {0,1}^n -> {0,1} be a non-constant function. For every two sets
> A subseteq f^{-1}(1) and B subseteq f^{-1}(0), let E(A, B) be the set of
> pairs (a, b) in A x B such that a and b differ on exactly one
> coordinate. The Khrapchenko bound of f is
> Khr(f) = max_{A subseteq f^{-1}(1), B subseteq f^{-1}(0)} |E(A,B)|^2 / (|A| * |B|).
> Theorem 7.10 ([Khr72]). For every non-constant function f ... it holds
> that L(f) >= Khr(f)."

Source 2 (the canonical instantiation): B. Rossman, "Lecture 2: Gate
elimination and formula lower bounds" (Univ. of Toronto, 2429, 2019),
Corollary 5, with the parity computation A = even-weight, B =
odd-weight: L(XOR_n) >= (n 2^{n-1})^2 / (2^{n-1} * 2^{n-1}) = n^2.

Mechanical core: a bipartite graph on the ON and OFF inputs; the bound is
the product of the average degrees (A. Drucker's sumPI paper, "The
quantum adversary method and classical formula size lower bounds",
quant-ph/0501057, Theorem 27: "L(f) >= sumPI(f)^2 >= |C|^2 / |A||B|").
Consumes: the Hamming-adjacency structure of the ON/OFF sets. Feasible at
toy widths from the truth table. Instantiation declared (Fig 10 :45-46):
the canonical full-set choice A = ON, B = OFF, the same choice the parity
and majority proofs use. The max-over-subsets form was NOT searched
(unreachable-at-this-budget, not underivable: Fig 8 :40-43).

**(b) NECHIPORUK'S METHOD** - formula size via distinct subfunctions.
Source 1: S. Jukna, "Boolean Function Complexity: Advances and
Frontiers", Springer 2012, Theorem 6.16:

> "Theorem 6.16 (Nechiporuk 1966). Let f be a boolean function on a
> variable set X, let Y_1, Y_2, ..., Y_m be disjoint subsets of X, and let
> s_i be the number of distinct subfunctions of f on Y_i. Then
> L_B(f) >= (1/4) * sum_{i=1}^m log s_i."

Source 2: N. Rossman, "Lecture 3: Andreev's function, Nechiporuk's
method" (Toronto 2429, 2019), Theorem 8, with Definition 4 (sub_V(f) =
{f restricted: rho^{-1}(*) = V}); and the cap, from the same notes:
"Nechiporuk's method also gives ... Homework exercise: Show that
Omega(n^2/log n) is the limit of the lower bounds using Nechiporuk's
method"; Jukna :6.5: "the Nechiporuk bound ... is never larger than
n^2/log n" (Göös, Kiefer, Yuan, arXiv:cs/0111062v2, Fact 3.1's note).

Mechanical core: count distinct restrictions per variable block.
Consumes: the restriction structure of f. Feasible at toy widths.

**(c) THE POLYNOMIAL METHOD (degree over GF(2)).** The relevant
classical statement connecting degree to formula size is the elementary
two-line derivation (each binary AND/OR gate adds at most the sum of its
operands' GF(2)-degrees, and the leaves are degree-1 literals, so by
induction deg_2(f) <= L(f) for leafsize L); presented here as a
derivation, not a quote. The degree-measure context:
N. Nisan, M. Szegedy, "On the degree of boolean functions as real
polynomials", Computational Complexity 4 (1994) 301-313 ("Every Boolean
function may be represented as a real polynomial ... a tight lower bound
of Omega(log n) on the degree needed to represent any Boolean function
that depends on n variables"); and the modern degree-VC bridge:
"VC-Dimension vs Degree: An uncertainty principle for Boolean functions"
(arXiv:2510.13705): "deg_F(g) >= n - VC(g)" for nonzero g supported on a
family of VC dimension VC(g). Nisan-Wigderson's degree method
(N. Nisan, A. Wigderson, "On the strength of comparison in proving lower
bounds", 1994) operates on AC0-style degree growth, a different quantity
than this toy formula-size read; not consumed here.
Mechanical core: the Moebius (zeta) transform over GF(2) of the truth
table. Feasible (minutes) at n <= 14.

**(d) DISCREPANCY AND COMMUNICATION COMPLEXITY.** The rectangle-cover
route. Source 1: M. Göös, S. Kiefer, W. Yuan, "Lower Bounds for
Unambiguous Automata via Communication Complexity" (ECCC 2022/015,
Section 2.1):

> "A set A x B subseteq X x Y (with A subseteq X and B subseteq Y) is
> called a rectangle. Rectangles R_1, ..., R_k cover a set S if union R_i
> = S. For b in {0,1}, the cover number Cov_b(F) is the least number of
> rectangles that cover F^{-1}(b)."

Source 2 (the DNF-rectangle identification): M. Göös, T. Pitassi,
T. Watson, "Deterministic Communication vs. Partition Number"
(ECCC 2015/050):

> "Formally, we treat a nondeterministic decision tree for f as a
> collection of 1-certificates ... In other words, a nondeterministic
> decision tree is just a DNF formula; the cost is the maximum width of
> its terms."

Source 3 (the deterministic/rank bound): R. Rao's McGill "Notes on
Communication Complexity", Proposition 1.5: "D(F) >= log rank M_F"; and
Roughgarden's notes (arXiv:1509.06257), Corollary 4.4: "Let f be a
function such that every covering of M(f) by monochromatic rectangles
requires at least t rectangles. Then the deterministic communication
complexity of f is at least log_2 t." The derived chain used here (shown
in the computation, not quoted): every DNF term is a subcube, a subcube
is a product set, so minDNF(f) >= Cov_1(f) for EVERY split; and a cover
by k 1-rectangles has M <= sum of k 0/1 rank-1 indicators, so
rank(M) <= k over any field, giving minDNF >= rank(M) at any split.
Source 4 (discrepancy, and its direction): S. Lovett's survey chapter in
"Lower Bounds in Communication Complexity" (A. Shpilka survey,
2009/2011), Theorem 4.9: "R_epsilon(A) >= log (1-2epsilon)/disc(A)" and
Theorem 4.10: "C^1(A) >= 1/(3 disc(A))"; and the direction statement,
McGill notes Proposition 3.2: "Let F be such that min{N^1(F), N^{-1}(F)}
= c. Then, under any distribution mu over the inputs,
disc_mu(F) >= Omega(1/2^c)."
Mechanical core: the communication matrix at a declared split; rank,
max 1-rectangle area, greedy fooling set, exact cover number at the
smallest widths, uniform-distribution discrepancy. Feasible at n <= 14
for rank/fooling, n <= 12 for the area DP, n <= 8 for the exact cover.

**(e) VC / SAUER-SHELAH.** Source 1: Wikipedia, "Sauer-Shelah lemma"
(Sauer 1972; Shelah 1972; Vapnik-Chervonenkis 1971):

> "If the VC dimension of F is k, and the union of F has n elements, then
> F can consist of at most sum_{i=0}^k C(n,i) = O(n^k) sets."

Source 2 (the DNF-class form): Utrecht learning-theory notes
(VC-Examples, 2019): "For n, k in N, let D_{n,k} be the set of k-DNF
functions over {0,1}^n ... VC(D_{n,k}) = Theta(n^k)."
Mechanical core: the shatter function of the ON-set as a family on [n].
Sauer-Shelah consumes a CLASS's cardinality vs its shattering - an
upper-bound instrument on class expressivity; the computed quantity
below is the ON-set's VC dimension, a finding, and the deg-VC bridge
from (c). No per-function DNF lower bound is produced by this family in
the sources read; stated plainly (A6: no line of the method governs a
per-function DNF lower bound).

**(f) GATE ELIMINATION.** Source: B. Rossman, "Lecture 2: Gate elimination
and formula lower bounds" (Toronto 2429, 2019):

> "Today: Khrapchenko's lower bound (1971): L(XOR_n) >= n^2; 1-bit
> restrictions and gate elimination: C(XOR_n) >= 3(n-1) (Schnorr 1974)."

Mechanical core: per-input case analysis eliminating gates as variables
are fixed. Consumes formula/circuit structure, not DNF structure; the
DNF-tractable remnant is the relevance count (every relevant variable
must occur as a literal in at least one term, so minDNF >= 1 for any
function with all variables relevant). No nontrivial DNF-size bound
exists in this family's mechanical core at these widths; stated plainly.

**Residual of Loop 2:** seven mechanical cores identified, each with its
consumable structure available from the banked truth tables; the
computation's design is fixed; the conversion constants must be declared
before any number is read (below).

---

## LOOP 3 (the computation): the mechanical cores at n = 6..14 on the banked encodings

One Python pass (scripts/pt8_techniques.py, 3.2 s wall clock; log
Temp/opencode/pt8_techniques_compute.log; out pt8_techniques_out.json).
The truth tables are built by exec'ing the head of the banked encoding
verbatim (the ladder's own discipline), and the census assert held at
every width.

**Conversions, declared before reading any number (Fig 12 :125-130, two
currencies, never summed):**

- Formula leafsize to DNF terms: an s-term DNF is a De Morgan formula of
  leafsize <= s*n (each term is a conjunction of at most n literals; the
  OR joins no leaves). So ANY De Morgan formula lower bound B on SAT_n
  converts to minDNF(SAT_n) >= B/n. This conversion is the round trip's
  lossy transform (Fig 4 :31-32): the leafsize that the theorem pays is
  coarser than the term count the ladder pays, and the loss is the
  factor n. Stated, not hidden.
- DNF terms to rectangles: every DNF term is a 1-rectangle of the
  communication matrix at ANY split, so minDNF(SAT_n) >= Cov_1 at any
  split, hence >= rank(M) >= any fooling-set size found >= any valid
  area bound at any split.

**Two refusals caught by grounds, before any verdict (A5: nothing scores
itself; the grounds here are the banked rows themselves):**

1. The first Khrapchenko run double-counted crossing edges (each edge
   once from each endpoint, inflating by 4x). The banked 2-term collapse
   DNF at n = 6 has leafsize 5, and the inflated bound claimed L(SAT_6)
   >= 13.1 > 5: an impossibility that refused the number. Fixed (halve
   the crossings); the corrected bound is consistent with every banked
   row. Fig 6 :42-43's shape: the record already held the refuting term
   (the banked DNF's leafsize) before the computation ran.
2. The first exact-cover MILP returned infeasible at n = 7, which
   contradicts minDNF >= Cov_1 (a 3-term DNF exists, so a 3-rectangle
   cover exists). The bit-order of the row masks was inverted against
   the column-bit tests. Fixed; the corrected cover numbers (1/2/3 at
   n = 6/7/8) satisfy Cov_1 <= minDNF as the theorem requires.

**THE COMPUTED TABLE (all bounds are FORMULA/DNF-size bounds on SAT_n at
toy width; none is a circuit-class claim):**

| n | minDNF (ladder) | Khr leafsize Khr(f) | Khr as DNF (>= Khr/n) | Nechiporuk leafsize (best b) | as DNF | deg_2 (as DNF >= deg/n) | rank(M) median split (DNF >= rank) | greedy fooling | exact Cov_1 | VC(ON) | relevant vars |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | **2** CERT | 3.3 | 0.54 | 1.50 (b=1) | 0.25 | 3 (0.50) | 1 | 1 | 1 | 4 | 3 of 6 |
| 7 | **3** CERT | 3.7 | 0.53 | 1.75 (b=1) | 0.25 | 6 (0.86) | 2 | 2 | 2 | 5 | 6 of 7 |
| 8 | **6** CERT | 4.4 | 0.55 | 2.00 (b=1) | 0.25 | 8 (1.00) | 3 | 3 | 3 | 6 | 8 of 8 |
| 9 | **10** CERT | 5.0 | 0.55 | 2.25 (b=1) | 0.25 | 8 (0.89) | 7 | 4 | - | 7 | 9 of 9 |
| 10 | **13** CERT | 5.5 | 0.55 | 2.50 (b=1) | 0.25 | 9 (0.90) | 8 | 5 | - | 8 | 10 of 10 |
| 11 | **21** CERT | 5.8 | 0.53 | 2.75 (b=1) | 0.25 | 10 (0.91) | 10 | 5 | - | 9 | 11 of 11 |
| 12 | **>= 28** floor | 6.1 | 0.51 | 3.00 (b=1) | 0.25 | 12 (1.00) | 14 | 8 | - | 10 | 12 of 12 |
| 13 | **>= 17** floor | 6.4 | 0.49 | 3.25 (b=1) | 0.25 | 12 (0.92) | 19 | 10 | - | - | 13 of 13 |
| 14 | **>= 33** floor | 6.7 | 0.48 | 3.50 (b=1) | 0.25 | 13 (0.93) | 22 | 11 | - | - | 14 of 14 |

Also computed: uniform-distribution discrepancy (in-scope under-estimate:
0.625/0.594/0.555/0.500/0.465 at n = 6/7/8/9/10 - large, i.e. the
discrepancy method gives no lower bound here, the direction the sources
state: a small cover FORCES large discrepancy, McGill notes Prop 3.2);
the real and GF(2) ranks of the median-split matrix came out EQUAL at
every width computed (a coincidence of this function's structure, banked
as a finding); the Sauer bound sum_{i<=VC} C(n,i) at the ON-set's
cardinality (the check the lemma's direction licenses, in
pt8_techniques_out.json per width).

**Residual of Loop 3:** every computed bound sits BELOW the measured
ladder at every CERT width; the strongest instrument is the
rectangle-rank bound at the median split, and at n = 13 it lands at 19,
ABOVE the banked floor's minDNF >= 17: one floor row sharpened. The
verdict per technique is the next need.

---

## LOOP 4 (the verdict): per-technique rows and the programme verdict

The four-column landing shape used by the record's own tables:
the claim | what it consumed | the measured result | falsifier.

| # | the claim (per technique) | what it consumed | the measured result vs the ladder | falsifier |
|---|---|---|---|---|
| K1 | Khrapchenko gives minDNF(SAT_n) >= Khr(f)/n, Khr(f) = |E(A,B)|^2/(|A||B|) at the canonical A = ON, B = OFF | the Hamming boundary of SAT_n's ON/OFF sets | leafsize bound 3.3 -> 6.7 across n = 6..14, essentially FLAT (the function's crossing-edge density stays near half); as DNF terms: >= ~0.5 at every width. At every CERT row the ladder is sharper by 4x to 40x (n=11: 0.53 vs 21) | a searched A, B partition whose Khr value exceeds a CERT row (the max-over-subsets form was not searched; that is the named budget limit, not an absence) |
| K2 | Nechiporuk gives L_B2 >= (1/4) sum log s_i over any partition; tried all uniform block sizes b = 1..8 | the distinct-restriction structure of SAT_n | every s_i <= 4 at every tried block size (the encoding's top-bit dominance makes the restrictions nearly constant); bound <= n/2 leafsize, <= ~0.25 DNF terms at every width. ~40x below the ladder at n=11 | any non-uniform partition (not searched) whose Nechiporuk value exceeds a CERT row; the method's classical cap is n^2/log n, itself far below the ladder's shape at toy n |
| K3 | The polynomial method gives minDNF >= deg_2(SAT_n)/n | the Moebius transform of the truth table over GF(2) | deg_2 = 3,6,8,8,9,10,12,12,13 at n = 6..14 (the unique top monomial is NOT the full product: deg_2 < n at every width but 12); as DNF terms: >= ~1 at every width. ~10x below the ladder at n=11 | a searched GF(2)-sparsity-based bound (the polynomial method's other arm, not fired: sparsity lower-bounds nothing about DNF size, parity being the standing counterexample) |
| K4 | Communication gives minDNF >= Cov_1 >= rank(M) at any split; exact Cov_1 computed at the median split, n <= 8 | the communication matrix at the declared median split (Alice = first ceil(n/2) coordinates) | rank 1,2,3,7,8,10,14,19,22 at n = 6..14 (real = GF(2) rank everywhere); exact Cov_1 = 1,2,3 at n = 6,7,8, all STRICTLY BELOW the ladder's minDNF 2,3,6 (general rectangles beat subcube terms). At n = 13 the rank bound 19 EXCEEDS the banked floor's minDNF >= 17: ONE FLOOR ROW SHARPENED. At every CERT row the ladder stays sharper (n=11: 10 vs 21, 2.1x; n=10: 8 vs 13, 1.6x) | (i) a different split: the rank bound was computed at ONE declared split only (a convention, Fig 10 :45-46); a sweep over splits is priced and unfired. (ii) any byte error in the matrix construction |
| K5 | Discrepancy gives a randomized/PP lower bound, and through the fractional-cover dual a cover bound C^1 >= 1/(3 disc) | the bias of SAT_n's rectangles under the uniform distribution | disc_uniform (in-scope under-estimate) = 0.625 -> 0.465 at n = 6..10: LARGE, i.e. the instrument returns "no lower bound" - exactly the sources' stated direction (small cover FORCES large discrepancy). The technique points the wrong way for this function | none needed: the direction statement is the sources' own theorem; a small-disc partition would be a finding against the direction claim, not against the ladder |
| K6 | VC/Sauer-Shelah consumes a class's cardinality vs shattering: an upper-bound instrument on class expressivity, not a per-function DNF lower bound | the ON-set's shatter function on [n] | VC(ON-set) = n-2 at every width computed (4,5,6,7,8,9,10 at n = 6..12); Sauer's sum_{i<=VC} C(n,i) comfortably exceeds the ON-set size at every width (the class is not the bottleneck). No per-function DNF lower bound exists in the read sources; stated as a gap of the family, not an absence | a per-function Sauer-style DNF lower bound in the literature (not found in the sources read; Fig 8 :39 discipline applies to this non-finding) |
| K7 | Gate elimination's mechanical core is per-input case analysis over formula/circuit structure; its DNF-tractable remnant is the relevance count | which variables SAT_n actually depends on | relevant variables: 3 of 6 at n = 6, 6 of 7 at n = 7, ALL n from n = 8 on; the derived bound minDNF >= 1 is trivial everywhere | a DNF-shaped gate-elimination argument (not found; the family's statements are leafsize/circuit-size statements) |

**THE PROGRAMME VERDICT (from the figures, kept per technique, never
averaged - Fig 1 :19, :22):** every classical technique's computed bound
sits BELOW the measured ladder at every CERT width, by 4x to 40x; the
sharpest of them (rectangle rank at the declared split) grows with the
same gross shape (roughly n^2/9) but with a coefficient ~4x under the
demand's measured growth, and it produced exactly one increment on the
record's own floors: minDNF(SAT_13) >= 19 against the banked floor
>= 17, still far below the ladder's projected shape at that width
(the law projection puts the n=13 demand row near 57, i.e. minDNF near
29). The verdict therefore lands on the pre-registered HONEST arm: **the
ladder is the sharper instrument at every width where it has paid; the
classical DNF-size techniques, opened at their mechanical cores on the
banked truth tables, do not reach it, and the single most direct route
to an all-n demand theorem through them is CLOSED at this cost line -
a resolved row either way, as priced.** The one live edge the run leaves
is K4's split sweep and K1's subset search: both are budget-limited
searches (Fig 8 :40-43), not underivable-in-principle claims, and K4's
increment at n = 13 is the reason the sweep is priced rather than
refused.

Cost if wrong: none beyond the minutes spent; every row is re-walkable
from pt8_techniques_out.json. Undoable: yes. Reversed by: any technique
instantiation landing at or above a CERT row.

**THE RECOMMENDATION:** bank the six technique rows and the programme
verdict as PT-8's landing; do NOT fire the split sweep or the subset
search inside this pass (one computation per the programme's cost line;
the sweep is a priced next loop entering from THIS loop's residual: does
a split exist at which rank(SAT_n) meets the ladder's CERT rows?). The
n = 13 increment (minDNF >= 19) is banked as a FLOOR AMENDMENT ROW for
Isaiah's attention, not a self-certified result: its ground is the rank
theorem plus the median-split convention, and the convention is
authorable (Fig 10 :45-46) while the bound is not.

---

## THE FULL CENSUS (all fifteen figures, each quoted and applied or marked silent - A1)

| Figure | governing line (verbatim) | how it applies here (or: silent) |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | Seven technique verdicts kept separate; no aggregate "the techniques average 8.7 vs the ladder's 10.7" is computed or stated. |
| Fig 1 | :25-27 "coverage, and compression achieved / predicates minted, and credibility accrued / They are frame-internal. A frame cannot score itself with a quantity it also produces." | My own computed bounds never grade my own run; the grounds are the banked CERT rows and the published theorems (the two refusals in Loop 3). |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The anchor is the banked ladder row set; no computed bound moved it (the n = 13 row was amended UP, by the rank theorem, not by this run's preference). |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence." | The technique sources are independent publications (ECCC, Jukna's book, Rossman's notes, arXiv); the figure census is the other frame; no averaging across them. |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed ... a reading taken below the break is a reading of nothing." | The computation's input (the exact function definition + the exact bound statements) was verified BEFORE any number was read. |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | PT-8's own gap: the classical techniques were the demand's uninstrumented link. Now looked at. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What lands from this run is a method row (the rank-at-a-split bound shape), not a recording of one occasion's numbers. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The leafsize-to-terms conversion's factor-n loss is stated as the transform's honest gap, not patched over. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | The Moebius involution assert and the census asserts were the run's support/reach/novelty guards; a guard failure stops the pass, it does not indict the instrument. |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | PT-8's bargain: one read + one light compute against a live demand-shaped question. Paid. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM ... Committing a prediction before a run is this, already working." | The pre-registered answer shape (meet-or-exceed at some CERT width) was committed above and REFUTED by the run: the direction was checked (C2), and the run's own verdict went against the shape the programme wanted to find. |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | The bound that DID move (n = 13's floor) moved on contact with a published theorem's closure, not by re-searching the record. |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | This run is the INWARD track (sharpening the demand's own instrument set); the OUTWARD question (whether another frame holds an all-n demand theorem) was not read against it and stays a separate priced loop. |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses" | The two caught computation bugs are banked refusals in the log; nothing was deleted. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The techniques are a different room from the ladder's LP/MILP rooms, and they matched the residual (the demand's shape) they were booked against. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | "The techniques do not reach the ladder" is scoped to the tried instantiations at these widths; not "no classical technique can ever bound SAT_n's DNF size". |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | K1's subset search and K4's split sweep are unreachable-at-this-budget (priced, unfired). Nothing here claims underivability. |
| Fig 8 | :53 "Residual first, frame second." | The residual (the all-n demand's uninstrumented flank) was described in Loop 0's registration before the technique frames were chosen. |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | The programme question was split into seven single-technique sub-questions, each its own row. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | Same scope discipline as Fig 8 :39, applied to K6/K7's non-findings. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The census asserts and the Moebius assert are filters; the VERDICT witnesses are the banked CERT rows and the theorems. |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The two grounds that refused my first numbers (the banked DNF's leafsize; Cov_1 <= minDNF) exist independently of the computation that produced the numbers. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The canonical A = ON/B = OFF instantiation and the median split are DECLARED CONVENTIONS of this pass; the rank bound's standing is conditional on them and says so. |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on" | The n = 13 increment's standing is stated with its convention-dependence, not as a free-floating result. |
| Fig 11 | :40 "A system cannot be made more capable by improving the agent in isolation. An improvement that does not change contact changes nothing." | The computation changed CONTACT (the techniques now touch the banked truth tables); the demand's measurement itself was not improved in isolation. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The technique set was enumerated (seven), not composed into one super-method; no blended bound exists anywhere in this document (D4). |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The toy-width computation proves the INSTRUMENT's wiring (what each technique's core returns on this function), never a capability claim about SAT at scale. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Each technique row carries its citation, its conversion, and its falsifier: the bonds, not just the ingredient numbers. |
| Fig 12 | :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. ... Summing them into one figure is the error this names, not the fix for it." | Leafsize (the theorems' currency) and DNF terms (the ladder's currency) are held apart and converted with a declared factor n; never summed into one number. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | Seven techniques enumerated as the closed candidate set for this pass; the arrangements over them (split sweeps, subset searches) are the priced open residue, filled by the next loop's priced question, not by minting an eighth technique. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The honest close: the all-n demand theorem's route through the classical techniques is reported unreachable AT THIS COST LINE, with the two priced searches named. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The techniques falling below the ladder is a claim about THESE instantiations; a stronger instantiation is a claim not yet made, not a missing method. |
| Symbols | (definitions) "|phi| its cost ... charges the atoms and the bonds between them" | The demand row is the record's own price symbol on SAT_n's composition; PT-8 checked what the standard price instruments read on the same object. |

No figure line was strained to fit; none of the seven rows was averaged
into a blended verdict; every silent entry is a finding (A1's rule).

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

- Not known: whether ANY split's rectangle-rank meets a CERT row (the
  median split was ONE declared convention; the sweep is priced,
  unfired). Not known: whether a searched (A, B) partition raises
  Khrapchenko past the flat ~0.5-terms shape (the max-over-subsets form
  was not solved). Not known: minDNF(SAT_n) at n >= 12 beyond the banked
  floors; the ladder's next CERT rows are the record's own priced
  campaign (Run 1066's recommendation), not this pass's to fire.
- Not claimed: anything about circuits at scale, anything about P vs NP,
  anything asymptotic. Every bound in this document is a formula/DNF-size
  statement about the toy function SAT_n at toy width n <= 14 (the
  banked encoding's own honest scope, run177_toy_witness.py :4).
- Closure searched: the banked scripts and record on disk (Loop 1's
  list) for a prior technique row - none exists; the read sources for a
  per-function Sauer-style DNF lower bound - none found (a non-finding,
  Fig 8 :39 scope).

Sources (read in full or in the quoted sections):
- Y. Filmus, O. Meir, A. Tal, "Shrinkage under Random Projections, AC
  and Cubic Formula Lower Bounds", ECCC 2020/180 (Khrapchenko Def 7.9,
  Thm 7.10; crediting V. M. Khrapchenko, Problemy Kibernetiki 23, 1971).
- B. Rossman, "Lecture 2: Gate elimination and formula lower bounds",
  Univ. of Toronto 2429, 2019 (Khrapchenko's Corollary 5; Schnorr 1974's
  gate elimination C(XOR_n) >= 3(n-1)).
- B. Rossman, "Lecture 3: Andreev's function, Nechiporuk's method",
  Toronto 2429, 2019 (Nechiporuk's Theorem 8, sub_V(f) Definition 4).
- S. Jukna, "Boolean Function Complexity: Advances and Frontiers",
  Springer 2012 (Theorem 6.16 Nechiporuk; the n^2/log n cap).
- N. Nisan, M. Szegedy, "On the degree of boolean functions as real
  polynomials", Computational Complexity 4:301-313, 1994.
- "VC-Dimension vs Degree: An uncertainty principle for Boolean
  functions", arXiv:2510.13705 (deg_F(g) >= n - VC(g)).
- M. Goos, S. Kiefer, W. Yuan, "Lower Bounds for Unambiguous Automata
  via Communication Complexity", ECCC 2022/15 (rectangles, cover
  numbers).
- M. Goos, T. Pitassi, T. Watson, "Deterministic Communication vs.
  Partition Number", ECCC 2015/050 (the DNF/nondeterministic-decision-tree
  identification).
- McGill notes on communication complexity (D(F) >= log rank M_F;
  discrepancy's direction, Prop 3.2) and R. Roughgarden,
  "Communication Complexity (for Algorithm Designers)",
  arXiv:1509.06257 (Corollary 4.4, covers to deterministic CC).
- Sauer-Shelah lemma (Sauer 1972; Shelah 1972; Vapnik-Chervonenkis
  1971) and the k-DNF class bound VC(D_{n,k}) = Theta(n^k) (Utrecht
  learning-theory notes, 2019).
- A. Drucker et al., "The quantum adversary method and classical
  formula size lower bounds", quant-ph/0501057 (sumPI; Khrapchenko as
  average-degree product; Theorem 27).
- The record: run177_toy_witness.py; scripts/measure_ladder_691113.py;
  measure_ladder_691113_out.json (leg_a/leg_b/leg_c, the crash-guarded
  resume); watson_measure_ladder.md; watson_demand_scope.md;
  watson_transport_rescore.md.

New artifacts: watson_pt8_techniques.md (this document),
pt8_techniques_out.json (the computed bounds),
scripts/pt8_techniques.py (the one compute pass),
Temp/opencode/pt8_techniques_compute.log (the unique log).
NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
