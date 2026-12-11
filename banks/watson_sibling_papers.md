# WATSON SIBLING-PAPERS READ: THE TWO NEW VP-VNP PAPERS AT SOURCE, THE CONTACT CHECKS, AND THE NAMED FOCUS

Mode: grounded. One loop, one well-formed question (the sibling-papers read, the origin event
doubled). Date: 2026-12-11. Method: read-class (the fetch DISCLOSED, the structure reads, the
contact checks against the record's banked rows). Zero computes, zero builds, zero Lean
builds (the Anthropic Lean formalization is READ, not built). No em dashes. Banked to
watson_sibling_papers.md and sibling_papers_out.json only; TETHER_VPVNP_TRANSFER_RECORD.md
NOT written; no existing watson_*/posts file edited. Logs sibling_papers_fetch_2026-12-11.log,
sibling_papers_extract_2026-12-11.log, sibling_papers_2026-12-11.log in Temp/opencode.

## THE QUESTION (single)

Two new VP-VNP papers landed at source: the ANTHROPIC paper (VP != VNP over every field,
the permanent's m^c(log m)^(1/3) lower bound, formalized in Lean) and the OPENAI paper
(VP and VNP are different, border circuits, exp(Omega((log n)^(5/4))), the permanent outside
characteristic two). **What should the record focus on**: read both papers at structure
level, check them against the record's banked rows (the sibling-verdict rows re-grade? the
barrier audit corroborated? the transfer lane's bridges supplied or refuted? the corridor's
instruments contacted? PT-10's magnification table updated? the S4-SO1 census updated?),
and NAME THE FOCUS.

Cost if wrong: one read. Undoable: yes, every row is a resolved row either way. Reversed by:
a misquote of either paper (every quote below is verbatim from the fetched full text), or
F-SP-1..F-SP-4 firing (see the falsifier list).

## SEARCHED FIRST (A3)

The record's closure, per the governing brief: the sibling rows (Run 1112, Run 1115, and the
banked watson_sibling_read.md with its five-way delta map and its inward probe), the barrier
audit (Run 1113's three-way split and the Frege refusal), the transfer lane (Run 1168's
composition spec, the S4-SO1 chain Runs 1191-1199, the four bridges B-1..B-4 Run 1203), the
corridor's instruments (the per-cell (tau, nu) pairs, the CERT form, the census replay), PT-10's
magnification-table methodology (Runs 1084/1089/1105), the outside-closure read's fetch
precedent (Run 1184's websearch, Run 1191's fetch DISCLOSED AS A FETCH), the witness leaf
(Run 738's super-polynomial requirement), the mode discharge (Run 1104), and the standing
order (Run 1210). Nothing in the closure holds either new paper: the read question is live,
not refuted (Fig 8 :39).

---

## PART 1: THE FETCH (DISCLOSED)

FETCHED 2026-12-11, disclosed as a fetch on every row (the Run 1191 precedent: fetches are
disclosed, never passed off as banked):

- banks/anthropic_vp_vnp/paper.pdf (1,023,554 bytes, 70 pages), from
  raw.githubusercontent.com/anthropics/formal-math/main/vp-vnp/paper.pdf
- banks/anthropic_vp_vnp/README.md (1,799 bytes), the Lean repo's README
- banks/openai_vp_vnp/paper.pdf (211,298 bytes, 30 pages), from
  raw.githubusercontent.com/openai/math/main/preprints/VP-and-VNP-are-different-November-23-2026/paper.pdf
- text extractions: banks/anthropic_vp_vnp/paper_text.txt (256,081 chars) and
  banks/openai_vp_vnp/paper_text.txt (91,972 chars), pypdf 7.1.1, page-marked

Provenance on every row below: FETCHED 2026-12-11, quote verbatim from the fetched text.

---

## PART 2: THE STRUCTURE READS

### 2a. The ANTHROPIC paper (FETCHED 2026-12-11)

Title: "VP != VNP OVER EVERY FIELD", by Claude (Anthropic).

The abstract, verbatim (paper_text.txt lines 5-14):

> "We prove that every arithmetic circuit that computes the permanent of an m x m matrix
> over the reals has more than m^c(log m)^(1/3) gates, for some constant c > 0 and all
> sufficiently large m. The same bound holds over every field of characteristic other than
> two and, for the Hamiltonian cycle polynomial in place of the permanent, the same bound
> holds over every field. Hence VP != VNP over every field. This is the algebraic analogue
> of the conjecture P != NP, but it does not settle that conjecture. Algebraic circuits must
> work for all inputs in the field and its extensions - not just 0 and 1 - thus our
> superpolynomial bound does not apply to Boolean circuits. The result was discovered by an
> internal research Claude model and has been formalized in Lean."

The scope line, verbatim: the abstract's own two sentences above ("it does not settle that
conjecture"; "our superpolynomial bound does not apply to Boolean circuits"), plus the
introduction's "In this paper, we resolve the latter problem, but not the former", plus
Section 2.5's "The results of this paper therefore say nothing about whether NP-complete
problems have fast algorithms."

The lower bound's form: Theorem 1.1 (thm_allfields) prices every GENERAL arithmetic circuit
(no depth restriction, no constant restriction, cancellations free) AND every approximating
circuit (Theorem 1.4, thm_approx: circuits over the formal Laurent series k((epsilon)),
computing f + epsilon*g) for PERM_m and HC_m at more than m^c(log m)^(1/3) gates, i.e.
2^Omega((log m)^(4/3)), over every field (the permanent outside characteristic two, where it
coincides with the determinant; the Hamiltonian cycle polynomial over every field). Their
own placement: "the best previous lower bound for an explicit polynomial of degree d in n
variables is the bound Omega(n log d) of Strassen and of Baur and Strassen"; "no lower bound
of larger order than m^2 log m was known for PERM_m"; the bound is quasipolynomial against
exponential upper bounds 2^O(m) [Rys63, Gly10, Cur26].

The proof outline's machinery (their Figure 1 and Section 2): a two-case DICHOTOMY on the
field. Theorem 2.2 (thm_alt), verbatim: "Over every field k at least one of the two
hypotheses of Definition 2.1 holds"; "We do not know which of the two hypotheses holds, even
over R, nor do we show that the two are mutually exclusive." The two cases run on SPECTRAL
POINTS, "a variant of Strassen's asymptotic spectrum" called prices, existing only by Zorn's
lemma (prop_gauge). Common part: prices and ranks as distances (lem_hubs), two crossing wires
(prop_crossing), prices have nonpositive curvature (thm_cn). Flat case: Euclidean
configurations are prices, the balanced sets cost about k^(3/2) bits, the wire-network
polynomial f_{k,l} carries the rate log L >= l k^(3/2)/16. Contracting case: the polynomial
Phi of "the sums over the weighted runs of all short nondeterministic programs", an
accelerator refutation at all scales and a diagonal argument (thm_noacc), through the
Poincare inequality, the laws, trees, and computations that can be cut.

The Boolean break, their own words (Section 2.5): "A Boolean circuit for HC_m amounts to an
arithmetic circuit over F2 that only has to be correct on the inputs 0 and 1. So instead of
HC_m it may compute any polynomial g = HC_m + sum_i (x_i^2 - x_i) h_i, and our theorem says
nothing about such g. The proof breaks at the two steps that look inside the circuit (marked
C in Figure 1)." The determinant break: "the proof must fail for it, and it fails at one
point only: the reduction of clause sums to the permanent (the arrows marked P)".

The barrier paragraph, verbatim (Section 1.2):

> "Algebraically natural proofs [FSV18, GKSS17], the analogue of the natural proofs of
> Razborov and Rudich [RR97], may be unable to prove superpolynomial lower bounds for general
> circuits, and there is evidence in both directions [CKRST20, KRST22]. In the contracting
> case no property of polynomials other than low degree is used, and the argument ends in a
> diagonalization. We have not analysed how it relates to relativization and algebrization
> [BGS75, AW09]."

Also banked from the same paragraph: "occurrence obstructions, on which the original plan
relied, cannot give superpolynomial bounds [IP17, BIP19]" (the field's own negative, on the
GCT plan). GCT bearing: the proof uses neither representation theory nor orbit closures; the
border result implies the permanent is not approximated by determinants of polynomial size
over C, the Mulmuley-Sohoni conjecture face, "the one numbered statement of this paper that
is not formalized in Lean".

The Lean formalization's status (Section 3, Appendix Q, and the README): Lean 4.33.1,
Mathlib at commit 0df444a360e; "contains no sorry outside Challenge.lean, which states the
theorems for checking"; "uses no native_decide and declares no axioms"; axioms
propext/Classical.choice/Quot.sound only, printed by scripts/PrintAxioms.lean; a second,
independently written kernel, nanoda, rechecked the proofs (Comparator); every numbered
statement except Remark N.6 has a Lean theorem; and the honesty line, verbatim: "Whether the
statements say what is meant was judged only by AI readers. No human mathematician has
checked the development, the statement file or the proofs." The README adds: "Research
artifact. Not maintained and not accepting contributions." READ, NOT BUILT: no Lean build
was run anywhere in this pass.

The sibling is NOT cited: zero hits for arXiv 2611.30887, Yianni, Allahyar, 17/7, or gate
elimination in the full text.

### 2b. The OPENAI paper (FETCHED 2026-12-11)

Title: "VP and VNP are different", by OpenAI (preprint folder dated November 23, 2026).

The abstract, verbatim (paper_text.txt lines 5-10):

> "We prove that VP differs from VNP over every field. The lower bound holds for border
> circuits and is superpolynomial, of the form exp(Omega((log n)^(5/4))). In particular it
> applies to the permanent outside characteristic two. The proof trades two kinds of hardness
> against one another: the rigidity of tensor networks priced in Euclidean space, and the
> ability to diagonalize even against degenerating nonuniform circuits by replaying their
> computations inside a wire budget."

The scope line, verbatim: "Where this sits. We mean separation at the polynomial scale; there
are harder quasipolynomial questions (notice the formulation already in [76]); see also [54]",
and "Nor is this a separation for decision problems in the Boolean model."

The lower bound's form: Theorem 1.1 (separation): over every field, border circuits for
f_n require exp(Omega((log n)^(5/4))) gates, "even measuring approximation in degree n only",
where f_n = sum over x in {0,1}^n of c_x Z_{1,x1}...Z_{n,xn} and c_x counts accepting paths
of an ordinary universal machine running the program encoded by a self-delimiting prefix of
x with x itself as input (n^1000 bit steps; malformed or over-clock paths rejected). The VNP
upper bound is by a Cook-Levin tableau. Corollary 1.2: the same lower bound for the directed
Hamiltonian cycle polynomial, and except in characteristic two the permanent, and for
determinantal complexity including border; the degree-N padded m x m permanent in
characteristic zero is excluded from the determinant orbit closure for m <= N <=
exp(c(log m)^(5/4)).

The proof outline's machinery (the hinge, Section 2, through Section 9): a DICHOTOMY on the
strict-shortening hypothesis. Bit tensor networks: "Joining ports sums over a shared bit";
a width-b cable joins b pairs of ports; nodes placed in a metric space, "charge width times
distance for each cable". Definition 2.1: a strict shortening is a finite sum identity for
the crossing tensor C_{D,m} over a field, using A networks in the unit ball each of cost <= w
with w + 2D log2 A < 2Dm. Without strict shortening: a direct, short proof (a bounded-degree
expander, balanced cuts, the balanced-product decomposition into multilinear pieces, rank
across a cut bounded by 2^O(d) poly(n+s), and the hub displacement saving priced in Euclidean
distance). With strict shortening: the stretch theorem 3.1, "stretch because a single fixed
saving will boost the lower bound to stretched exponential"; the replay lemma 3.2 (the
contraction replayed with the hypothetical small circuit substituted for every processor,
inside a wire budget; matrix entries W_mu by counting modulo p with poly(M) cost per path and
poly(M) bits of advice) and the boundary-evaluation lemma 3.3 (the limit circuit's constants
realized as an eigenvector law for operators whose entries are replayed by counting; certain
universal weights inserted; Cartier operators in positive characteristic). The iteration:
"Wire saving in big networks must be made to iterate"; ribbon-like switching hosts, Lemma 7.1
iterated through T epochs; the 11/12 clearing scheme of Section 8, "adapting the striking
square scheme of [20, section 2]" where [20] is "Claude (Anthropic). A 2^o(n) Time Algorithm
for 3-SAT. Hexagon:2610.00577v1, 2026".

The strategy line, verbatim:

> "Thus the proof is not just a rigidity argument and not just an algorithmic lower bound
> (for a different use of algorithms and diagonalization in lower bounds see [82]): if
> geometry fails to prove hardness directly, its failure powers a hierarchy theorem."

The Lean formalization's status: NO Lean development is named anywhere in the paper (zero
Lean mentions in the full text). The paper's own reference [59] is an earlier OpenAI
manuscript (September 24, 2026, a cubic lower bound for border determinantal complexity of
the permanent) which the ANTHROPIC paper says comes with a Lean development [OAI26]; the
paper read here names none for itself. Named-not-read: reference [62] "The Exponential Time
Hypothesis is False", OpenAI, October 25, 2026, in their own reference list (out of scope
this loop; F-SP-3).

The sibling is NOT cited: zero hits for arXiv 2611.30887 or the Boolean gate-elimination
race in the full text.

---

## PART 3: THE CONTACT CHECKS (C-1..C-6, per the record's banked rows)

### C-1. THE SIBLING-VERDICT ROWS RE-GRADE? NO RE-GRADE.

Run 1112's verdict (the sibling PUBLISHED, VARIANT; the 17/7 embedding encoding-bound) and
Run 1115's sharpened form (the sibling's technique chain encoding-bound END TO END) rest on
three load-bearing clauses. All three stand:

1. THE SPECIES IS PUBLISHED: the sibling remains the record's only banked SAT-encoding
   Boolean lower bound, and NEITHER new paper cites it (zero hits in both fetched texts).
   The record's own rows are untouched.
2. THE TECHNIQUE CHAIN ENCODING-BOUND: the new papers are a different frame entirely
   (arithmetic/border circuits over arbitrary fields, formal polynomials) and instantiate on
   NO record object. The Run 1115 arithmetic cap carries: even a hypothetical record-side
   landing of either technique would sit below the n = 6 CERT row, since their per-bit or
   per-processor yields are constant and their bounds are asymptotic in a different currency.
3. THE FOUR-DECADE LINEAR BOOLEAN CEILING STANDS: both papers explicitly refuse the Boolean
   inference at their own scope lines (Anthropic Section 2.5's g = HC_m + sum (x_i^2 - x_i)
   h_i and the C-arrow break; OpenAI's "Nor is this a separation for decision problems in
   the Boolean model"). The Boolean gate-elimination race the sibling joins (Blum 3n through
   Mishra-Santhanam 4n) is not touched by either paper.

What changes: the record's lineage map gains two NEIGHBOR rows at the species' ALGEBRAIC face,
delta-scoped per the Run 1107/1112 scope-line discipline (deltas only, never the species,
never existence). The sibling verdict itself: unchanged.

### C-2. THE BARRIER AUDIT CORROBORATED? YES, AT THE PAPERS' OWN SCOPE LINES.

Run 1113's split rows (X killed-by the BGS75 oracle, M killed-by the low-degree extension at
Stage 3's exact-zero test, C survives relativization, the Frege move REFUSED) are untouched:
neither paper touches the record's certificates, its census machinery, or its content rows.
What the papers CORROBORATE is the audit's FORM, at four field-side anchors:

1. The Anthropic abstract and Section 2.5 name the Boolean break exactly where the record's
   audit prices it: a superpolynomial ALGEBRAIC bound carries no Boolean inference, the
   break located at specific named proof points (the two C arrows).
2. The Anthropic barrier paragraph states the algebraic natural-proofs exposure with
   "evidence in both directions" and states verbatim: "We have not analysed how it relates
   to relativization and algebrization [BGS75, AW09]" - the papers' own barrier exposure is
   PRICED-ELSEWHERE, the audit's exact posture.
3. The OpenAI proof's second half IS a diagonalization/hierarchy theorem (its own strategy
   line: "if geometry fails to prove hardness directly, its failure powers a hierarchy
   theorem") - the genus BGS75 prices, named by the record's own row.
4. The record's OWN NAMED BARRIER - the algebraic route's exclusion, counting does not imply
   decision (Run 1113 Q7/Q58's ARITHMETIC_VPVNP class-level cut) - is now corroborated BY
   THE FIELD ITSELF: two algebraic-frame separation artifacts, both explicitly refusing the
   Boolean/decision inference in their own scope lines.

The new papers join Run 1113's barrier rows as corroboration rows. No row re-grades.

### C-3. THE TRANSFER LANE'S BRIDGES SUPPLIED? NOT SUPPLIED.

Against Run 1203's four bridges B-1..B-4, checked per bridge, never averaged:

- B-1 THE ALIGNMENT STATE: absent. The papers work with formal polynomials (PERM_m, HC_m,
  f_n over Z variables with c_x path-count coefficients); no corridor row is consumed, no
  z-keying exists, and no state shared by a SAT domain and a formula variable set appears.
- B-2 THE PRESERVATION CLAUSE: absent (no gap-preservation face anywhere in either outline).
- B-3 THE CONFORMITY FACE: absent.
- B-4 THE SATISFACTION PRICE: absent (no Pr[phi(alpha_z) = 1] >= 1-eps over a manufactured
  distribution face anywhere).

Run 1184's mismatch row stands unchanged: every published claim here consumes problem-side
hardness at asymptotic scale; no found conversion consumes object-side per-width rows; the
conversion remains exactly the all-N uniform statement, T7.

ONE contact named (a row to check, never a bridge): the OpenAI target family f_n - path
counts of a universal machine over self-delimiting prefix programs, rejected on malformed
paths - is the record's composition-spec S1 SOURCE SHAPE (Run 1168: "range avoidance on PTT
gives explicit f_n in O2P \ SIZE[n^k], FS2P-generated") instantiated in the algebraic frame.
The frames differ (formal-polynomial sums over {0,1}^n with a Cook-Levin tableau VNP upper
bound, vs the record's FS2P corridor face), and no corridor row is consumed. Named, priced
nowhere, never a bridge.

### C-4. THE CORRIDOR'S INSTRUMENTS CONTACTED? CONTACTED AT THE SHAPE LEVEL ONLY.

Three shape-level contacts, each held apart (Fig 12 :125-126), no corridor row instantiated:

1. THE CUT/RANK ARITHMETIC. Theirs (OpenAI Section 2): the balanced-product decomposition
   into multilinear pieces, rank across a balanced cut bounded by 2^O(d) poly(n+s), the hub
   displacement saving priced in Euclidean distance. The record's: the split rank/area
   instrument family (Run 1097's corrected minDNF >= ceil(log2 rank(M)); Run 1126's area
   bound; the per-cell (tau, nu) LP pair, depth = tau - nu = the integrality gap). Same genus
   (cover/packing cost accounting over cuts), different geometry (Euclidean wire pricing vs
   hypergraph LP integrality). The record's rank-as-bound row is RETRACTED (Run 1097); the
   valid survivors are the log2-rank and area forms. The contact prices nothing.
2. THE REPLAY NAME. Theirs (OpenAI Lemma 3.2 / Section 9): replaying a whole contraction with
   the hypothetical small circuit substituted at every processor, inside a wire budget,
   transcripts guessed and checked by sorting - the diagonalization engine. The record's: the
   corridor's census replay (byte-identical re-runs of banked instruments, the R1a/R1b/R1c
   gate form). ONE NAME, TWO QUANTITIES: the corridor's replay verifies instances; the
   OpenAI replay diagonalizes. What crosses per Fig 4 :22 is the method shape (replay as an
   instrument), never the bound.
3. THE DICHOTOMY SHAPE. Both papers are two-case theorems (Anthropic thm_alt: at least one
   hypothesis holds, unknown which; OpenAI: no-shortening gives the direct bound,
   shortening powers the stretch theorem). The record's corridor reading (Run 1106: capacity
   < demand at the fixed point, spectral ratio 2^(-2/3) kills the rate) is a wall that holds
   whichever way the unknown constant goes. Shape-level corroboration of wall-shaped
   readings; no row moves.

### C-5. PT-10'S MAGNIFICATION TABLE UPDATED? NO UPDATE.

Neither paper instantiates the corridor's measured inequality (Run 1089's theorem-level
negative untouched; Run 1184/1185's no-conversion verdict untouched). Two field-side
negatives bank BESIDE the table: (i) the Anthropic paper's own GCT row: "occurrence
obstructions... cannot give superpolynomial bounds [IP17, BIP19]" - corroborating the
record's negation rows; (ii) the Anthropic flat-case instrument is NON-CONSTRUCTIVE (spectral
points existing only by Zorn's lemma, prop_gauge) - outside the record's certificate norm by
construction (Run 738's four receipt properties price such an instrument as not a receipt
class). No new table row: the papers are problem-side asymptotic claims; the corridor's rows
are object-side per-width.

### C-6. THE S4-SO1 CHAIN'S MACHINERY CENSUS UPDATED? YES - THE FIRST NEW MACHINERY CANDIDATES SINCE THE BANKED ROWS.

Run 1170 banked HN21/GK23 as the machinery candidates and the stall S4-SO1 (the
HN21-adaptivity-inversion: boosting adaptivity is learner-internal; a reduction needs
oracle-adaptivity; "NO CONCRETE ADAPTIVE REDUCTION WAS EVER OPENED"). The new papers supply
three named machinery candidates, ROWS TO CHECK, NEVER BRIDGES:

- M-C1, THE STRETCH-THEOREM ITERATION MACHINERY: OpenAI Theorem 3.1 + Lemma 7.1 + Section 8 -
  a single fixed wire saving, iterated through T epochs over ribbon-like switching hosts,
  compounding to a stretched-exponential bound. This is exactly the S4 face's GENUS
  (Run 1168: S4's ell^(1-o(1)) vs O(ell) gap needing an adaptive/boosting-form reduction;
  Run 1170: the adaptivity-inversion purchase). The frame delta is exact: the adaptivity is
  carried by the replay schedule (the processors' communication budget) inside a tensor
  network, NOT by oracle-adaptivity over a learner. What transfers per Fig 4 :22 is the
  method shape (iterated constant-saving with absorbing bookkeeping), never the theorem; the
  S4-SO1 obligation needs an oracle-adaptive reduction from the corridor's S3 antichecker
  family to GapLearn[ell], and the frames do not touch.
- M-C2, THE BOUNDARY EIGENVECTOR-LAW LIMIT MACHINERY: OpenAI Lemma 3.3 / Section 5 - the
  limit circuit's constants realized as an eigenvector law for operators whose entries are
  replayed by counting modulo p with modest advice; universal weights inserted to avoid
  learning the limit; Cartier operators in positive characteristic. A new machinery shape for
  the census: the chain's census (HN21/GK23) held agnostic-boosting objects only. Consumption
  priced nowhere in the record.
- M-C3, THE ZORN-LEMMA PRICE INSTRUMENT: Anthropic prop_gauge - spectral points existing only
  non-constructively by Zorn's lemma, powering the flat case's length comparison. The
  census's first NON-CONSTRUCTIVE machinery candidate. At the record's certified norm
  (Run 738's four properties) such an instrument is not a receipt class; banked as a census
  row, priced nowhere.

Status line: the HN21/GK23 banked rows unchanged; Run 1182's R4/R5 adaptation prices
unchanged; Run 1209's SHAPE-3 dated route-terminal status unchanged (nothing here re-keys any
re-opener: R-O1..R-O6 untouched).

---

## PART 4: THE ADJUDICATION

### THE FOCUS NAMED

**THE CENSUS ROWS, NOT THE CLAIMS.** The record should focus on C-6: the S4-SO1 machinery
census update (M-C1..M-C3), because it is the only one of the six contact checks where the
new papers put NEW NAMED MACHINERY on the record's own priced route (the transfer lane's S4
stall), while every other lane's verdict stands unchanged and the demand lane is untouched.
Priced: the census update is a document pass, one loop. Its falsifier: the candidates fail
the frame test - the adaptivity is processor-substitution replay in a tensor network, not
oracle-adaptivity over a learner, and no found row prices the conversion (Run 1182's own R4
pricing stands).

Beside the focus, banked: the barrier audit's two field-side anchors (C-2 corroborated - the
record's algebraic-route exclusion is now the field's own explicit position, twice over); the
sibling verdict's NO RE-GRADE status (C-1); the bridges unsupplied (C-3) with the one S1-face
contact named; the corridor's three shape-level contacts (C-4, never instantiations); PT-10's
no-update (C-5) with two field-side negatives banked.

### THE SIBLING-VERDICT'S RE-GRADE STATUS

NO RE-GRADE. Run 1112/1115's verdict stands on all three load-bearing clauses; the map gains
two neighbor rows, delta-scoped (the Run 1107/1112 discipline: deltas only, never the
species, never existence).

### WHAT THE RECORD MUST NOT DO

No P=NP or P!=NP claim anywhere. The papers' own claims are third-party rows marked UNVETTED
(the record's world-census row class): the papers do NOT settle P != NP - their own scope
lines say so, verbatim ("it does not settle that conjecture"; "Nor is this a separation for
decision problems in the Boolean model"). No circuit-class claim. No corridor row re-grades.
No Lean build. The filters remain filters.

---

## THE FULL CENSUS (all fifteen referenced; each quoted verbatim and applied, or marked silent)

| Figure | Governing line (verbatim) | Application here |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The five delta components and the six contact checks C-1..C-6 are separate slots; no aggregate "new-paper similarity score" exists anywhere in this document. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | The one number this read might have averaged (a per-paper barrier-exposure rating) was never computed; per-check verdicts only. |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The decisive checks aimed where the cost sat: both papers' own full texts at source (primary), and the record's banked rows as the grounds. |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The read fired BEFORE any downstream loop could consume the new papers' claims as premises; the census rows are routed to the S4-SO1 slot that consumes them, not to S5 (which stays ordered off, Run 1173's Fig 3 discipline). |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crosses from the papers is the METHOD row (the replay-as-instrument shape, the iterated-saving shape, the eigenvector-law shape), never their bounds as receipts for the record's object. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The frame deltas are stated as the transform's honest gaps (C-3's named S1-face contact; C-4's one-name-two-quantities row), not patched. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | The read's guards: the fetch verified byte-valid (PDF headers), the quotes checked verbatim against the page-marked extraction; a mint would also need the novelty and reachability guards - none fired, the read mints only census rows. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | The pre-named contact check list C-1..C-6 WAS the bound answer shape, stated in the governing brief before the read; the direction was refusable and was not refused (C2 checked). |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | Nothing here composes the papers' machinery into a record route: the census rows are banked as named candidates whose conversion prices are unbanked (Run 1182's R4 class). |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | The two papers are frames whose closure differs from the record's; the contact banked is exactly the wall's movement face: three named census candidates, zero bridges. |
| Fig 6 | :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives." | NO import taken: no debit, no wrong atom; the papers' claims are third-party rows marked UNVETTED, the record's world-census class. |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | Both tracks ran separately: the structure reads are the outward question (what the frames hold); the S4-SO1 census update is the inward face (what the record's own route can price); never read against each other. |
| Fig 7 | :35-36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The two papers are rooms different from the record's closure AND from the sibling read's room (the Boolean gate-elimination chain); they matched the residual (the algebraic-frame face of the record's object was the unfound piece). |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." | The record's closure composes neither paper's bound into the corridor; the census rows are imports-in-waiting, each with its conversion price named absent. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | Every negative here (bridges unsupplied, instruments un-instantiated, no corridor row consumed) is a SEARCHED result over the fetched texts at structure level, scoped: the full proofs are the NEXT pass's fetch (F-SP-1). |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The full-text proofs are unreachable-at-this-pass (a budget fact, the next fetch); the bridge absence is named per bridge. Separately banked. |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | The lookup named the frame that holds the species' algebraic face (both papers at source); the elimination (the six contact checks) ran after arrival, cell by cell. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The no-bridge verdict is scoped to the fetched structure level; the papers' proof interiors are unsearched (F-SP-1), carried as the named open. |
| Fig 10 | :24 "the ground does not decay, the channel does" | The papers are new channel content read fresh at source; the record's banked rows are the ground-side anchors and none decayed through this read. |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The papers' own honesty lines are banked verbatim (Anthropic: "No human mathematician has checked the development, the statement file or the proofs"; the nanoda second kernel as the soundness face). The record's reading of their claims rests on the papers' own stated checks, marked UNVETTED. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The declared conventions: the structure-level read depth, the FETCHED date-stamp, the UNVETTED row class. None decides a verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated: the two fetched texts, the README, the record's banked rows named under SEARCHED FIRST; no blended super-method was composed from the papers' machinery and the record's. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The read proves the papers' structure and the census rows' shape; it claims nothing about SAT at scale or any circuit class. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Every quote carries paper, section, and the FETCHED stamp; every census row carries its frame delta and falsifier. The bonds travel with the claims. |
| Fig 12 | :94 "The arrangement is the substance." | The papers' machinery is read as arrangements (the dichotomy, the replay schedule, the eigenvector law), not as ingredient lists; the census rows name the arrangement deltas. |
| Fig 12 | :111 "A vocabulary without bonds can name a state and cannot name a route to one." | The census candidates M-C1..M-C3 are NAMED machinery shapes; the record holds no bond routing any of them into the S4-SO1 route - stated on each row, the Run 1199 lesson applied to the new papers. |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | The papers' currency (arithmetic circuit gates, border cost) and the record's (DNF terms, CERT rows, per-cell LP pairs) are held apart throughout; never summed, never converted by an undeclared factor. |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | No summary figure (one "superpolynomial wall" rating) exists; the per-paper and per-check readings stand separately. |
| Fig 13 | :74-76 "Two states never bond directly. It is not space-time but space, a structure, time; and two structures join only through a state." | The S1-face contact (OpenAI's f_n vs the record's S1 source shape) is a same-shape overlap, NOT a joining state: no banked row bonds the algebraic frame's f_n to the corridor's FS2P face; named on the row. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The census update is the gap's exercise: three named candidates the record's arrangements cannot produce, each needing an import with its conversion price named absent. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The bridge absence (B-1..B-4) is a verdict with its scope: named per bridge, at the fetched structure level, reversers named. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The census candidates failing the frame test is a claim about THIS census; a different instantiation is a claim not yet made, not a missing method. |
| Symbols | :53 "|phi| ... How much it costs to state phi, under a declared code." | The focus's price is stated in the record's declared currency (one document loop; the papers' claims UNVETTED third-party rows). |

No figure line was strained to fit. Silent entries: none. The two-currency readings
(Fig 12 :125-126/:130) are handled by holding the currencies apart, which is what the line
itself instructs.

---

## THE ROWS

### The sibling-papers read's landing row

BANKED: the two papers read at source at STRUCTURE level (the fetch DISCLOSED, FETCHED
2026-12-11); the six contact checks resolved: C-1 NO RE-GRADE (the sibling verdict stands;
+2 neighbor rows, delta-scoped); C-2 CORROBORATED (the barrier audit's form confirmed at the
papers' own scope lines; +2 field-side anchors; the record's algebraic-route exclusion now
field-side, twice over); C-3 NOT SUPPLIED (B-1..B-4 all absent; one S1-face contact named,
never a bridge); C-4 CONTACTED AT SHAPE LEVEL ONLY (three named shape contacts, zero corridor
rows instantiated); C-5 NO UPDATE (two field-side negatives banked); C-6 UPDATED (the first
new machinery candidates since the banked rows: M-C1 the stretch-theorem iteration machinery,
M-C2 the boundary eigenvector-law limit machinery, M-C3 the Zorn-lemma price instrument -
rows to check, never bridges). THE FOCUS NAMED: THE CENSUS ROWS, NOT THE CLAIMS - the
S4-SO1 machinery census update, priced as one document loop, with the barrier anchors banked
beside.

### The record's updated state

- The lineage map: +2 neighbor rows (the two papers), delta-scoped per the Run 1107/1112
  scope-line discipline. The sibling row unchanged; neither paper cites the sibling.
- The barrier rows: Run 1113's split stands untouched; +2 field-side anchors (the papers'
  own Boolean refusals and the named unanalysed relativization/algebrization exposure).
- The transfer lane: bridges unsupplied; the S4-SO1 census +3 named candidates; Run 1209's
  SHAPE-3 dated route-terminal status unchanged; the re-openers R-O1..R-O6 untouched.
- The demand lane: untouched. T7 priced never attempted, unchanged. Run 1210's standing
  queue unchanged.
- No corridor row re-grades. No falsifier fires. No route unblocks. The filters remain
  filters.

### The next move

1. The main session stamps this landing row and routes the two papers into the citation map
   (the Run 1107 pattern: on their own run, deltas only).
2. The priced NEXT pass's fetch, DISCLOSED: the full-text proofs (the Anthropic appendices
   A-P at proof level; the OpenAI Sections 2-9 at proof level), with the check targets
   F-SP-1/F-SP-2 (whether any proof step consumes a Boolean or DNF object) and the M-C1/M-C2
   pricing against the S4-SO1 P1/P2 rows (the fetched-text anchors Run 1191's
   :2860-2864/:1994-1997 already banked on the TR26-052 side).
3. The record's standing order unchanged (the 24 census fire in flight, the D-completion
   pass, the WO_EDGES M22 test): no falsifier fired, no route unblocked, no re-order.

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

- Not known: the full-text proofs of both papers (the NEXT pass's fetch, disclosed; F-SP-1).
- Not known: whether the OpenAI paper has any companion Lean development not named in the
  paper text (the paper names none; the user gave no repo URL beyond the paper).
- Not known: the Anthropic Lean repo's Solution.lean content beyond what the README and
  Appendix Q state (READ, not built; no Lean builds run).
- Not known: the OpenAI reference [62] "The Exponential Time Hypothesis is False" (October
  25, 2026) - named in their own reference list, not read, out of scope this loop (F-SP-3).
- Not known: the papers' peer-review status (both are lab preprints; the Anthropic README
  says "Research artifact. Not maintained and not accepting contributions.").
- Closure searched: the record's banked rows named under SEARCHED FIRST; both fetched papers'
  full texts at structure level (abstracts, intros, proof outlines, the Boolean-break
  sections, the barrier paragraphs, the Lean sections, the reference lists in full); the
  Anthropic README at source; both papers' reference lists checked for the sibling (zero
  hits).

NO P=NP OR P!=NP CLAIM ANYWHERE IN THIS DOCUMENT. NO CIRCUIT-CLASS CLAIM. NO CORRIDOR ROW
RE-GRADED. The papers' claims are third-party rows marked UNVETTED, never receipts. The
filters remain filters. Circle.
