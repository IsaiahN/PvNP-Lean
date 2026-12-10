# THE MEASURE ROUTE — NODE 3: THE CLASS MEMBERSHIP OF THE CERTIFICATION TASK
Banked: C:\Users\Admin\Desktop\decode\watson_node3_class.md (2026-12-07, node-3
analysis subagent of the measure route, WATSON ANALYSIS PASS on Run 866's
landing gate). NO BUILDS (this pass read files and searched the web only).
NO P=NP OR P!=NP CLAIM. The filters remain filters. Do NOT write
TETHER_VPVNP_TRANSFER_RECORD.md (the main session stamps).

## 0. THE FIVE-LINE HEADER

- DECIDES: whether the measure route's node-3 gate — "the survivor's
  certification task lands in NP decision, not oplus-P" (record line 26-27;
  watson_measure_node2.md §6) — is passable for mu_C, i.e. the class of the
  task "decide whether the F2 rank of the incidence-parity matrix of
  subcube-supported columns is >= r".
- HOURS: no builds; one analysis pass (the derivations in §2 are done by
  hand here against the calibrated harness semantics) plus a web pass
  (7 searches, log in §6). Executed this session.
- PRIOR CASE: the record's refuted link (oplus-P lower bound does not give
  P != NP; TETHER record lines 176-183 and 223-241 — the valid direction is
  NP not-in-P/poly); the calibrated harness semantics
  (scripts/measure_node2_harness.py: the matrix is built from the EXPLICIT
  ANF monomial list at every rung); Papadimitriou–Yannakakis 1986 (succinct
  representations jump the class ladder: P-complete -> PSPACE-complete,
  NP-complete -> NEXPTIME-complete); min-rank over finite fields is NP-hard
  (Peeters 1996; NP-hard to approximate over any finite field, Chawin–Linial
  2023) — rank extremization over EXPLICIT structured objects lives in the
  NP world, not the oplus-P world.
- ANALOGUE: the log-base forcing at node 2 ("rank <= #ANF monomials <=
  2^gates gives log2(rank) <= gates" — watson_measure_node2.md lines 113-116):
  the UPPER-bound direction of (iv) is certified STRUCTURALLY, without
  computing any ANF. The same move resolves node 3: the class of the
  certification task is set by the PRESENTATION, and the instrument's two
  directions each have a presentation that never materializes an exponential
  object.
- LIMIT (the refuter): this classification DIES (must be revised) if:
  (alpha) some entry of the incidence-parity matrix is not poly-computable
  from the explicit monomial list — it is (each entry is one ANF
  coefficient, §2.1); (beta) the cut-witness verification is not poly — it
  is (the matrix materializes at <= M x <= M from the list, §2.2);
  (gamma) the family closed form cannot be evaluated to a decision-grade
  precision in poly(k, ell) — the Stirling precision lemma must then be
  proved, not assumed (§4, R2); (delta) the landing's eventual NP target
  turns out to need the SUCCINCT (circuit) presentation for its
  lower-bound certificate — then the obstruction is NAMED (the target's
  lower-bound certificate must be re-derived in explicit-ANF form, §3.4).

## 1. THE ENTRY CENSUS (what was read)

- TETHER_VPVNP_TRANSFER_RECORD.md lines 1-310: node 3 of the BST ("survivor
  must land in NP decision, not oplus-P (already a refuted link for
  oplus-P)"), the corrected blockage-3 crossing ("change the TARGET to an
  NP decision problem"), and the STALE CLAIM CORRECTED (P=NP does not put
  #P in FP; a lower bound against a parity/count does not refute P=NP).
- watson_measure_node2.md (Run 866's full report): the survivor mu_C, the
  exact combinatorial form of comm_rank, the closed family form
  log2(ell*C(L,L/2)) + ell*sqrt(kL), and §6's node-3 statement — "whether
  the SUBCUBE-STRUCTURED restriction ... lands in NP decision is THE NAMED
  OPEN".
- scripts/measure_node2_harness.py (the calibrated semantics): the
  flattening-rank routine builds the matrix from the EXPLICIT monomial
  list; calibration 2/4/6 exact at (2,1),(2,2),(3,1); rung monomial counts
  2/4/6/12/70.

## 2. THE DECOMPOSITION (the four Watson lines)

### 2.1 THE MATRIX'S SHAPE, AND THE EXACT ENTRY SEMANTICS (precision fix)

The prompt's phrasing ("rows = the bit positions, entries = the F2 parities
of each monomial's literals at each position") is garbled. The calibrated
semantics (harness lines 71-100, matching the record's corrected values) is:

  Across a cut A of the variables, the matrix has rows = the distinct
  A-parts of the ANF monomials, columns = the distinct B-parts, and the
  entry at (S_A, S_B) is the ANF coefficient f_hat(S_A u S_B) — because the
  pair (S_A, S_B) determines the monomial T = S_A u S_B uniquely, each cell
  admits at most one monomial, so the "cell parity" is vestigial: the
  matrix IS the ANF support indicator arranged as an
  (A-subset) x (B-subset) grid. Equivalently, by the Mobius formula
  f_hat(T) = XOR of f over the up-set subcube {x : x_i = 1 for i in T},
  each entry is the PARITY OF f OVER ONE SUBCUBE — the parity lives in the
  entries, not in the cell tallies.

Two dimension facts follow immediately:
  (a) the ambient grid is 2^{|A|} x 2^{|B|} — exponentially large in
      general; but
  (b) from the EXPLICIT monomial list of length M, the matrix collapses to
      a <= M x <= M materialization (only occurring parts matter; zero
      rows/columns do not affect the rank), and rank <= #distinct parts
      <= M. The harness builds exactly this (bug-fix 2 of Run 866: the
      shortcut "#distinct A-parts" is wrong — the parity-4 instance has 3
      distinct A-parts and rank 2 — but the COLLAPSE is what the harness's
      exact routine already computes, at <= M x <= M).

Toy-scale answer (the banked data): on the family rungs the monomial
counts are M = ell*C(L, L/2) = 2, 4, 6, 12, 70 for (k,ell) =
(2,1),(2,2),(3,1),(3,2),(4,1) — the matrix materializes (<= 70 x 70 at
(4,1)) and the task is IN P there, which is exactly what the harness
executes. THE ADVERSARY QUESTION: for an ARBITRARY circuit C with g gates,
the ANF can have up to 2^g monomials (see §2.4: |ANF(C)| <= 2^g, tight up
to a constant factor in the exponent — the OR-of-m-disjoint-pairs circuit
reaches ~2^{g/3}), so the honest explicit presentation of an arbitrary
circuit-computable f is exponentially larger than the circuit. Both
presentations are legitimate decision problems with different input
measures; THE CLASS IS SET BY THE PRESENTATION (§3), not by the adversary.

### 2.2 THE WITNESS-SHAPED READING (the prompt's item 2, made exact)

The prompt's witness reading ("the witness = r columns ... the task is an
NP task if the witness is the column set itself") needs three corrections
before it is true:

  (i) "r monomials" ALONE IS NOT A WITNESS. In the calibrated semantics
      the rows are indexed by A-PARTS, not by monomials, and the row of a
      chosen monomial depends on the ENTIRE ANF list (the row at A-part
      S_A is the vector of f_hat(S_A u S_B) over all B-parts S_B). Two
      functions can share the same r chosen monomials and have different
      rows. The witness that works for the existential task is THE CUT:
      witness = the balanced set A (n bits); verification = the P
      procedure of the fixed-cut task (§2.3) on the input list.
  (ii) FOR A FIXED CUT NO WITNESS IS NEEDED AT ALL: from the explicit
      list, build the <= M x <= M grid (hash the parts, O(M n)) and run
      F2 Gaussian elimination (poly; rank over explicit fields is even in
      NC — Mulmuley 1987; singularity over F_p is complete for Mod_pL,
      BDHM92, per Mahajan–Sarma's survey table). The task is in P.
  (iii) The r-rows / r-minor witnesses ARE poly-verifiable here whenever
      they are needed: on YES instances of the fixed-cut task the rank r
      satisfies r <= M <= input size, so a written-out witness of r rows
      (each row having <= M nonzero coordinates — only occurring B-parts)
      is poly-size in the input. But since the fixed-cut task is in P,
      the witnesses are never load-bearing; they matter only in the
      SUCCINCT regime, where they FAIL (§2.5).

### 2.3 THE TASK'S CLASS, EXPLICIT PRESENTATION (the calibrated semantics)

  Task (E-cut): input = the ANF monomial list L (each monomial a subset of
  [n], poly bits), threshold r (binary), quantifier = "exists a balanced
  cut A" (|A| = n/2, or the wire-tolerance balance of the record's
  semantic). Decide: exists balanced A with rank_F2(grid(L, A)) >= r.
  CLASS: IN NP. Witness = the cut A (n bits). Verification = the P
  procedure of §2.2(ii). No oplus-P involvement: the existential quantifier
  over cuts makes this an ordinary NP decision problem — the same reason
  min-rank-style extremization over explicit objects is NP-hard rather
  than oplus-P-hard (Peeters 1996; Chawin–Linial 2023).
  Whether (E-cut) is also in P is UNKNOWN and NOT NEEDED for node 3
  (a max over C(n, n/2) cuts of a rank; plausibly NP-hard; NO CLAIM —
  banked as a filter, §5 R5).

  Task (E-fixed): input = L, an explicit cut A, threshold r. Decide:
  rank_F2(grid(L, A)) >= r. CLASS: IN P (Gaussian elimination on the
  materialized <= M x <= M grid).

  Task (F) — the family side: input = (k, ell, R). Decide:
  log2(ell*C(L,L/2)) + ell*sqrt(kL) >= R with L = 2^{k-1}. CLASS: IN P —
  via the closed form, WITHOUT materializing the exponentially large ANF
  (M = ell*C(2^{k-1}, 2^{k-2}) is exponential in k): log2 C(L, L/2) =
  L - 0.5*log2(pi*L/2) + O(1/L) by Stirling, computable to decision-grade
  precision in poly(k, ell) (small L exactly; large L by the Stirling
  series with explicit remainder bounds). The precision step is a named,
  priced lemma (§4 R2) — it is the only thing between the closed form and
  a formal P-membership proof.

### 2.4 THE UPPER-BOUND DIRECTION NEEDS NO ANF AT ALL (the structural lemma)

The (iv) check — mu_C(f_C) <= size(C) for an arbitrary circuit C — does
NOT require computing f_C's ANF (which would be the oplus-P-flavored
computation). Lemma (proved here by induction on the circuit):
  |ANF(C)| <= 2^g for a g-gate circuit.
  Proof: input/constant gates have 1 = 2^0 monomials; an XOR gate's ANF
  support is the symmetric difference of the two supports (size <= sum
  <= 2^{g1} + 2^{g2} <= 2^{g1+g2}); an AND gate's ANF is contained in the
  pairwise unions (size <= product = 2^{g1} * 2^{g2} = 2^g).
Then rank <= |ANF| <= 2^g (each ANF monomial's 0/1 communication matrix
across any cut is rank-1), so log2(max(rank,1)) <= g — the record's own
log-base forcing, now with its induction made explicit — and the
correction term sum_c sqrt(W_c) is computable in P from the wire list.
So the ENTIRE (iv) certificate for an arbitrary circuit is P-computable
from the circuit description (modulo the wire-model normalization, which
is the record's separate open item 3 and is untouched by node 3).

### 2.5 THE SUCCINCT PRESENTATION IS THE oplus-P REGIME (and the
###     subcube structure does not rescue it)

  Task (S): input = a circuit C (or any poly-size generator) and r;
  the ANF monomial set is only implicit. Decide the same rank question.
  DERIVED FACTS (this pass):
    - A single entry of the grid equals f_hat(T) = XOR of C(x) over the
      up-set subcube of T. At T = empty this is the parity of the number
      of satisfying assignments of C — the DEFINING oplus-P-complete
      problem (oplus-SAT). So even ONE entry of the matrix is oplus-P-hard
      to compute from the circuit presentation; the entries of (S) are
      oplus-P predicates.
    - The natural witness fails: the rows are vectors of length 2^{|B|}
      whose coordinates are oplus-P-hard values; checking independence of
      r implicit rows (no nonzero combination vanishes) needs
      exponentially many coordinate checks. The r-minor witness (rank >= r
      iff some r x r minor has det = 1 over F2) has a poly-size
      SPECIFICATION (r row/column indices), and its determinant is an
      oplus-P predicate (parity over r! permutations of poly-computable
      products) — so (S) sits in the existential closure of oplus-P
      ("NP witness, oplus-P verifier"), NOT known in NP; and for the
      certification thresholds (r = 2^{R - corr}, exponential in the
      description) even the minor specification is exponential. No
      poly-size NP witness is known for (S) by any route.
    - THE SUBCUBE RESTRICTION IS VACUOUS: every ANF monomial of EVERY
      Boolean function is the indicator of a subcube (a multilinear
      monomial x_T is 1 exactly on the up-set subcube of T; conjunctions
      of literals are subcubes likewise). "Each column supported on a
      subcube" holds in BOTH presentations and excludes nothing. What
      separates the classes is the PRESENTATION (explicit list vs
      generator), not the support structure. The literature agrees with
      the direction: under succinct representations, poly-time-decidable
      properties jump the ladder (Papadimitriou–Yannakakis 1986:
      connectivity/bipartiteness/acyclicity of succinct graphs are
      PSPACE-complete; NP-complete properties become NEXPTIME-complete),
      and no literature source claims succinct rank lands in NP.

  CAUTION BANKED (discipline, given the record's self-caught-error
  history): do NOT anchor any oplus-P hardness on parity-of-perfect-
  matchings gadgets — the parity of the number of perfect matchings in a
  bipartite graph equals the determinant mod 2 and is IN P (confirmed
  this pass). All oplus-P anchoring in this report is on oplus-SAT
  directly (definitional).

## 3. THE CLASSIFICATION (the deliverable, stated precisely)

### 3.1 The class table

  Formulation                    Input                     Class
  (E-fixed)  rank at a fixed cut       explicit ANF list    P
  (E-cut)    comm_rank form (exists    explicit ANF list    NP (cut-witness);
              balanced cut)                                 in P unknown, no claim
  (F)        family side               (k, ell, R)          P (closed form +
                                                              Stirling precision lemma)
  (S)        succinct (circuit)        circuit + r          in the existential closure
                                                               of oplus-P; oplus-P-hard
                                                               entries; NOT known in NP

### 3.2 The verdict

THE CERTIFICATION TASK, IN THE RECORD'S OWN CALIBRATED SEMANTICS, IS AN
NP DECISION TASK (indeed P at any fixed cut, and P on the family). The
named open — "whether the subcube-structured restriction lands in NP
decision" — resolves as ILL-POSED AS POSED: the subcube structure is not
the active ingredient (it is vacuous, §2.5); the active ingredient is the
PRESENTATION. The record's calibrated semantics and the family closed
form already use the explicit/family presentations, so node 3's
requirement is not merely satisfiable — it is ALREADY MET by the
formulation Run 866 banked. The oplus-P regime is reached only by the
succinct (circuit) presentation, which the instrument never needs:
  - the (iv) upper bound for arbitrary circuits is certified structurally
    (|ANF(C)| <= 2^g, §2.4) without any ANF computation;
  - the lower-bound direction is certified on the TARGET (closed form on
    the family; explicit-ANF certificates, which are NP objects, in
    general).

### 3.3 Does the refuted-link caution block this formulation? NO.

The record's refuted link says: a lower bound against an oplus-P-defined
object does not transfer to P != NP (P=NP does not collapse #P). Under
(E)/(F) the instrument's statements — "mu_C(f) >= R", "mu_C(f_C) <=
size(C)" — are NP-verifiable / P-computable statements about Boolean
functions, the world in which the record's VALID direction lives (NP not
in P/poly is what yields P != NP; TETHER record lines 223-241). The
caution blocks exactly the (S) formulation — and (S) is not used. The
blockage-3 crossing ("change the TARGET to an NP decision problem") is
unobstructed at the class level: mu_C is defined on ALL of B_n via the
ANF, so it applies to the indicator of any NP language; the landing must
still EXHIBIT the target and its certificate form (that is landing work,
not node-3 work — §3.4).

### 3.4 What node 3 does NOT settle (named, so the landing cannot overclaim)

  (a) Whether (E-cut) is in P: unknown; likely NP-hard (min-rank
      analogies); NO CLAIM. Node 3 needs only NP membership.
  (b) Hardness of (E-cut) on the eventual NP target instances: open;
      the landing's business.
  (c) The lower-bound certificate for a NON-family target (an
      NP-complete decision function's indicator): the node-3
      classification guarantees the certificate FORM (explicit ANF list +
      cut) is poly-verifiable; it does not produce the certificate.
  (d) The wire-model normalization (record open item 3) and the
      balance-closure lemma (record open item 4): untouched by node 3.

## 4. THE CONSEQUENCE

NODE 3 CLOSES AT THE GATE. The measure route's landing requirement — the
survivor's certification task must be an NP decision task, not an
oplus-P one — is met by the formulation Run 866 already banked: P on the
family (closed form), P at a fixed cut on an explicit ANF (Gaussian
elimination on the <= M x <= M collapse), NP for the comm_rank form
(cut-witness), and the (iv) check for arbitrary circuits is P via the
structural |ANF| <= 2^g lemma. The oplus-P world is presentation-
conditional and unused. The landing path OPENS: the Lean certification of
mu_C's certification-task membership is now a matter of formalizing the
explicit-presentation semantics and three small lemmas — not of resolving
an open complexity question.

## 5. THE RECOMMENDATION (the landing path's next concrete steps)

  R1. PIN THE PRESENTATION IN THE RECORD (the one-line fix): state node 3
      as RESOLVED-BY-FORMULATION with the §3.1 class table, and record
      that mu_C's certification task is DEFINED on the explicit-ANF /
      family-wire-description presentations (the harness's own object).
  R2. BANK THE THREE SMALL LEMMAS the Lean landing needs (all provable,
      none builds):
      (L1) the collapse lemma: rank_F2 of the grid across cut A equals
           the rank of its restriction to occurring A-parts/B-parts
           (<= M x <= M) — one line, formal-friendly;
      (L2) the Stirling precision lemma: log2(ell*C(L, L/2)) +
           ell*sqrt(kL) vs R is decidable in poly(k, ell) time with an
           explicit error bound (exact for small L; Stirling + rational
           interval arithmetic for large L);
      (L3) the structural lemma |ANF(C)| <= 2^g (induction on gates, §2.4)
           — certifies the log-rank half of (iv) without any ANF
           computation.
  R3. ORDER THE LEAN LANDING: define mu_C on the pinned presentation;
      certify the family lower bound via the closed form (P side); certify
      (iv) via L3 + the ratified gates+inputs convention; leave (E-cut)'s
      P-vs-NP-hard status OPEN as a filter (no claim, per the filters).
  R4. KEEP THE SUCCINCT PRESENTATION OUT OF THE INSTRUMENT, FORMALLY:
      any future statement of the form "mu_C(f_C) >= R for f_C given by a
      circuit" must be rejected as ill-typed (it is the (S) task, the
      oplus-P regime, the exact shape the refuted link fences off).
  R5. THE UNCHANGED PREREQUISITES: record items 1-4 of
      watson_measure_node2.md §7 (recipe pinning, (iv) convention, the
      (iv)-for-arbitrary-circuits wire-model normalization — now
      unblocked on the ANF side by L3 —, and the balance-closure lemma)
      remain the landing's blocking work; node 3's closure removes the
      class-membership blocker only.

## 6. SEARCH LOG (the web pass)

  1. "succinct matrix rank complexity class finite field circuit input" —
     Forbes–Shastri succinct hitting sets (rank-based lower-bound
     barriers); Sherstov 2024 (communication complexity of approximating
     rank); Casacuberta 2022 (sparse finite-field rank).
  2. "oplusP complete parity of satisfying assignments mod 2" —
     Completeness for Parity Problems (counting mod 2 oplus-P-complete,
     mod 7 in P) — canonical anchor.
  3. "Papadimitriou Yannakakis succinct representation graphs PSPACE" —
     the 1986 Information and Control paper: succinct graphs, P-complete
     -> PSPACE-complete (connectivity/bipartiteness/acyclicity),
     NP-complete -> NEXPTIME-complete.
  4. "deciding rank of matrix entries given by boolean circuit GF(2)
     complexity PSPACE" — Allender–Beals–Ogihara (rank/linear systems
     characterized for explicit matrices); Mahajan–Sarma (rank and
     rigidity: over any field rank in NC [Mul87]; singularity over F_p
     complete for Mod_pL [BDHM92]; min-rank/rigidity NP-hard over F2).
  5. "min-rank NP-hard over F2 Peeters" — Peeters 1996 (Combinatorica);
     Chawin–Linial 2023 (NP-hard to approximate minrank/orthogonality
     dimension over any finite field).
  6. "parity of number of perfect matchings bipartite determinant mod 2
     polynomial time" — CONFIRMED in P (the trap check; §2.5 caution).
  7. "succinct matrix determinant rank oplus PSPACE circuit" — no direct
     succinct-rank class citation found; the (S) classification in §2.5
     is DERIVED HERE (minor-witness + oplus-SAT entries) and flagged as
     such; the Papadimitriou–Yannakakis ladder supports its direction.

## 7. LINEAGE

Read: TETHER_VPVNP_TRANSFER_RECORD.md (lines 1-310), watson_measure_node2.md
(full), scripts/measure_node2_harness.py (full). Derived this pass: the
exact entry semantics (grid = ANF-support indicator; entries = up-set
parities of f), the <= M x <= M collapse, the cut-witness NP membership of
(E-cut), the |ANF| <= 2^g structural lemma, the (S)-regime analysis
(oplus-SAT entries; minor-witness in the existential closure of oplus-P;
witness failure for exponential thresholds), and the subcube-vacuity
observation. NO BUILDS. NO P VS NP CLAIM. The filters remain filters.
The succinct presentation stays out of the instrument. Circle.
