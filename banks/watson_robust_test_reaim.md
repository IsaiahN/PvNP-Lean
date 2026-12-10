# WATSON ROBUST-TEST RE-AIM: THE SIBLING'S PROPOSITIONS 5.9/5.10 CONSTRUCTION ON THE RECORD'S OBJECTS

Mode: grounded. One loop, one question (fired per Run 1112's priced next loop: whether
the sibling's robust-test construction is itself a record-side instrument when aimed at
the record's OWN objects, the carriers and their mask hypergraphs, rather than at an
encoding). Date: 2026-12-10. Method: read-class at source plus ONE light compute pass
(scripts/robust_test_reaim.py, minutes; log Temp/opencode/robust_test_reaim_compute.log;
out robust_test_reaim_out.json). No em-dashes. Banked to watson_robust_test_reaim.md and
robust_test_reaim_out.json only; scripts/robust_test_reaim.py is new; TETHER_VPVNP_
TRANSFER_RECORD.md NOT written; no existing watson_*/posts file edited.

## QUESTION (single)

Run 1112's recommendation: "whether the sibling's robust-test construction (a full-
degree, k-robust Boolean test on r bits, their Propositions 5.9/5.10) is itself a
record-side instrument when aimed at the record's OWN objects (the corridor's carriers
and their difference-structure hypergraphs) rather than at an encoding. That is where
their machinery and the record's tau/nu instruments could actually touch, and nothing in
this run settles it." **Does the sibling's robust-test CONSTRUCTION (not the encoding-
bound embedding that failed the inward probe) transfer to the record's carriers and
hypergraphs, and what bound does it yield on the record's rows at the banked widths?**

Cost if wrong: one source read plus one light compute (minutes). Undoable: yes, every
row is a resolved row either way. Reversed by: a checker control failing (the controls
run first and stop the pass), a prune-lemma refutation at the n = 8 empirical check, a
byte error in any consumed row, or a re-aimed bound landing at or above a ladder CERT
row (the pre-registered meet flag).

## SEARCHED FIRST (A3)

The record's closure, searched: watson_sibling_read.md (Run 1112: the technique quoted
at source, the inward probe's NO-MEET verdict, the structural cause, the priced next
loop this run fires); sibling_probe_out.json + scripts/sibling_probe.py (the machinery
reused: the banked encoding head exec'd verbatim, the census and deg2 asserts, the
certificate-status discipline); watson_pt8_techniques.md (PT-8: the ladder rows, the
deg2 row K3, the two-currency conversion, the classical-technique verdicts); the rank-
split precedent (PT-8's K4 n = 13 increment, RETRACTED two runs later, the ladder's own
floor 17 standing: the floor rule below); CANDIDATES.md (no candidate row consumes
this); the banked encoding (run177_toy_witness.py, exec'd verbatim again this run; the
census assert held at every width). The sibling's own text: Section 5, 5.1, 6, 7 and 8
of arXiv 2611.30887v1 fetched and read at source this run (the Run 1112 fetch covered
the whole paper; this run re-quoted the construction sections verbatim). Nothing in the
record's closure holds the robust-test construction instantiated on the record's
objects: the question is live, not refuted (Fig 8 :39).

---

## PART 1: THE CONSTRUCTION AT SOURCE (all quotes verbatim from arXiv 2611.30887v1, Section 5 / 5.1 / 8)

### 1a. What the tests are FOR (the paper's own statement, Introduction, Proof strategy)

> "We choose Boolean tests with two properties that support the gate count. Whenever
> sufficiently many bits remain free, the four assignments to any pair of them give
> four distinct functions of the other free bits, allowing gate elimination to continue
> as more inputs are fixed. The tests also have full algebraic degree, the largest
> possible degree for their number of inputs, which forces additional nonlinear gates.
> We obtain these tests by a counting argument and a weighted modular construction
> (Section 5)."

### 1b. The robustness property and its threshold (Definition 5.7, with Definition 5.6's (S4))

> "(S4): for any two distinct bits, the four cofactors obtained by fixing them are
> pairwise distinct." (Definition 5.6)

> "For integers 3<=k<=r, a block on r inputs is k-robust if every restriction leaving
> at least k inputs satisfies (S4). This is strong two-dependence in the terminology of
> Lachish and Raz [9, Definitions 3.1-3.2]. It suffices to check restrictions leaving
> exactly k inputs, because equality of two cofactors persists under every common
> further restriction." (Definition 5.7)

### 1c. THE CONSTRUCTION ITSELF (Proposition 5.9, the counting arm)

> "Let r>=k+2 and k>=3. If 2^(k-2) > log2(6r(r-1)) + r log2 3, there is a k-robust
> function on r inputs of full F2-degree r." (Proposition 5.9)

Its proof, quoted in part (the mechanism):

> "Choose g uniformly from all truth tables on r bits. ... There are at most 3^r
> restrictions, since each bit is free, fixed to zero, or fixed to one, and at most
> (r choose 2) selected pairs for each restriction. The union bound therefore gives
> failure probability at most 3^r . 3r(r-1) . 2^(-2^(k-2)) < 1/2."
> "Exactly half the truth tables have an odd number of ones: toggling any one entry
> pairs odd and even tables. By Lemma 5.2, full degree thus has probability 1/2."

And the degree test it consumes (Lemma 5.2):

> "For r>=1, an r-variable function has full degree exactly when it has an odd number
> of accepting assignments."

### 1d. THE CONSTRUCTION ITSELF (Proposition 5.10, the weighted modular arm)

> "Let r>=4 and let p be the least prime greater than 2r. Let m_p be the least
> nonnegative integer satisfying 1 + m_p(m_p+1)/2 >= p. Put k = m_p + 2 <= ceil(8r
> under a square root) + 2. For r>=k+2 and every residue t modulo p, the function
> g_{r,t}(a_1,...,a_r) = [sum_{i=1}^{r} i a_i == t (mod p)] is k-robust. For at least
> one residue t, it has full degree r." (Proposition 5.10)

Its proof's load-bearing imports, quoted:

> "Balandraud's subset-sum theorem states that, for an odd prime p and such a set H,
> |Sum(H)| >= min{p, 1 + |H|(|H|+1)/2}." (step 2, robustness: all four target residues
> attained)
> "Bertrand's postulate gives a prime strictly between 2r and 4r." (step 3, the
> threshold bound)

### 1e. WHAT THE CONSTRUCTION FEEDS (Theorem 8.1, the consumption)

> "Let G be a read-once composition whose B disjoint blocks are restrictions of
> k-robust functions. Every block retains at least k+2 free inputs. Write L for their
> total number ... Every normalized circuit computing G satisfies Psi_2(C) >= 14(L -
> (k+1)B). If all the blocks have full degree, their composition satisfies C_{B_2}(G)
> >= ceil((17L - 14(k+1)B - 3)/7)." (Theorem 8.1)

The composition-to-conditions bridge (Lemma 5.8) and the degree additivity (Prop
5.5), quoted:

> "Suppose every leaf of a read-once composition is a restriction of a k-robust block.
> If every leaf retains at least k+2 bits, the composition has (E1), (E2) and (S4).
> If every leaf retains at least k+1 bits, the composition still has (E1)." (Lemma 5.8)

> "A composition of functions of degrees d_1,...,d_B >= 1 on disjoint inputs has degree
> d_1 + ... + d_B. In particular, a composition of full-degree blocks on L inputs has
> degree L. Every circuit for that composition has at least L-1 nonlinear gates."
> (Proposition 5.5)

---

## PART 2: THE ABSTRACT FORM, SEPARATED FROM THE ENCODING INSTANTIATION (stated BEFORE any compute)

**The construction is ENCODING-FREE.** Propositions 5.9 and 5.10 are existence lemmas
about a SINGLE Boolean function on r bits: there is a function that is k-robust
(Definition 5.7) and full F2-degree (Lemma 5.2's parity test). Neither statement
mentions an encoding, a clause, an identifier field, or F_w. Prop 5.9's proof consumes
only the count of restrictions (3^r) and the parity split of truth tables; Prop 5.10's
proof consumes only modular arithmetic (Balandraud's subset-sum theorem, Bertrand's
postulate) and the parity recurrence of step 4. The Run 1112 lesson is thereby dodged
BY THE CONSTRUCTION ITSELF, not by luck: the embedding (Lemma 3.1) was the encoding-
bound piece; the tests' existence is not.

**What is NOT encoding-free is the CONSUMPTION.** Theorem 8.1's hypothesis is about the
OBJECT the tests are assembled into: G must be a read-once AND/OR composition whose B
disjoint blocks are restrictions of k-robust functions, each block retaining at least
k+2 free inputs (Lemma 5.8 then certifies (E1)/(E2)/(S4) for the composition, which is
what the elimination arm's Lemma 7.1 consumes). On the sibling's side, the composition
is SUPPLIED by the embedding: the free identifier fields feed separate copies of g
(Lemma 3.1's displayed G = AND over M clauses of OR over three test copies). On the
record's side there is no embedding (Run 1112 Part 4b: the prefix-free padded encoding
has no literal fields, no identifier blocks, no clause-by-clause forcing move). So the
record's object itself must supply a restriction whose cofactor factors as a read-once
AND/OR composition of disjoint robust full-degree blocks. That is an object-side
factorization question, and it is what the probe tests, in the B=1 case: a cofactor of
SAT_n that is ITSELF a k-robust full-degree block (B=1 is the composition with one
leaf; it is also the bound-optimal case, since Theorem 8.1's penalty 14(k+1)B grows
with B).

**The honest instantiation, declared before the numbers (Fig 10 :45-46):**
- The test search runs at k = 3, the minimal threshold of Definition 5.7, which gives
  the BEST Theorem 8.1 bound (the penalty 14(k+1)B grows with k). A candidate that is
  3-robust is k-robust for every k <= 3; candidates robust only at larger k are not
  searched (a convention, declared; a bigger-k-only find would yield a WORSE bound
  anyway).
- The bound consumed is Theorem 8.1's second inequality at B = 1, k = 3, with the
  record-side transfer: Lemma 4.5 gives one removed gate per fixed bit that was
  ESSENTIAL at full width (the sibling's Lemma 3.2 guarantees all their bits
  essential; the record's padding means only e_fixed of the n-L fixed bits are), and
  Lemma 4.6's shape then gives |C(SAT_n)| >= e_fixed + C_{B_2}(G) >= e_fixed +
  ceil((17L - 59)/7), converted to minDNF >= (bound + 1)/n by the banked two-currency
  conversion (an s-term DNF is a B_2 circuit of at most s*n - 1 gates; PT-8 Loop 3 and
  Run 1112 arm D/E, kept unchanged).
- The B >= 2 record-side factorization search (a tree search over read-once
  decompositions of SAT_n cofactors) is priced and NOT fired (Fig 8 :40-43). What IS
  fired is the hypergraph arm below: the record's own mask blocks are conjunctions,
  and conjunctions are provably never (S4), so every mask-block composition fails
  Theorem 8.1's hypothesis at every block. Verified instances banked in Part 4.

---

## THE RUN LEDGER (the wave-law discipline, banked with the rows)

Five guard-caught crashes, no error twice, then two named bounded re-runs after the
mid-run status check; every crash produced no numbers:

1. CRASH: `FileNotFoundError` on the decode-root encoding path (the file moved into the
   bank tree since Run 1112). Fix: repointed to the bank copy, byte-identical across all
   three surviving copies (MD5 A15C9A0055318B9122172C456187EFC2).
2. CRASH: `AssertionError: s4 self-test: parity must pass S4 on 3 bits`. The ground
   refused my hand expectation: parity's four cofactors on any pair are {x, not-x, x,
   not-x}. Fix: the self-test replaced by an exhaustive S4 ground-truth scan (finding
   banked in Part 3a). This is the A5 guard working: nothing scores itself.
3. CRASH: `ValueError: cannot reshape array of size 16 into shape (1,2,32768)`. My bug:
   `s4(pos, len(pos))` passed the array length 16, not the width 4. Fixed.
4. CRASH: `AssertionError: 9` at `assert k_ctrl == 8`. My hand arithmetic; the paper's
   formula gives m_p = 7 at p = 23, so k = 9. Fixed to assert the formula, not my value.
5. CRASH: `AssertionError: PRUNE LEMMA REFUTED at n=8`. NOT a lemma refutation: a
   rewrite had dropped the visited-memo from the UNPRUNED reference search, which then
   exploded over ordered fix-paths (500037 nodes at n=8 where 3^8 = 6561 restrictions
   exist) and hit its own cap. Fix: int-keyed memo restored to both searches; the check
   then passed (unpruned 5281 nodes, candidate sets identical).
6. Deliberate re-run (chunked, after the status check): chunk A = widths 6..9 + the
   n=8 prune check; chunk B = widths 10..14; and a tier-1 pre-filter added to the
   robustness checker (a robust block must pass S4 at every single-bit restriction;
   necessary, cheap with early exit), making the stage-2 verification complete at
   n = 13 within the caps.
7. Deliberate re-run: ROBUST_CHECK_CAP raised 150 -> 100000 (the tier-1 filter makes
   the checks cheap; the width time cap governs), giving full verification coverage at
   n = 10..14.

Total landed compute: chunk A 1.2 s + chunk B 201.0 s (about 3.4 minutes). No Lean
builds. Unique logs robust_test_reaim_chunkA.log and robust_test_reaim_chunkB.log.

---

## PART 3: THE PROBE (per-width results; all bounds FORMULA/DNF-SIZE on SAT_n only)

### 3a. The construction-side findings (before the record's rows)

- **S4 is impossible at r = 3.** Exhaustive scan: 0 of the 256 three-bit functions pass
  S4 (each pair's four cofactors would have to be exactly {0, 1, x, not-x}; the cell
  argument shows two of the four cofactor patterns always collide). The minimal S4
  width found is r = 4, and S4 functions are rare even there: 3 found of 65536 scanned
  (scan capped at 3). Consistent with the consumption's own k + 2 >= 5 requirement.
- **Robustness is strictly stronger than essentiality.** Parity on 3 bits is
  all-essential yet fails S4 (the first caught ground of this run); a minterm is
  full-degree yet fails S4 (Control 3); the OR of two disjoint minterm blocks on 6
  bits is ALL-ESSENTIAL yet fails S4 (Part 4). No all-essential or full-degree
  condition substitutes for robustness.
- **The checker is grounded at source.** Control 1: the paper's own Prop 5.10 product
  g_{10,t} (p = 23, k = m_p + 2 = 9, full-degree residue t = 0 by Lemma 5.2's parity
  test) passes the checker's robustness verification. Control 2: a random 10-bit table
  (fixed seed 0) is k-robust full-degree at draw 2, Prop 5.9's shape. Control 3: the
  minterm fails. A control failure would have stopped the pass before any record
  number was read; all three passed at every run.

### 3b. THE COMPUTED TABLE (chunk A: n = 6..9 complete; chunk B: n = 10..13 complete, n = 14 capped)

Funnel stages per width: all-essential cofactors (the only possible robust candidates,
since S4 implies every bit essential) -> + full degree (odd ones, Lemma 5.2) ->
+ S4 at the cofactor's own width -> fully robustness-verified (tier 1: S4 at every
single-bit restriction; tier 2: S4 at every exactly-3 restriction, the paper's own
sufficiency note). "Checked" = robustness-verified count.

| n | ladder row (status) | ess at full width | visited nodes (status) | all-essential | +full degree | +S4 own width | checked | ROBUST | best-case gates | best-case minDNF | meet (best case) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 6 | 2 (CERT) | 3 of 6 | 95 (COMPLETE) | 72 | 8 | 0 | 0 | **0** | 7 | 1.33 | no |
| 7 | 3 (CERT) | 6 of 7 | 957 (COMPLETE) | 388 | 96 | 0 | 0 | **0** | 9 | 1.43 | no |
| 8 | 6 (CERT) | 8 of 8 | 4881 (COMPLETE) | 1426 | 553 | 0 | 0 | **0** | 11 | 1.50 | no |
| 9 | 10 (CERT) | 9 of 9 | 14565 (COMPLETE) | 4120 | 1866 | 1 | 1 | **0** | 14 | 1.67 | no |
| 10 | 13 (CERT) | 10 of 10 | 42348 (COMPLETE) | 11480 | 5502 | 25 | 25 | **0** | 16 | 1.70 | no |
| 11 | 21 (CERT) | 11 of 11 | 126127 (COMPLETE) | 31686 | 17680 | 95 | 95 | **0** | 19 | 1.82 | no |
| 12 | >= 28 (FLOOR) | 12 of 12 | 372604 (COMPLETE) | 91177 | 53599 | 333 | 333 | **0** | 21 | 1.83 | no |
| 13 | >= 17 (FLOOR) | 13 of 13 | 1134165 (COMPLETE) | 273597 | 168526 | 1529 | 1529 | **0** | 24 | 1.92 | no |
| 14 | >= 33 (FLOOR) | 14 of 14 | 1782145 (INCOMPLETE, capped) | 498036 | 296522 | 6388 | 6388 | **0** | 26 | 1.93 | no |

- The "best-case" column is the PRE-REGISTERED arithmetic ceiling (assumes a 3-robust
  full-degree cofactor existed at FULL width, L = n, e_fixed = 0):
  minDNF >= (ceil((17n - 59)/7) + 1)/n. It meets NOTHING: 1.33 to 1.93 terms against
  ladder rows 2 to 33 at every tested width. The re-aimed bound from an actual found
  candidate never fired: there is no candidate anywhere (best_candidate_bound = none
  at every width).
- The prune check (n = 8): pruned and unpruned candidate sets IDENTICAL (unpruned
  visited 5281 of the 6561 restrictions; the lossless-prune lemma stands, empirically
  validated).
- Certificate status discipline honoured: n = 6..13 are COMPLETE searches (n = 10..13
  with FULL verification coverage: every stage-2 passer checked, 25/25, 95/95, 333/333,
  1529/1529); n = 14 is INCOMPLETE (time-capped at 110 s, 1782145 nodes visited under
  the lossless prune, all 6388 stage-2 passers REACHED were verified non-robust; the
  unreached region is named, not claimed).
- The funnel's shape is the structural cause, visible per width: all-essential
  full-degree cofactors are PLENTIFUL in the record's restriction space (hundreds of
  thousands at n = 13), a thin layer passes S4 at its own width (growing: 0, 0, 0, 1,
  25, 95, 333, 1529, 6388), and the robustness ladder (tier 1 then tier 2) kills 100
  percent of every one verified. Run 1112's padding-slack diagnosis is thereby
  sharpened: it is not that the record's object lacks essential or full-degree
  restrictions (it has them in bulk); it lacks ROBUST ones, at every complete width.

### 3c. THE MEET CHECK

Pre-registered criterion: the re-aimed minDNF lower bound >= the banked ladder row at
that width (CERT 2/3/6/10/13/21 at 6..11; FLOORS >= 28/17/33 at 12/13/14).
**NO MEET at any width, in any arm, including the arithmetic best case.** A fortiori:
the re-aimed bound has no instantiation at all at n = 6..13 (complete searches, zero
carriers) and none reached at n = 14. The floors are untouched: every best-case number
lands BELOW its floor row (1.83 < 28, 1.92 < 17, 1.93 < 33), so the PT-8/Run-1096 floor
rule (a landing above a floor is not an amendment; the retracted rank increment is the
precedent) never even triggers this run.

---

## PART 4: THE HYPERGRAPH ARM (the record's mask blocks)

The record's mask hypergraphs (the FIND-NU prime mask families as monotone CNF
clauses, the gap-1/gap-2 carrier components, the K3 floor) present blocks that are
CONJUNCTIONS over pinned positions: a realized mask's indicator is a subcube
conjunction. Theorem 8.1's hypothesis needs each block to be a restriction of a
k-robust function (Definition 5.7). **A conjunction on any variable set V with support
S is NEVER (S4)**: fixing any support bit to 0 makes it constant 0, so cofactors of
any pair collide (verified instances, not just argued):

- minterm on its own 3-bit support: not-robust (Control 3), despite full degree;
- conjunction on support {0,1} with one extra free bit: not-robust (and the extra bit
  inessential, as expected);
- the OR of two disjoint minterm blocks on 6 bits (exactly the PACKING FORM: nu
  disjoint realized masks composed as a read-once OR over disjoint mask blocks):
  not-robust, AND all-essential. The packing form's failure is the robustness
  property itself, not inessentiality.

**Two independent failures, banked separately:** (1) the composition is an object of
the corridor's hypergraph layer, not a restriction of SAT_n: the Lemma 4.6 transfer
has no record-side embedding to ride (Run 1112 Part 4b, unchanged); (2) even where a
read-once composition over record blocks exists formally, every block is a
conjunction and so fails Theorem 8.1's block hypothesis at every block. The tau/nu
packing quantities are NOT touched by this (the probe consumes the blocks' S4
property, never the packing numbers).

---

## PART 5: THE ADJUDICATION (branch (b): NO MEET, the honest close, Run 1112's verdict SHARPENED)

The pre-registered predictions: (1) no meet at any width, on arithmetic; (2) robust
full-degree cofactors rare or absent record-side. **Both confirmed; the second
stronger than predicted (absent, not rare, at every complete width).**

The sharpened verdict, in three sentences:

1. **The construction is encoding-free and its product exists.** Propositions 5.9/5.10
   are existence lemmas about a single r-bit function; the controls certify the
   checker against the paper's own products; nothing encoding-bound remains in the
   construction itself.
2. **The record's object carries no instantiation of the product.** At every COMPLETE
   width (n = 6..13, lossless prune, empirically validated) the record's restriction
   space contains ZERO k-robust full-degree cofactors (k = 3, the bound-optimal
   threshold); at the capped width (n = 14) none was reached. The record's own
   hypergraph blocks are conjunctions, structurally never robust. The composition
   supply that the embedding performs on the sibling's side has no record-side
   counterpart, in either the B = 1 or the packing form.
3. **The consumption's arithmetic caps any hypothetical yield below every row.** Even
   if a full-width robust full-degree cofactor existed, the re-aimed bound is
   (ceil((17n-59)/7)+1)/n = 1.33..1.93 DNF terms at n = 6..14, against ladder rows
   2..33. The ceiling is the 17/7-per-free-bit arithmetic through the /n conversion
   (Run 1112 Part 3b's four-decade linear-ceiling argument), now verified at the
   construction level: no parameter choice of the construction changes it.

**So the corrected scope line for the record's novelty map, replacing the
corresponding clause of Run 1112's Part 5 delta (3):** the sibling's technique chain
is encoding-bound END TO END: the construction is encoding-free but has no record-side
carrier (banked absent at every complete width, one width capped), the composition
supply is encoding-side only, and the consumption's arithmetic is capped below the
record's rows regardless. The record's instruments (the LP-dual rungs, the verified
covers, the tau/nu hypergraph instruments) and the sibling's construction do not
touch, at these widths, on the record's objects.

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

- Not known: whether the UNREACHED region of SAT_14's restriction space (the search
  was time-capped at 110 s after 1782145 nodes under the lossless prune) contains a
  3-robust full-degree cofactor. Everything REACHED was verified non-robust (all 6388
  stage-2 passers). A capped search is INCOMPLETE, never a proof of absence (Fig 8
  :39); a completion pass is priced (more wall budget, same machinery).
- Not known: whether SAT_n admits a B >= 2 read-once AND/OR factorization over
  disjoint robust full-degree blocks (a tree search over factorizations, priced and
  NOT fired). The conjunction-block result closes the record's NATURAL factorizations
  (the decode's clause structure, the packing form); a non-natural factorization is
  not ruled out by this pass. Note the arithmetic ceiling caps ANY such find below
  every ladder row at these widths, so the edge sharpens absence only.
- Not known: candidates robust only at k > 3 (not searched; they would yield strictly
  worse Theorem 8.1 bounds, since the penalty 14(k+1)B grows with k).
- Not known: whether the FIND-NU prime families, read in a coordinate system other
  than conjunctions-over-pinned-positions, could carry robust blocks. The banked claim
  is scoped to conjunction-presented blocks (which realized masks are).
- Closure searched: the record's banked files named under SEARCHED FIRST; the
  construction sections of arXiv 2611.30887v1 re-quoted at source this run (Sections
  5, 5.1, 8); nothing in the record's closure held the construction instantiated on
  the record's objects before this pass.

## RECOMMENDATION

1. Bank the verdict: the robust-test re-aim is CLOSED at this cost line on the
   record's objects (branch (b), sharpened). The construction's abstract form is
   encoding-free; its product has no record-side carrier at any complete width; the
   consumption arithmetic caps any yield below every row.
2. Route the sharpened sentence (Part 5) into the record's scope line for delta (3)
   of Run 1112's Part 5: the construction arm was fired at the record's objects and
   banked absent (complete at n = 6..13, capped at n = 14).
3. Do NOT fire the two priced edges as the next loop (the B >= 2 factorization search;
   the n = 14 completion): the arithmetic best-case column caps both below the n = 6
   CERT row at these widths, so neither can meet; they only sharpen absence. The
   record's own ladder campaign (Run 1066's recommendation) remains the binding route.
4. The floor rows stand untouched; no floor-grade row arose (every landing was below
   every floor, so the PT-8/Run-1096 floor rule never triggered).

---

## THE FULL CENSUS (all fifteen referenced; each quoted verbatim and applied, or marked silent)

| Figure | Governing line (verbatim) | Application here |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The three objects (the construction, the SAT_n restriction space, the mask hypergraphs) are separate slots; no aggregate "transfer score" is computed anywhere. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | The one number this probe might have averaged (a robust-cofactor rate across widths) was never computed; per-width, per-instance verdicts only. |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The cheapest decisive checks were aimed where the cost sat: the construction's own text at source (primary), the checker's three controls against the paper's own products, and the banked ladder rows as the meet grounds. |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | The probe enters from Run 1112's residual (the priced next loop) rather than re-optimizing the failed embedding; no link below inherits an unverified premise. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crosses from the sibling is the METHOD row (the construction's abstract form and its consumption arithmetic), never its 17/7 bound as a receipt for the record's object. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The gates-to-terms conversion's factor-n loss is stated as the transform's honest gap (the /n in every bound), not patched. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | The pass's guards (the three controls, the census and deg2 asserts, the n = 8 prune check) were the support/reach/novelty product; a control failure would have stopped the pass before any record number was read. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | The pre-registration (script header, committed before the run) bound the meet criterion, the widths, the stop rule, and BOTH predictions before any number was read; the direction was refusable and the run's verdict is stated against it (C2 checked). |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | The construction's transfer question is the INWARD track (the instrument extended onto the record's object); Run 1112 Part 3 remains the OUTWARD verdict (the sibling's own bound lives on the sibling's object); never read against each other. |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The construction already returns something (the paper's own Prop 5.9/5.10 products, certified by the controls); the probe extends exactly that instrument, not a description of one. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This loop's room differs from Run 1112's (the construction, not the embedding; the record's objects, not an encoding) and matches the residual Run 1112 surfaced verbatim. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | Every absence finding is scoped: complete searches at complete widths, capped searches declared INCOMPLETE with their coverage; the B >= 2 factorization search is priced and unfired, not claimed impossible. |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The B >= 2 tree search and the k > 3 sweep are unreachable-at-this-budget (priced, unfired); the conjunction-block failure is a structural fact, not a budget limit; the two are banked separately. |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Part 2 is the lookup (the construction's abstract form located at source); Part 3/4 are the elimination run after arrival (the checker and the search, cell by cell). |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The checker's grounds are external to it: the controls are the PAPER'S OWN products (Prop 5.10's g_{10,t}, Prop 5.9's random-table shape) and a minterm counterexample; a control failure would have refused every number this pass produced. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The declared conventions: k = 3 (the bound-optimal threshold), the B = 1 scope, the e_fixed transfer reading, the deterministic DFS order, the caps. Named where used; none decides a verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated: the construction sections at source, Run 1112's read, PT-8's rows, the banked encoding, the FIND-NU prime-family format; no blended super-method was composed from the sibling's tests and the record's instruments. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The probe proves the CONSTRUCTION's wiring on the record's toy objects; it claims nothing about SAT at scale or any circuit class. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Every quote carries arXiv id, section and proposition number; every row carries its certificate status and reverser. The bonds travel with the claims. |
| Fig 12 | :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Gates (Theorem 8.1's currency) and DNF terms (the ladder's) are converted by the declared factor and never summed into one figure; the construction's existence (bits) and the search's cost (actions) likewise held apart. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The construction was imported (the one legitimate wall-moving operator here, from a live external frame, debited: Part 2 states exactly what it yields and what it cannot reach on the record's objects). |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The adjudication states the transfer's verdict with its scope, not as a silence: which pieces moved, which failed, and at which widths the search was complete. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The construction failing to meet the ladder is a claim about THIS instantiation (B=1, k=3, the tested widths); a B >= 2 factorization landing is a claim not yet made, not a missing method. |
| Symbols | :53 "|phi| ... How much it costs to state phi, under a declared code." | Part 5 states each consequence's price in the record's declared currency (which rows re-price, which do not). |

No figure line was strained to fit.

NO P=NP OR P!=NP CLAIM ANYWHERE IN THIS DOCUMENT. NO CIRCUIT-CLASS CLAIM. The filters
remain filters. Circle.
