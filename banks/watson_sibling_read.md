# WATSON SIBLING READ: arXiv 2611.30887 AT SOURCE, THE DELTA MAP, AND THE INWARD PROBE

Mode: grounded. One loop, one question (the sibling read fired per Run 1107's
recommendation). Date: 2026-12-10. Method: read-class plus at most one light compute
(the inward probe, 37.7 s wall clock, pre-registered before it ran). No em dashes.
Banked to watson_sibling_read.md and sibling_probe_out.json only; scripts/sibling_probe.py
is new; TETHER_VPVNP_TRANSFER_RECORD.md NOT written; no existing watson_*/posts file edited.

## QUESTION (single)

The known-object check (watson_object_known.md) found the SPECIES PUBLISHED: Yianni,
Allahyar, "A (17/7 - o(1))n Circuit Lower Bound for Binary-Encoded 3-SAT", arXiv
2611.30887, 23 Nov 2026, Lean-certified; verdict VARIANT; recommendation: scope the
deltas precisely, and read the sibling's gate-elimination + F2-degree technique AS THE
CHEAPEST INWARD PROBE under the PT-8 discipline. **What exactly does the sibling hold
(object, statement, technique, certification), how does it differ from the record's
object component by component, does it instantiate any record row, what does its
technique yield on the record's object at the banked widths, and what does its existence
change for the record's downstream costs?**

Cost if wrong: one read plus one 38-second compute. Undoable: yes, every row is a
resolved row either way. Reversed by: a misquote of the sibling (checked against the
fetched full text), or a probe cell landing at or above a ladder CERT row.

## SEARCHED FIRST (A3)

The record's closure, searched: watson_object_known.md (Run 1107's per-axis verdicts and
the recommendation this loop executes), watson_pt8_techniques.md (the classical-technique
pattern this probe follows, including its banked deg_2 row K3), watson_calibration.md
(the instrument-calibration rule the probe's per-cell discipline reuses), CANDIDATES.md
(no candidate row consumes this sibling), and the banked encoding head
(run177_toy_witness.py, exec'd verbatim). The sibling's own text: the arXiv abs page and
the full HTML v1 (23 pages) were fetched and read in full this run. The Zenodo Lean
package (doi 10.5281/zenodo.23925452) was NOT fetched: named as un-read, not consumed.
Nothing in the record's closure holds the sibling's technique instantiated on the
record's object: the probe question is live, not refuted (Fig 8 :39).

---

## PART 1: THE SIBLING'S OBJECT, READ AT SOURCE (all quotes verbatim from arXiv 2611.30887v1)

### 1a. The encoding (their Definition 2.1)

> "Fix an integer w>=5 and set m=2^w-1. A formula has exactly m ordered clauses over the
> available variables X_1,...,X_m. Each clause is encoded by three consecutive literal
> fields in literal order. A field consists of identifier bits b_0,...,b_{w-1} followed by
> a sign bit s, with identifier v=sum_{j=0}^{w-1} 2^j b_j. For 1<=v<=m, the field denotes
> X_v when s=0 and not-X_v when s=1; identifier zero is invalid. Concatenating the clause
> records gives n=3m(w+1) bits. Variables may be absent, and repeated literals, repeated
> clauses and tautologies are allowed."

> "The total Boolean function F_w:{0,1}^n -> {0,1} is zero if any identifier is invalid,
> and otherwise is one exactly when the encoded formula is satisfiable."

So: a FIXED-SHAPE encoding. Every input string has exactly n bits, partitioned into m
clause records of 3 literal fields of w+1 bits. Invalid identifiers (zero, or above m)
reject the whole string to 0. Degeneracies PERMITTED (their own words above). The family
lives only on the lengths n = 3(2^w - 1)(w+1), w >= 5 (so n = 186, 546, 1542, ...: the
smallest member is n = 186).

### 1b. The lower-bound statement (their Theorem 1.1 and Theorem 8.2)

> "Along the input lengths n=3(2^w-1)(w+1) as w->infinity, C_{B_2}(F_w) >= (17/7) n -
> O(n log log n / log n), and a restriction based on a weighted sum modulo a prime gives
> C_{B_2}(F_w) >= (17/7) n - O(n/sqrt(log n))." (Theorem 1.1)

> "C_{B_2}(F_w) >= n + ceil( ((30r - 42(k+1))(m - 2^r) - 3) / 7 )." (Theorem 8.2's finite
> inequality, eq. (5), under their stated hypotheses on r and k)

The quantity is CIRCUIT size: "C_{B_2}(f) [is] the minimum number of internal gates in an
acyclic circuit computing f, with arbitrary Boolean functions of at most two inputs and
unrestricted depth and sharing" (Definition 2.2); "The size |C| is the number of internal
gates, including unary and constant gates; inputs and wires contribute zero."

Encoding-length bookkeeping is explicit and is the paper's motivating point:

> "If a tt-bit input is reduced to a t^2-bit formula description, a bound linear in tt is
> only of square-root order in the description length."

### 1c. The certification (their Section 8.1 and Formal verification)

> "We provide Lean proofs of the finite inequality and the asymptotic bound for arbitrary
> acyclic binary circuits." (Abstract)

> "The Lean formalization, archived on Zenodo [14], verifies the finite bound and both
> asymptotic estimates for arbitrary acyclic binary circuits."

> "The development uses Lean 4.35.0 and a fixed revision of the mathlib library, and the
> audit checks that the proofs use only the standard Lean axioms propext,
> Classical.choice and Quot.sound." (Section 8.1)

So the Lean-certified pieces are: the finite inequality (5), the asymptotic estimate (4),
and the weighted-modular variant, for arbitrary acyclic binary circuits, in both the
ordered-list and the shared-graph circuit representations ("The two representations
compute the same function").

### 1d. The technique, their own statements quoted

The instrument is weighted gate elimination combined with an F2-degree bound on
nonlinear gates. Their lineage statement:

> "Gate elimination dates to Schnorr [2] and underlies a sequence of linear lower bounds
> for particular Boolean functions, including coefficients of 5/2 due to Stockmeyer and
> Paul [3], [4] and 3 due to Blum [5]. More than thirty years after Blum's result, Find,
> Golovnev, Hirsch and Kulikov exceeded the coefficient 3n [6]; Li and Yang subsequently
> obtained 3.1n - o(n) [7]. Mishra and Santhanam give 4n - O(log n) for a function in P
> [8], but transferring such a bound to F_w requires control of both the reduction size
> and its output length."

The four load-bearing pieces:

(i) The embedding (their Lemma 3.1, the sparse-helper restriction):

> "There is a restriction fixing exactly n-3Mr bits of F_w whose cofactor is
> G = AND_{c=1}^{M} ( g(x_{c,1}) OR g(x_{c,2}) OR g(x_{c,3}) ). Here each x_{c,j} in
> {0,1}^r is a separate block of free input bits, and their total number is L=3Mr."

Mechanism, their proof strategy: "The embedding uses clauses with three copies of one
negative literal to force selected variables false. Because the remaining clauses contain
only positive literals, setting every unforced variable true satisfies them exactly when
each clause contains a variable not forced false. The free identifier bits therefore feed
separate copies of a Boolean test for whether the identifier names an unforced variable."

(ii) The transfer (their Lemma 4.6, on Lemma 4.5):

> "In a normalized circuit, fix t inputs that were essential before restriction. Suppose
> the cofactor has at least two essential inputs. Simplification removes at least t
> gates." (Lemma 4.5)

> "If a restriction fixing n-L bits of F_w yields a function G depending on all L>=2 free
> bits, then C_{B_2}(F_w) >= n-L+C_{B_2}(G)." (Lemma 4.6)

Essentiality of every encoding bit is proved separately (their Lemma 3.2: "Every bit in
Definition 2.1 is essential to F_w"), which alone gives the elementary n-1.

(iii) The elimination accounting (their Definition 6.9 and Lemma 7.1):

> "Psi_2(C) = 7X(C) + 4A(C) - D(C) - D*(C)." (the two-level potential: parity gates
> weight 7, nonlinear gates weight 4, minus one credit per input whose sole successor is
> nonlinear, minus a second credit when that gate's sole successor is also nonlinear)

> "Some primary input x with d(x)>=2 and some c in {0,1} satisfy Psi_2(C) -
> Psi_2(N(C^{x=c})) >= 14." (Lemma 7.1, one step of elimination, under their cofactor
> conditions (E2) and (S4))

(iv) The degree bound (their Lemma 5.4, credited to Schnorr via Kojevnikov-Kulikov):

> "Schnorr's bound relates polynomial degree to the number of nonlinear gates [13]; we
> use its binary-circuit formulation due to Kojevnikov and Kulikov [12], Lemma 1."

> "If f has algebraic degree D>=1, every B_2 circuit computing f contains at least D-1
> nonlinear gates." (Lemma 5.4)

The tests that make the machinery fire are chosen for two properties, their words:

> "Whenever sufficiently many bits remain free, the four assignments to any pair of them
> give four distinct functions of the other free bits, allowing gate elimination to
> continue as more inputs are fixed. The tests also have full algebraic degree, the
> largest possible degree for their number of inputs, which forces additional nonlinear
> gates."

Their cofactor conditions (Definition 5.6): "(E1): after fixing any one bit, every
remaining bit is essential. (E2): after fixing any set of at most two bits, every
remaining bit is essential. (S4): for any two distinct bits, the four cofactors obtained
by fixing them are pairwise distinct." Robustness (Definition 5.7): "a block on r inputs
is k-robust if every restriction leaving at least k inputs satisfies (S4). This is strong
two-dependence in the terminology of Lachish and Raz."

The sum (their Theorem 8.1): "Psi_2(C) >= 14(L-(k+1)B)" and, when the blocks have full
degree, "C_{B_2}(G) >= ceil( (17L - 14(k+1)B - 3) / 7 )". Their proof of the 17/7: "Summing
the fourteen-unit decreases and adding this degree bound yields the coefficient 17/7."

---

## PART 2: THE DELTA MAP (the deliverable Run 1107 ordered)

Per component: THEIR version vs THE RECORD'S version, precisely. Readings kept per
component, never averaged (Fig 1 :19, :22).

### (a) The encoding

THEIRS: fixed-shape, fixed-length. n = 3m(w+1) bits, m = 2^w - 1 clauses, 3 literal
fields of w identifier bits + 1 sign bit each. Identifier zero rejected; unused
variables, repeated literals, repeated clauses, tautologies PERMITTED. The population is
all 2^n strings, most of them degenerate or invalid.

THE RECORD'S: prefix-free Kraft-style VARIABLE-LENGTH decode (run177_toy_witness.py:
"FALSE='00', var a='010', var b='011', NOT E='10'E, AND='110'EE, OR='111'EE
(prefix-free)"), with "a length-n string ... iff its decoded prefix formula (unique,
prefix-free) is satisfiable; failed decodes label 0", and three-class decode provenance
(parses-and-satisfies / parses-and-fails / fails-to-parse).

What each can and cannot express: the sibling's encoding CANNOT express variable-length
strings at all (every string is n bits, cut at fixed offsets; there is no decode step and
no parse-failure class distinct from an invalid identifier); the record's CANNOT express
their fixed clause-count shape question (a record string does not carry a clause count;
its content is one formula, not m ordered clauses over m named variables). The invalidity
conditions differ in kind: theirs is per-field arithmetic (identifier out of range); the
record's is prefix-code failure anywhere in the string. Two different encodings of the
same informally-named idea.

### (b) The function measured

Same SPECIES, different measured quantity. Theirs: F_w, the SAT decision function on the
encoding, measured by C_{B_2} (minimum internal gates, full B_2 basis, arbitrary depth
and sharing). The record's: SAT_n, the SAT decision function on the prefix-free padded
encoding, measured by minDNF EXACTLY on a rung ladder (watson_pt8_techniques.md:
"the ladder measures minDNF EXACTLY (the LP-dual packing WITNESS rungs + an integer cover
verified over ALL 2^n inputs at COLLAPSE)"). Species: both are "a Boolean function over a
binary encoding of formulas, failed encodings rejected, encoding-length bookkeeping kept
in view". Deltas: basis (DNF terms vs B_2 gates), exactness (exact minimum vs asymptotic
lower bound), regime (toy widths n = 6..14 vs asymptotic w -> infinity at n >= 186), and
direction (the record also carries the supply side: packing WITNESS receipts; the sibling
has lower bounds only).

### (c) The instruments

THEIRS: gate elimination + F2 degree, weighted (Psi_2 = 7X + 4A - D - D*), with the
embedding Lemma 3.1, the transfer Lemma 4.6, and existence proofs for full-degree robust
tests (counting, Prop 5.9; weighted modular, Prop 5.10, threshold k = O(sqrt(r)), via
Balandraud's subset-sum theorem and Bertrand's postulate).

THE RECORD'S: the LP-dual rungs (packing nu* > s certifies no s-term DNF), the integer
covers verified over ALL 2^n inputs at COLLAPSE, the certified norm (kernel decide
receipts), the packing/depth ledger, and the tau/nu hypergraph instruments.

Disjoint instrument sets, verified mechanically: the probe below shows the sibling's
instrument yields < 1 DNF term on the record's object at every banked width, and PT-8
already showed the record's instrument family (the ladder) is sharper than all seven
classical DNF-size techniques it tried. Neither frame holds the other's instrument.

### (d) The certification

THEIRS: Lean 4.35.0 + mathlib, standard axioms only (propext, Classical.choice,
Quot.sound), proofs of the finite inequality and the asymptotic bound for arbitrary
acyclic binary circuits, with a paper-to-code correspondence and reproducibility checks.
The norm: a proof assistant certifies the THEOREM.

THE RECORD'S: kernel decide receipts (the certified norm): covers verified over ALL 2^n
inputs at every COLLAPSE rung, LP-dual packing witnesses, census asserts. The norm:
exhaustive verification certifies the INSTANCE (each rung at each width), plus a Lean
kernel on the corridor's carrier receipts (Run 928/954 banked).

Different objects certified: they certify an asymptotic statement once; the record
certifies exact per-width instances exhaustively. Neither norm subsumes the other.

### (e) The corridor / supply-demand framing

ABSENT in the sibling. Verified by full-text read: no packing number, no cover race, no
demand keying, no rung ladder, no supply side anywhere in the paper. The nearest
structural cousin inside their text is the credit/potential ledger (Psi_2, the two-level
credits), which is a cost accounting, not a supply-demand corridor: it prices what a
circuit must contain, it does not race a supply against a demand. The record's corridor
(marshalled as maxI packing supply vs demand 2s+1, keyed by Run 884's declared gate
keying) has no counterpart there. This delta is total.

---

## PART 3: THE INSTANTIATION CHECK (does the sibling instantiate any record row?)

Three sub-checks, kept separate.

### 3a. Magnification (Run 1089's theorem-level negative)

Run 1084 PT-10's question was whether any published magnification theorem's hypothesis is
instantiated by the corridor's measured inequality with SAT_n as target; Run 1089's
answer was theorem-level NEGATIVE. The sibling does not overturn it, verified against
its own technique: its transfer lemma (Lemma 4.6) is restriction-based, but each
transferred free bit is priced at most 17/7 gates, so the amplification per free bit is
bounded by a CONSTANT and the total bound is LINEAR. A magnification theorem in the OPS
sense turns a modest bound on a restricted subfunction into a SUPER-linear bound on the
original; the sibling's own lineage paragraph calls its family "a sequence of linear
lower bounds". No weak-to-super-linear amplification exists anywhere in the paper. Run
1089's negative is UNTOUCHED.

### 3b. The demand inequality

The record's demand rows (2*minDNF(SAT_n) - 1 = 3/5/11/19/25/41 CERT at n = 6..11,
floors >= 55/33/65 at 12/13/14) require SUPER-LINEAR growth in minDNF for the corridor's
race to stay open. The sibling's instrument class has a demonstrated CEILING of linear
circuit bounds: their own related work names the 40-year sequence 5/2 (Stockmeyer-Paul
1977), 3 (Blum 1984), past-3 (FGHK 2023), 3.1 (Li-Yang 2022), 4 - O(log n)
(Mishra-Santhanam, ECCC TR26-260, Nov 2026, for a function in P). Through the declared
DNF conversion (an s-term DNF is a B_2 circuit of at most s*n - 1 gates, so minDNF >=
|C|/n) a linear circuit bound becomes a CONSTANT term bound. **Stated verdict: this
instrument class could not reach any of the record's demand rows at ANY width without
first breaking its own four-decade linear ceiling, which would be a different
instrument, not this one.** The probe below verifies the arithmetic per width.

### 3c. The barrier rows

Their bound is LINEAR (17/7 n), far below the region where the natural-proofs barrier's
usefulness condition bites (the barrier constrains proof techniques yielding
super-linear bounds against general circuits; the published linear-coefficient race the
sibling joins coexists with the barrier). Their OWN WORDS on direction: the Zenodo
package they cite for their Lean proofs is titled "The first lower bound improvement on
the unrestricted circuit complexity of 3-SAT. A step towards P!=NP." (reference [14],
their words). The paper body itself contains NO discussion of natural proofs, Razborov
Rudich, pseudorandom generators, or barrier caveats: verified by full-text search of the
fetched HTML (zero matches for those terms). So, in their own words: the direction is
claimed (a step towards P!=NP); the barrier exposure is NOT addressed by them. The
record's own banked discipline applies unchanged: the natural-proofs largeness question
over the record's carrier population remains unmeasured (the earlier retraction stands:
2.56% corridor density is not largeness over all Boolean functions). The sibling changes
nothing on the barrier rows: it neither claims barrier-cleanliness nor triggers the
barrier, being linear.

---

## PART 4: THE INWARD PROBE (the PT-8 pattern): the sibling's technique on THE RECORD'S object

One light compute: scripts/sibling_probe.py, 37.7 s wall clock, log
Temp/opencode/sibling_probe_compute.log, out sibling_probe_out.json. Truth tables built
by exec'ing the banked encoding head verbatim; census assert held at every width (ON
counts 24/50/105/224/468/962/1957/3988/8124 at n = 6..14, byte-equal to CENSUS_ACCEPTED).

### 4a. The technique's statements, quoted (see Part 1d above), and their DNF-size form for the record's function

Two arms transfer to ANY function without the sibling's encoding, because their
hypotheses are about cofactor conditions and degree, not about literal fields:

ARM D (degree): Lemma 5.4 gives A(C) >= deg_2(f) - 1 for every B_2 circuit, hence
|C| >= deg_2 - 1. Declared conversion (the PT-8 one, kept: an s-term DNF is a B_2 circuit
with at most s(n-1) + (s-1) <= s*n - 1 internal gates, so minDNF >= (|C|+1)/n). So
**minDNF(SAT_n) >= (deg_2(SAT_n) - 1)/n**. This is exactly PT-8's banked row K3 read
through the sibling's own lemma: the two computations agree at every width (deg_2 = 3,
6, 8, 8, 9, 10, 12, 12, 13 at n = 6..14, asserted byte-equal to PT8_DEG2). Two
implementations, one number set: a byte-check, counted as one evidence pool (B2).

ARM E (elimination): Lemma 7.1's fourteen-unit step requires the PRE-step node to
satisfy (E2) and (S4) (their Definition 5.6), and Lemma 6.11's charging requires the
post-step cofactor to satisfy (E1) with at least two essential inputs. Outside steps,
Lemma 4.5 gives one gate per essential fix (cofactor >= 2 essential). Certificate: a
DFS over restriction chains, each fix verified exactly (all restrictions, not sampled),
credit 2 per verified step, 1 per essential transfer fix, plus the full-degree bonus
(3(deg_t - 1)/7, their Theorem 8.1's +3A term) when the terminal node has full F2
degree. Zero-credit free moves on inessential bits were explored too (a search that
skips them could mistake un-explored for unreachable: Fig 8 :39 discipline).

### 4b. What does NOT transfer, stated before the numbers

The sibling's embedding (Lemma 3.1) is where their 17/7 lives, and it is encoding-bound:
it needs the fixed-shape identifier fields (free identifier bits as "separate blocks",
helper clauses "(not-X_v OR not-X_v OR not-X_v)" forcing forbidden identifiers, positive
clauses whose satisfiability reduces to G = AND over blocks of the test g). The record's
prefix-free padded encoding has NO literal fields, NO identifier blocks, and NO
clause-by-clause forcing move: the decode is sequential and a failed prefix kills the
whole string. **The embedding does not transfer; what transfers is the generic
gate-count machinery (the potential, the conditions, the degree lemma), applied to
SAT_n itself.** That is what the probe computes.

### 4c. THE COMPUTED TABLE (per cell vs the ladder rows; FORMULA/DNF-SIZE bounds on the toy function only)

| n | ladder row (status) | deg_2 | ARM D minDNF bound | full-width E1/E2/S4 | DFS credit (t/s) | certificate | ARM E minDNF bound | meet |
|---|---|---|---|---|---|---|---|---|
| 6 | 2 (CERT) | 3 | 0.33 | F/F/F | 4 (4/0) | complete, 579 nodes | 0.83 | no |
| 7 | 3 (CERT) | 6 | 0.71 | F/F/F | 5 (5/0) | complete, 2220 nodes | 0.92 | no |
| 8 | 6 (CERT) | 8 | 0.88 | T/F/F | 6 (6/0) | complete, 10127 nodes | 0.93 | no |
| 9 | 10 (CERT) | 8 | 0.78 | T/F/F | 7 (7/0) | capped (6001 nodes) | 0.89 | no |
| 10 | 13 (CERT) | 9 | 0.80 | T/F/F | 8 (8/0) | capped (6001 nodes) | 0.90 | no |
| 11 | 21 (CERT) | 10 | 0.82 | T/F/F | 9 (9/0) | capped (2501 nodes) | 0.95 | no |
| 12 | >= 28 (floor) | 12 | 0.92 | T/F/F | 10 (10/0) | capped (2501 nodes) | 0.95 | no |
| 13 | >= 17 (floor) | 12 | 0.85 | T/F/F | 11 (11/0) | capped (801 nodes) | 0.92 | no |
| 14 | >= 33 (floor) | 13 | 0.86 | T/F/F | 12 (12/0) | capped (801 nodes) | 0.93 | no |

Two caught computation grounds before any number was read (A5: the grounds are the
banked rows, not my own confidence): (1) the first Moebius butterfly ran the transform
in the superset direction and returned deg_2 = 5 at n = 6, contradicting PT-8's banked
row AND the banked 2-term collapse DNF's leafsize 5; fixed to the subset direction, the
assert against PT8_DEG2 then held at every width. (2) the first one-bit E2 check built
its cofactor index by forcing instead of filtering (duplicated entries); fixed.

### 4d. THE PROBE VERDICT

The pre-registered prediction (no arm meets any CERT row at any width) is CONFIRMED at
every tested width, and stronger than predicted: both arms stay BELOW 1.0 DNF terms at
every width, against ladder rows 2 through 33. The two findings that sharpen it:

1. **The elimination arm's own hypothesis FAILS on the record's object.** (E2) and (S4)
   fail at full width at EVERY tested width, and no restriction within the explored
   chain space ever satisfies them: at n = 6, 7, 8 the search was COMPLETE (579 / 2220 /
   10127 nodes, the full credit-earning plus free-move space) and reached s = 0 steps;
   at n = 9..14 the search was budget-capped (certificates valid, search incomplete).
   Structural cause, visible in the encoding: the record's strings carry PADDING (bits
   after the decoded formula ends are inessential), so any node whose restricted family
   still decodes with slack has inessential bits, and (E2)'s "after fixing any set of at
   most two bits, every remaining bit is essential" cannot hold. The sibling's own
   machinery escapes this by construction: their identifier fields are all essential
   (their Lemma 3.2) and their tests are CHOSEN for (S4) (their Propositions 5.9/5.10).
   The record's encoding was not designed for, and does not admit, those conditions.
   This is the honest non-transfer, at the level the paper itself isolates: the
   embedding's population (fixed-shape identifier blocks) is the wrong population for
   the record's object.
2. **A consistency meet at n = 6 (toy, stated carefully):** the DFS certificate at n = 6
   is |C(SAT_6)| >= 4, and the banked 2-term collapse DNF's leafsize 5 gives a B_2
   circuit of 4 gates (three ANDs, one OR), so 4 <= |C(SAT_6)| <= 4 on the toy evidence
   banked. The certificate is TIGHT against the banked collapse at that width. This is a
   toy-width consistency check between two banked instruments (the ladder's COLLAPSE and
   the sibling's elimination arithmetic), not a circuit-class claim, and it prices
   nothing downstream.

Scope line honoured: every number above is a FORMULA/DNF-SIZE or toy-circuit statement
about SAT_n at n <= 14. No circuit-class claim, no P=NP or P!=NP claim, no asymptotic
statement.

### 4e. The probe's price and reverser

Cost if wrong: 38 seconds. Undoable: yes. Reversed by: a searched (A,B) partition whose
Khrapchenko-style or elimination-style instantiation meets a CERT row, or a node where
(E2)+(S4) hold that the complete searches at 6/7/8 missed (they did not miss: complete),
or any byte error in the consumed rows (the census and deg_2 asserts are the guards).

---

## PART 5: THE LINEAGE UPDATE (the corrected scope line, per Run 813 Q10's discipline)

The record's novelty map should carry this scope line, replacing any wording that
scopes to the object's existence:

> **SPECIES KNOWN-AS.** The record's object belongs to a PUBLISHED SPECIES: a SAT
> decision function defined over a binary encoding of formulas, failed encodings
> rejected, encoding-length bookkeeping kept in view, proved a circuit lower bound
> (Yianni-Allahyar, arXiv 2611.30887, 23 Nov 2026, (17/7 - o(1))n over the full B_2
> basis, Lean 4.35.0-certified). The record's novelty claims scope to the DELTAS, never
> to the species and never to the object's existence:
> (1) THE ENCODING: prefix-free Kraft-style variable-length formula codes with
> three-class decode provenance and failed decodes labeled 0, vs the sibling's
> fixed-shape n = 3m(w+1) literal-field encoding with identifier-zero rejection and
> permitted degeneracies (not found published under the record's construction:
> watson_object_known.md Axis 1, SEARCHED not ABSOLUTE);
> (2) THE MEASURED QUANTITY: exact minDNF on a rung ladder (LP-dual WITNESS rungs +
> integer covers verified over ALL 2^n inputs), vs the sibling's asymptotic circuit-size
> lower bound over B_2;
> (3) THE INSTRUMENTS: the LP-dual rungs + verified covers + the packing/depth ledger +
> the tau/nu hypergraph instruments, vs weighted gate elimination + F2 degree (disjoint
> sets; the probe banked that theirs yields < 1 term on the record's object at every
> tested width);
> (4) THE CORRIDOR: the supply-demand race (maxI packing supply vs demand 2s+1) is
> ABSENT from the sibling entirely;
> (5) THE CERTIFICATION NORM: kernel decide receipts certifying exact per-width
> instances exhaustively, vs Lean certifying the asymptotic theorem once. Different
> norms, different objects, both external grounds (Fig 10 :42).

---

## PART 6: THE COST CONSEQUENCE, SHARPENED

What the sibling's existence changes for the record's downstream rows:

TOUCHED (cost DROPS): every row whose price rested on the species-level claim ("a SAT
decision function over a binary encoding with encoding bookkeeping is unstudied /
unpublishable / unpublished"). That premise is now false in the strongest sense: the
species carries a PUBLISHED linear lower bound through a 40-year-old technique family,
with formal verification. Concretely: the citation map gains one row (the sibling, out
of scope here, banked in watson_object_known.md); any downstream loop that priced
"establishing the species is workable" re-prices to near zero; C9's falsifier (i) and
the novelty guards (Run 813 Q10) update their scoping to the deltas only.

NOT TOUCHED (cost UNCHANGED):
1. THE DEMAND SIDE: the ladder rows 2/3/6/10/13/21 CERT and the floors are the record's
   own measured quantities; the sibling's instruments cannot reach them (banked by the
   probe at every tested width), and no published instrument in its class can (Part 3b).
   The all-n demand theorem remains exactly as open as PT-8 left it.
2. THE CORRIDOR: the supply-demand race, the antichecker constructions, the strata
   data: absent from the sibling; no row of the corridor is instantiated or pre-empted
   by it. Run 1089's magnification negative untouched (Part 3a).
3. THE TERMINAL LEAF'S SUPER-POLYNOMIAL REQUIREMENT: a linear circuit lower bound is
   not a super-polynomial one. Their own words name a direction ("A step towards
   P!=NP"), not a distance; the record's terminal requirement (super-polynomial demand
   growth) is untouched, as is everything the record holds about the gap between
   linear and super-polynomial on encoding-sensitive species.

---

## THE FULL CENSUS (all fifteen referenced; each quoted verbatim and applied, or marked silent)

| Figure | Governing line (verbatim) | Application here |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | The delta map's five components and Part 3's three sub-checks are separate slots; no aggregate "sibling similarity score" exists anywhere in this document. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | The one number the probe might have averaged (a meet rate) was never computed; per-cell verdicts only. |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | The cheapest decisive checks were aimed where the cost sat: the sibling's own full text (primary), and the banked ladder rows as the probe's grounds. |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | Run 1107 fired this read BEFORE any downstream loop consumed the species claim, so no link below inherits an unverified premise. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What crosses from the sibling is its METHOD row (the potential/conditions/degree machinery and its yield on the record's object), never its bound as a receipt for the record's object. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The factor-n loss in the leafsize/gates-to-terms conversion is stated as the transform's honest gap (4a), not patched. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | The probe's guards (census asserts, deg_2 assert against the banked row) were the support/reach/novelty product; the Moebius guard fired once and stopped the pass until fixed. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else." | The pre-registration (scripts/sibling_probe.py header) committed the answer shape and the no-meet prediction BEFORE the run; the run confirmed it (the direction was refusable and was not refused: C2 checked). |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | This loop ran BOTH as separate tracks: Part 3 is the outward question (does another frame hold the rows), Part 4 the inward probe (the instrument extended onto the record's object); never read against each other. |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | The probe extended the sibling's technique, which already returns something (their 17/7 on their object), onto the record's object; nothing was built from a description alone. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | The sibling's full text is a different room from watson_object_known.md's search snippets, and it matched the residual (the exact object, statement and technique were the unfound pieces). |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | The non-transfer finding is scoped to the tested widths and the explored chain space (complete at 6/7/8, capped beyond); Axis 1's negative stays SEARCHED, not ABSOLUTE; the DFS free-move fix exists precisely so un-explored is never called unreachable. |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The n >= 9 caps are budget limits (named INCOMPLETE); the (E2)+(S4) failures at 6/7/8 are complete-search findings. Separately banked. |
| Fig 9 | :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | Part 3 is the lookup (the frame that holds the species is named at source); Part 4 is the elimination run after arrival (the technique applied cell by cell). |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The probe's grounds are external to it: the banked CERT rows and PT-8's deg_2 row refused my first Moebius reading (the direction bug) and the certificate's arithmetic is checked against the banked collapse DNF. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The declared conventions: the gates-to-terms conversion factor, the DFS credit scheme, the budget caps. Named where used; none decides a verdict. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The habitat enumerated: the sibling's abs + full text, the record's four context files, the banked encoding; no blended super-method was composed from their instrument and the record's. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The probe proves the SIBLING'S INSTRUMENT's wiring on the record's toy object; it claims nothing about SAT at scale or any circuit class. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | Every quote carries author, venue/arXiv id, year, and section; every probe row carries its certificate status and reverser. The bonds travel with the claims. |
| Fig 12 | :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Circuit gates (the sibling's currency) and DNF terms (the record's) are converted by a declared factor and never summed into one figure; the certification norms (Lean once vs exhaustive per-instance) likewise held apart. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The technique was imported (the one legitimate wall-moving operator here, from a live external frame, debited: Part 4d states exactly what it yields and what it cannot reach on the record's object). |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The honest non-transfer is stated as a verdict with its scope: the embedding does not transfer; the generic machinery transfers and yields < 1 term. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The sibling's technique failing to meet the ladder is a claim about THIS instantiation; a different instantiation (a different test, a different chain) is a claim not yet made, not a missing method. |
| Symbols | :53 "|phi| ... How much it costs to state phi, under a declared code." | Part 6 states each consequence's price in the record's declared currency (which rows re-price, which do not). |

No figure line was strained to fit. Silent entries: none (the two-currency reading in
Fig 12 :125-130 is the closest to a strain and is handled by holding the currencies
apart, which is what the line itself instructs).

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

- Not known: whether ANY node in SAT_n's restriction space satisfies (E2)+(S4) at
  n >= 9 (searched to completion only at n = 6, 7, 8; capped beyond). If such nodes
  exist at larger widths, they could only raise arm E to the same < 2-terms shape the
  arithmetic already proves (Part 3b), so the no-meet verdict does not depend on this.
- Not known: the Zenodo Lean package's contents beyond what the paper states about it
  (not fetched; named un-read).
- Not known: whether the sibling's robust-test constructions (their Propositions 5.9 /
  5.10) could be re-aimed at some OTHER record-side structure (the record's per-object
  hypergraphs, say) rather than at SAT_n's encoding. That is a priced NEXT loop, not
  banked here.
- Not known: the sibling's peer-review status (an arXiv preprint, 23 Nov 2026, with a
  Zenodo v5 of 3 Nov 2026); banked as "preprint, formally verified by its own stated
  audit", not as refereed.
- Closure searched: the record's banked files named under SEARCHED FIRST; the sibling's
  full fetched text (single source for every quote); the arXiv abs page metadata
  (submission history: v1, 23 Nov 2026, 15:53:49 UTC, 29 KB).

## RECOMMENDATION

1. Bank the verdict: the sibling read is COMPLETE at source; the delta map (Part 2),
   the instantiation check (Part 3), the probe (Part 4), the scope line (Part 5) and the
   cost consequence (Part 6) stand as banked rows.
2. Route the scope line (Part 5) to the record's citation map and to any downstream
   loop that quotes the species claim: deltas only (encoding + measured quantity +
   instruments + corridor + certification norm), never the species, never existence.
3. The priced next loop entering from THIS loop's residual: whether the sibling's
   robust-test construction (a full-degree, k-robust Boolean test on r bits, their
   Propositions 5.9/5.10) is itself a record-side instrument when aimed at the record's
   OWN objects (the corridor's carriers and their difference-structure hypergraphs)
   rather than at an encoding. That is where their machinery and the record's tau/nu
   instruments could actually touch, and nothing in this run settles it.
4. Do NOT fire any circuit-class or P!=NP reading off the sibling's Zenodo title: the
   record's own discipline (the barrier ruling, the terminal leaf) already prices
   linear-vs-super-polynomial correctly, and the sibling's own text claims direction,
   not arrival.

NO P=NP OR P!=NP CLAIM ANYWHERE IN THIS DOCUMENT. NO CIRCUIT-CLASS CLAIM. The filters
remain filters. Circle.
