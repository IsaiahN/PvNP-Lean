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

## PART 3: THE PROBE (per-width results; the table lands here after the run)

[COMPLETED AFTER THE RUN]

---

## PART 4: THE HYPERGRAPH ARM (the mask blocks)

[COMPLETED AFTER THE RUN]

---

## PART 5: THE ADJUDICATION

[COMPLETED AFTER THE RUN]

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

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

[COMPLETED AFTER THE RUN]

## RECOMMENDATION

[COMPLETED AFTER THE RUN]
