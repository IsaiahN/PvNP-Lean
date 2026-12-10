# WATSON Translation and Scaling Suite (PT-6, the F-cluster)

Date: 2026-12-10. Fired from the external 100-question triage (the unpursued
tier's F-cluster: the translation to a real separation). Artifacts:
scripts/translation_scaling_compute.py, translation_scaling_out.json (this
folder), the log translation_scaling_main.log in Temp\opencode.

**Mode: grounded.** The kernel and the field's standard theorems settle
instances; the record's banked rows settle the reproduction side. Nothing
here is a P=NP or P!=NP claim. Scope line (binding, Run 1094's): all bounds
computed here are formula/DNF-size bounds on small toy functions and
per-instance certificate measurements at the corridor cells (n <= 24); no
circuit-class claims, no lower bound against any circuit class.

## THE ONE QUESTION

Does the landed translation preserve size, and what exactly is the ladder's
"toy"-ness?

In effect terms: Run 1076 landed the check-side translation at the prime CNF
presentation (16 reproduced, 0 mismatches, 1 refusal by design). Two things
were never measured: whether the translation preserves the NO-side
certificate's size or blows it up (the size-preservation table), and which
of the three candidate senses of "toy" (size, uniformity, grammar) actually
binds. The answer decides what the ladder can and cannot carry toward a real
SAT-versus-DNF separation.

## THE CENSUS (before any figure line)

Relations: the toy ladder (SAT_n, the per-width DNF instrument, the corridor
certificates) sits inside a translation (the prime CNF presentation plus the
f-oracle) that landed on the check side. Above it sits the find side (one
completeness gate up, FIND-NU the unbought core). Beside it sit the two
scaling questions (the demonstrated pair (24, 10), the measure-ladder rows).
Outside it sits the field: the threshold literature, the nonuniform
complexity literature.

Domains by actors, currency, anchor, in dependency order:

1. the toy functions (SAT_n at n = 6..24): currency = DNF/cube size and
   per-cell oracle actions; anchor = the banked tables and the Lean
   kernel-certified receipts.
2. the translation layer (the prime CNF presentation): currency = clause
   bits and oracle actions; anchor = the byte-matched banked receipts.
3. the corridor scaling: currency = the certified tier s and the width n;
   anchor = the kernel-certified (24, 10) and the banked census.
4. the field (thresholds, nonuniform complexity, proof complexity):
   currency = asymptotic bounds and ensemble probabilities; anchor =
   peer-reviewed theorems.

Domain 3 depends on 2 and 1. Domain 4 corroborates and never decides. The
residual that routed this suite: the size-preservation measurement and the
toy-ness naming are absent from the banked files (SEARCHED first, below).

## THE TETHER (primary, verbatim; the all-figures compliance table)

| Figure | Governing line (verbatim) | How the ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | every measurement in this suite is per instance, per cell, per rung; the out json stores no average. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | the per-pad verdicts are kept separate per width; no blended "padding verdict" number is minted. |
| Fig 1 | :28 "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." | the per-instance ratio table is the payload; the walls row (77 bits) is kept distinct from the q67 rows. |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence... Independence is what makes agreement mean something." | the fresh instrument runs (Part B) are checked against the BANKED rows (Runs 183/816/1066), an independent pool; the byte-match means something. |
| Fig 2 | :42 "Buy independence in proportion to the cost of being wrong." | the reproduction gate was run before any pad row was read; a mismatch would have voided Part B at that width. |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the fresh base and the pads share the instrument, so their agreement is a wiring check, not a verdict; the verdict stays with the banked rows and the field's theorems. |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces..." | the find side is one link above the check side; no reading below that gate is taken here (Q69 states the check side only). |
| Fig 3 | :22-23 "...a reading taken below the break is not a weak reading. It is a reading of nothing." | no claim is made about the find side's cost beyond the banked pricing. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | the size-preservation table IS the round trip's meter for the translation crossing; what crossed is the receipt object, unchanged. |
| Fig 4 | :28-30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning..." | the ratios were measured, not asserted: 1.53 to 1.82 (sparse) at the K-pair cells, the two currencies held apart. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold..." | the q67 cells' larger ratios are banked as the scan-receipt form's small denominator, a measurement, not smoothed. |
| Fig 5 | :33 "The three guards are a product, not a checklist." | support (the banked instances exist), reachability (the banked scripts carried the instrument verbatim), novelty (the size ratios and pad rows were not banked before) all held. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it..." | the registration froze the preserve/blow-up branches and the refuters RS1-RS3 before the run; the preserve/ moved/ collapsed verdicts are bound terms. |
| Fig 5 | :42 "The acceptance test is a bargain, not a threshold." | the suite bought the size table and the pad census at one compute pass (3,537 s); the find side's price was not paid here and is not claimed. |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | the toy grammar's closure is what blocks both reduction directions (Q70); the threshold literature (Q73) is the contacted frame with a different closure. |
| Fig 6 | :28 "Which makes reachability two questions, not one. The instruments are opposed." | Q70/Q76 are the INWARD track (sharpen the record's own terms); Q73 is the OUTWARD track (the field's closures). Held as two tracks, never read against each other. |
| Fig 6 | :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something." | the compute carried calibration_pass.py's and measure_ladder_691113.py's instrument verbatim-in-structure and dec_cor_gate.py's data plumbing; nothing was written from a description. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the pad variants are six different rooms over one residual (does the shape survive a pad); the widths 6,7,8,9 differ from the capped 11,12. |
| Fig 7 | :35 "A room's agreement is variation, not a verdict. Selection between rooms is where the ground votes." | the pad rows' agreement with the base at the below-stop rungs is variation; the verdict comes from the banked rows and the reproduction gate. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | Q70's "no reduction found" and Q73's "no random-DNF satisfiability threshold found" are SEARCHED results, named as closures searched, not absence proofs. |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | Q78's answer rests on exactly this split: the size sense is unreachable-at-this-budget; the uniformity sense is the underivable-at-today's-grammar fact. |
| Fig 8 | :53 "Residual first, frame second." | the residual (size preservation unmeasured; toy-ness unnamed) selected the two parts and the world reads; no analogue was imported for prestige. |
| Fig 9 | :4-5 "...are not one hard question but several well-formed ones. Split it rather than search." | the suite is the F-cluster unbundled into nine single questions; each answered from its own instrument. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | the time caps (rung 30-90 s, campaign 240-700 s) are filters; the byte-matched banked receipts are the witnesses. |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | the compute consumed the banked receipts as test data and synthesized nothing (the same honesty gate Run 1076 enforced); the fresh base's job was agreement-with-the-bank, not self-certification. |
| Fig 10 | :45-46 "A convention makes no claim about the world; a verdict and an atom both do." | the two bit encodings (the banked sparse formula 2n + |P|*bl(n), and the dense reading) are declared conventions; the preservation verdict is separate from them. |
| Fig 10 | :47 "a convention that decides an outcome has stopped being one" | the encodings were chosen before the run and both were reported; neither was tuned to the outcome. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the core of Q78: the toy widths prove the translation's wiring (the landing, the byte-match); they never prove a separation. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | Q77's design answer: the lift family is the enumerated composition datum; a composed product object does not exist in the banked habitat. |
| Fig 12 | :46-47 "A bond is the typed relation between two operands... A recipe that names only its ingredients has recorded half of itself." | the certificate IS the pairing (Run 923's down-crossing identity: the packing plus its same-size transversal); the size table prices the pairing, not its parts. |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | Part A reports bits and actions in separate columns per instance; nothing is summed across them. |
| Fig 12 | :103-104 "Composition is recursive, and the level decides what is irreducible." | Q77: at the toy level the composition (the lift) adds one rung; amplification would be a fact about a higher level that the toy grammar does not hold. |
| Fig 12 | :130 "Summing them into one figure is the error this names, not the fix for it." | the poly-cost verdict (Q69) is stated per currency, never as one merged number. |
| Fig 13 | :115 "The set is closed. The arrangements are not. That gap is why import exists." | the toy grammar is a closed set over two variables; the arrangements (the widths) do not run out; the real object would be an import. |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh... infinite effort inside a finite reach." | more widths and more pads are arrangements, not new kinds; Q71's scaling question is about the reach, not the library. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." | the capped rows (n = 10 skipped, 11 and 12 capped at s <= 4 / 2) are banked as verdicts of reach, not as silences. |
| Operators | :63-66 "A bond costs what it could have been. The price of an arrangement is the choice it records..." | the certificate's price is the pairing's choice; the sparse formula prices positions, the dense formula prices masks: both declared, both reported. |
| Operators | :73-74 "Subtraction is the nearest bond and is not it... Negation is the refusal of a claim." | the deficit verdict (tau >= nu + 1) is the NO side as a negation: a refusing term. Its price (the scan, C(n,0..nu) x m) is what the refusal costs to state, held in the actions column. |
| Symbols | :75-78 R_T "the round trip: The gap between what was sent up and what came back down..." | the size table is this suite's R_T reading for the translation crossing; the pad table is the R_T reading for the encoding's padding. |

All fifteen referenced; none silent; the silent-quantity check: no figure
line governs the asymptotic growth rate of s_top(n) beyond the measured
rows (that is a gap for the scaling loop, not a licence to let the world
decide).

## THE LOOPS (the nine questions, each its own well-formed question)

### SEARCHED first (A3)

The record's closure, searched before any compute: the size-preservation
ratios do not exist in any banked file (dec_cor_gate_out.json stores the
reproduced counts and the m/ratio of the PRESENTATIONS, not the certificate
sizes on both sides); the pad behavior of the SAT_n encoding exists only as
the banked PadSlotAll form (wfam_padslot_val_out.json: the successful-decode
class at width-8 strata, zero flips, d = 1..12), never as an instrument-row
measurement; the reduction question exists only as fragments (Run 1073's
answer-type honesty, Run 1101's strength statement). Absence banked as a
SEARCHED result, not proof of absence (Fig 8 :39).

### Q68: does the translation preserve the NO-side certificate's size?

**Verdict: PRESERVED, per instance.** The certificate proper (the banked
receipt: the packing P, its same-size transversal T, and at the deficit
cells the (P,C) cycle and the deficit scalars) is consumed byte-matched on
both sides; the translation adds only the presentation. Per instance (the
sparse encoding: the banked formula verbatim, 2n + |P|*bit_length(n),
extended at the deficit cells by the cycle and the scalars):

| instance | n | m | tau | nu | cert bits | cnf add | ratio |
|---|---|---|---|---|---|---|---|
| the (16,8) walls carrier | 16 | 11 | 9 | 9 | 77 | 60 | 1.78 |
| the pad lift (n=17) | 17 | 11 | 9 | 9 | 79 | 60 | 1.76 |
| rich16 | 16 | 16 | 12 | 12 | 92 | 75 | 1.82 |
| rich17 | 17 | 15 | 14 | 14 | 104 | 85 | 1.82 |
| TS1 pick | 15 | - | 10 | 10 | 70 | - (partial, marked) | - |
| TS2 pick | 16 | - | 13 | 13 | 97 | - (partial, marked) | - |
| TS3 pick | 16 | - | 13 | 13 | 97 | - (partial, marked) | - |
| n=16 window ceiling | 16 | - | 14 | 14 | 102 | - (partial, marked) | - |
| n=17 window ceiling | 17 | - | 14 | 14 | 104 | - (partial, marked) | - |
| C16 (deficit) | 16 | 23 | 9 | 8 | 107 | 60 | 1.56 |
| A17 (deficit) | 17 | 19 | 10 | 9 | 114 | 70 | 1.61 |
| B17 (deficit) | 17 | 18 | 10 | 9 | 114 | 60 | 1.53 |
| q67 deep cell 1 (deficit, scan-receipt form) | 17 | 41 | 9 | 7 | 32 | 585 | 19.28 |
| q67 deep cell 2 | 17 | 27 | 9 | 7 | 32 | 305 | 10.53 |
| q67 deep cell 3 | 17 | 29 | 9 | 7 | 32 | 355 | 12.09 |
| constructor-fire birth cell | 9 | 9 | - | - | 16 | 36 | 3.25 |

Readings, held apart:

- At every cell where the certificate proper is the K-pair pairing (the ten
  certified/fail cells), the ratio is 1.53 to 1.82: the certificate is NOT
  blown up; the translation adds the presentation, which at m <= 23 clauses
  is a fraction of an order over the certificate. The walls row reproduces
  the banked 77-bit ledger exactly (2*16 + 9*5, the banked formula), the
  anchor row of Run 923's down-crossing law.
- The q67 deep cells' ratios (10.5 to 19.3) are a FORM fact, not a blow-up:
  their banked receipt is the absence-scan receipt (nu, tau, m: 32 bits);
  the presentation (27 to 41 clauses) dominates a tiny denominator. The
  K-pair pairing is not banked at these cells. Marked, not averaged.
- The dense reading (every mask an n-bit vector) gives 1.9 to 2.2 at the
  K-pair cells: same verdict, second declared encoding.
- The blow-up risk named in the registration fired nowhere: the one
  table-scale presentation (the raw-realized walls family, m/2^n = 0.487)
  was REFUSED by the presentation gate before any protocol ran (Run 1076's
  leg E): the refusal is the design, not a size failure.

Cost if wrong: low (a bookkeeping reading). Undoable: yes. Reversed by: a
reproduced count disagreeing with its banked pair (none did; the K-check
law |P| + 2^(n-|T|) - 1 was exact at 9 of 9 K-pair cells, the scan subsets
formula C(n, 0..nu) exact at 6 of 6 deficit cells), or a certificate
re-synthesized presentation-side (the layer synthesizes nothing).

### Q69: is the prime-CNF check side certifiable at POLY cost?

**Verdict: NOT in general; sub-table, and the honest statement of where
each cost moved.** Per instance, per currency (never summed):

- ACTIONS (oracle-side): the K-check costs |P| + 2^(n-|T|) - 1 f-calls,
  exact at every measured cell (the walls 136, the pad lift 264, rich16 27,
  rich17 21, TS1 41, TS2/TS3 20, the ceilings 17/21, C16 135, A17/B17 136).
  This is 2^(n - tau) in the worst term: sub-table by x212 to x1,260 at the
  tested cells, but exponential in the co-dimension n - tau. Poly(n) only
  when tau >= n - O(log n): not the corridor regime (tau ~ n/2).
- BITS (clause-side): the deficit verdict's absence scan costs
  C(n, 0..nu) x m clause checks, exact at every measured cell (39,203 at
  n=16, 89,846 at n=17, 41,226 at the q67 cells). Sub-table but exponential
  in nu; poly(n) only when nu = O(log n). This is Run 1095's structural
  discovery carried into cost terms: the scan CONSUMES EXACT NU AS INPUT.
- The exact stage the translation replaced: the walls carrier's 170,275
  f-calls (banked; x1,158 over the translation's 147 actions at that cell).
  The TS/ceiling cells' exact-stage models: 88,355 to 262,144.

So: the translation moved the TABLE cost off the check side (the oracle
protocols consume 2^g with g = n - tau, max 8 at the tested cells, not 2^n)
and parked the deficit-side enumeration clause-side behind exact nu. It did
not buy poly: the check side is certifiable at cost exponential in the
certificate's co-dimensions. The FIND side (locating the structures) stays
the priced-high half; Run 1095's FIND-NU (381/381 cells at sub-tier cost,
branch (A) scoped) is the banked candidate crossing, and this suite adds
nothing to it (Fig 3 :22-23: no reading below that gate).

Reversed by: a check protocol at the prime presentation whose cost is
poly(n) in the corridor regime (tau, nu ~ n/2), or a FIND-NU crossing that
removes the exact-nu prerequisite.

### Q70: the exact relationship between the toy ladder and a real SAT-versus-DNF separation

**Verdict: no reduction is claimed in either direction; both directions'
shapes are stated, and each binds at a named place.** This is a READ result
(Fig 6 :28: the two tracks held apart).

- What the toy object is: SAT_n is the formula-satisfiability predicate
  under the toy grammar: the prefix-free dense-padded binary code (FALSE=00,
  a=010, b=011, NOT=10E, AND=110EE, OR=111EE) over exactly two variables,
  on n-bit strings, failed decodes labeling 0, trailing bits after a
  complete formula ignored. The real object would be a super-polynomial DNF
  lower bound for (a slice of) formula-satisfiability under a standard
  encoding, at every width.
- Toy -> real: binds at the grammar AND at the quantifier. The toy family's
  strings are one grammar's encodings; the standard-encoding slice is a
  different function; and the restriction inequality points the wrong way
  for lifting: minDNF(restriction) <= minDNF(full function), so a toy lower
  bound does not lift to the full family. Separately, the record's own
  chain prices the quantifier: the all-n step is the unbought mass (Run
  1090's chain; Run 1100's demand theorem framing). And the ladder's NO
  side is DNF-side: a DNF lower bound does not lift to SIZE[poly] (the
  leaf's strength, Q76). Three named binds, each independently sufficient
  to block.
- Real -> toy: binds at the slice step: a proof that SAT (any encoding) is
  not in DNF[poly] yields minDNF(SAT_n) > super-poly at the full slice,
  from which the toy slice's bound does NOT follow with the same strength
  (the toy slice could stay easy while the full slice is hard). And the
  corridor's certificates are instance-level checkable objects, not bounds:
  a real separation would not produce the per-cell receipts, whose value
  sits in the certification obligations (explicitness, the certified norm,
  lineage arrival, Run 1101's four receipt properties).
- The world's shape for comparison (read, not import): Min-DNF is NP-hard
  (Masek's reduction from Circuit-SAT, restated in Allender et al., "Min-
  imizing DNF Formulas and AC Circuits Given a Truth Table"), so even the
  DNF-minimization problem for a GIVEN truth table is hard: the toy
  instrument's per-rung MILP covers are running an NP-hard problem's exact
  core at toy widths. And the conversion blow-up line (On converting CNF
  to DNF, Theoretical Computer Science, publication date 2003-12-11 per
  the DOI record) bounds dnfsize for CNF-size-m functions at
  2^(n - theta(...)) in the worst case: the CNF-to-DNF direction is
  generically expensive, which is the field's own version of the corridor's
  presentation-gate refusal.
- Field constraint on the proof side (read): the resolution-line lower
  bounds imply, in the standard proof-complexity reading (Beame's Proof
  Complexity lecture notes, University of Washington), that "resolution
  cannot prove natural formalizations of NP not in P/poly, since in
  particular it cannot prove that SAT is not computable by a
  polynomial-size DNF formula." The toy NO side's certificates are exactly
  the kind of object this wall is about: per-instance unsatisfiability-
  shaped certificates for DNF-side absence questions (Run 1046's mapping).

No figure line governs the existence of a reduction; this is a gap for the
reduction-design loop, not a licence to let the world decide.

### Q71: can the ladder scale to a poly(n)-family that is separation-relevant?

**Verdict: the instances can be poly-describable (demonstrated); the tier's
growth and the check cost are the two walls.** Per the banked rows, never
averaged:

- The demonstrated pair: (24, 10) unqualified (Runs 928/954: all four new
  cells (23, 9), (23, 10), (24, 9), (24, 10) kernel-certified; the
  certified tier climbed from s = 8 to s = 10 inside the census edge).
- The measure-ladder's rows: s_top = 1, 2, 5, 9, 12 CERT at n = 6..10
  (collapses at 2, 3, 6, 10, 13, each DNF verified over all inputs), the
  floors >= 27 at n = 12 and >= 32 at n = 14 (Run 1066), with the CERT-only
  refit over n = 7..11 giving slope 8.6/width and the acceleration reading
  surviving the new data. Linear-to-superlinear: nothing measured reaches
  super-polynomial growth.
- What poly(n)-family the translation would need to consume: instances
  whose description (prime CNF presentation + anchor) is poly(n) bits. At
  the corridor cells this holds TODAY: m <= 41 clauses, m*n <= 697 bits at
  n = 17. The census that FOUND them is 2^n (the pose layer's cost is the
  census tier, Run 1076's own marking): poly-describable, not
  poly-findable.
- The two walls at scale: (i) the certified tier's growth law would have to
  sustain super-polynomial acceleration on poly-describable instances
  (unmeasured beyond the banked slope at n <= 14); (ii) the deficit
  verdict's check cost C(n, 0..nu) x m is exponential unless nu = O(log n),
  and the corridor's nu ~ n/2: separation-relevant widths would carry
  exponential check bits under today's protocols (Q69). So the ladder
  stays toy-sized at the demonstrated widths, and the scaling question
  reduces to a named pair of open measurements, not to a present barrier.

Reversed by: a banked CERT row at a poly-describable instance whose tier s
is super-polynomial in n, or a check protocol whose cost is poly(n) at
nu = Theta(n).

### Q73: the ladder's NO side and the (1, s)-SAT threshold / random-DNF satisfiability threshold

**Verdict: the NO side implies nothing about them; the shapes are adjacent,
the quantities do not meet.** A read (the OUTWARD track), with the strain
test applied (TRAPPINGS D5).

- The field's threshold result (read): Achlioptas, Chtcherba, Istrate and
  Moore, "The Phase Transition in 1-in-k SAT and NAE 3-SAT", SODA 2001,
  pp. 721-722: "For 1-in-3 SAT, in which exactly one literal in each clause
  must be true, we show that the phase transition occurs exactly at c=1/3
  and more generally that 1-in-k SAT has a transition at 2/(k(k-1))." The
  full version's Theorem 1.1 (the authors' own posted text) states: "For
  all k > 3, C_{1,k} = 1/(2k)." The two sentences disagree for k > 3: the
  sources' own model-dependence (clause models differ), reported as a
  disagreement, never averaged. The structural point both agree on: the
  threshold is a second-order (percolation-type) transition, and the paper
  concludes "There is no direct connection between the order of phase
  transitions and computational complexity."
- The coverage (read): Molloy, "The Satisfiability Threshold for a Seemingly
  Hard Random Satisfiable Structure" (arXiv 1202.0042, 2012; revised 2018):
  "We know the satisfiability threshold for a few NP-complete problems with
  constant sized domain and constraints, for example 1-in-k-SAT [3]..." The
  known-threshold NP-complete family is small and ensemble-shaped.
- Random DNF: the literature's random-DNF line is learnability (Jackson
  and Servedio, "On Learning Random DNF Formulas Under the Uniform
  Distribution", Theory of Computing, volume 2, 2006: efficient PAC
  learning of random t-term monotone DNF for t = O(n^(2-gamma)); the
  non-monotone model at t = O(n^(3/2-gamma))). A "random-DNF satisfiability
  threshold" in the random-k-SAT sense is NOT an established result in the
  sources read: a SEARCHED result over the threshold literature, not proof
  of absence. (Note also: a DNF as a formula is trivially satisfiable when
  it has a term, so the satisfiability-threshold framing does not transfer
  to random DNFs as drawn; the field's question for random DNFs is
  learnability and approximation, which is a different quantity.)
- The strain test: the corridor's NO side is a per-instance, per-width,
  worst-case certificate (tau >= nu + 1 certified clause-side at 0 extra
  oracle calls; minDNF(SAT_n) > s certified by the instrument's dual rungs).
  The thresholds are asymptotic w.h.p. statements about random ensembles.
  Mapping the one onto the other strains on the anchor (per-instance
  kernel-certified verdicts vs ensemble probability), on the currency
  (certificate size vs clause density), and on the quantifier (exists-one
  carrier vs w.h.p. over the draw). Per Fig 1 :22/:28 and the never-average
  rule, no blending.
- What the NO side DOES state: for the realized mask families at the
  measured widths, the transversal number exceeds the packing number by an
  exact certificate, and the minimum DNF of the toy SAT_n exceeds the
  banked rows. These are per-instance structural facts about monotone CNFs
  and about one explicit function family; the ensemble theorems never
  state per-instance facts, and the per-instance certificates never state
  ensemble facts. The columns do not meet (Run 1073's coverage sentence).

### Q75: the ladder's behavior under PADDING

**Verdict: the separation shape PRESERVES or STRENGTHENS under every
pre-registered pad at every measured width; it never collapses.** The one
light compute pass, pre-registered (the pads: identity '0' d=1 and '00'
d=2, the banked zero-pad family; structured '1' d=1, '01', '10', '11'
d=2), run at the toy widths with the reproduction gate first:

- The reproduction gate: the fresh base reproduced the banked CERT verdicts
  exactly at n = 6, 7, 8, 9 (s_top 1, 2, 5, 9; collapses at 2, 3, 6, 10,
  each against the banked rows of Runs 183/816/1066). At n = 10 the fresh
  base reproduced the banked WITNESS rows at every completed rung (s=1..7)
  and hit the declared rung time cap (45 s) at s=8, five rungs short of the
  banked collapse rung 13: the pad rows at n=10 were skipped per the gate
  rule. Banked honestly: at n=10 the reproduction claim is agreement where
  measured, capped before the collapse rung; not a verdict mismatch.
- The pad census, per width, per pad: every delta point flips 0->1, and
  every delta set is a subset of the width's failed-decode class (delta 1
  of 23 failed at n=6; 4 of 42 at n=7; 19 of 75 at n=8; 19 of 134 at n=9;
  47 of 448 at n=11; 64 of 839 at n=12). This is the encoding's own
  structure: a complete decode ignores trailing bits (so pads are identity
  there), and a failed decode can be completed by a pad (the banked Q11
  flip hazard, realized). The banked PadSlotAll form is CONFIRMED on its
  own scope: the successful-decode class is untouched by every pad; the
  delta lives entirely in the failed-decode class, which that form
  explicitly excluded.
- The instrument's rows on the padded functions: at n=9 the structured pad
  '1' PRESERVED the rung verdicts exactly at s=1..10 (the base's collapse
  at 10 reproduced); every other pad at 6, 7, 8, 9 MOVED the shape UP (the
  base's collapse rung became a WITNESS rung on the padded function; every
  below-stop rung identical). At the capped widths (n=11, s<=4; n=12,
  s<=2; both marked) the pads PRESERVED the rung verdicts row for row,
  with pad '11' at n=11 gaining one rung (ROSE, capped). No pad produced a
  cover or collapse where the base does not: zero DROP-direction moves
  across all measured cells.
- The verdict per pad type: identity pads ('0', '00'): the shape is
  preserved on the successful-decode class by the encoding itself, and the
  failed-decode completions STRENGTHEN the rows (MOVED-ROSE at 6-9,
  preserved-at-cap at 11-12). Structured pads: same shape, no collapse;
  the '1' pad at n=9 is the one exact-preservation datum (rung verdicts
  identical at s=1..10).
- Cost if wrong: low (a toy-encoding reading). Undoable: yes. Reversed by:
  any pad producing a DROP (a WITNESS rung lost to a cover/collapse on a
  padded function), or a failed-decode completion flipping 1->0 (asserted
  impossible by the encoding and not observed).

### Q76: a reduction from the ladder's NO side to NP not in P/poly?

**Verdict: no reduction is claimed; the record's own banked strength
statement is the reference point, and the toy-to-real direction binds at
three named places.** A read.

- The banked reference (Run 1101, verbatim): "STRENGTH STATED EXPLICITLY:
  the leaf's math content (SAT in no SIZE[poly]) is MATHEMATICALLY
  EQUIVALENT TO NP NOT IN P/POLY, STRICTLY STRONGER THAN P != NP (it
  implies P != NP; the converse NOT priced by anything banked); it is the
  record's OWN terminal condition - stronger than a generic restatement
  only in the certification obligations (explicitness, the certified norm,
  lineage arrival)."
- The field's anchor (read): Karp and Lipton, "Some connections between
  nonuniform and uniform complexity classes", STOC 1980: if NP is in
  P/poly then the polynomial hierarchy collapses to its second level. The
  equivalence the record banked is exact at the circuit strength and
  consistent with the field's standard reading.
- The toy-to-real direction's binding, precisely: the ladder's NO side is
  (a) per-width, not all-n (the all-n demand envelope is the record's own
  named unbought step); (b) DNF-side, not circuit-side (minDNF, cube
  families; the DNF-to-circuit lifting is unbought, and the proof-complexity
  wall above shows even proof systems cannot carry the DNF-strength
  statement in weak systems); (c) instance-certificates, not bounds (the
  receipts are checkable objects; the leaf's extra strength lives in the
  certification obligations). Any two of the three independently block the
  reduction today. So the ladder's NO side is NOT tight to NP not in
  P/poly: the leaf is (by the record's banked equivalence), the ladder is
  three gaps below the leaf.
- What the NO side IS tight to, at scope: the corridor's own certified
  tier ((24, 10), kernel-certified, budget-generic through
  CoveringLemma.minhit: one proof, every budget B <= 18): a per-width
  certificate family, whose strength statement is the corridor's, not the
  field's.

Reversed by: an all-n DNF-strength demand theorem landing (which would
collapse bind (a)), a DNF-to-circuit lifting instrument (bind (b)), or a
certificate family whose check is the leaf's own (bind (c)).

### Q77: can the ladder be composed with itself (a ladder of ladders) to amplify?

**Verdict: the composition operator exists and is linear; amplification
needs two unbought objects.** A design-level answer (Fig 12 :103-104's
level discipline).

- The banked composition data: the zero-pad lifts (+1 rung per lift; the
  pad lift cell at n=17 preserved tau = nu = 9 and m = 11 while n grew by
  one; Run 921's seven zero-pad lifts at w = 24); the n-uniform lift family
  (Run 1046's inventory: s <= 5 -> s <= 30 across widths 11..16, the lift
  KILLS-verified at every width); the killing_receipts composition (Run
  928's verdicts from the banked f through the banked machinery).
- The composition's shape at the toy scale: a settled rung's certificate
  becomes an atom for the next width's rung (Fig 12 :103-104). What this
  buys today is LINEAR growth: each lift adds one to the width and at most
  a constant to the tier. A ladder of ladders would need the tier to
  compose MULTIPLICATIVELY: minDNF over a product object at least the
  product of the rungs' tiers.
- What the amplification needs, named: (i) a PRODUCT OBJECT in the
  grammar: the toy encoding's AND token composes formulas, but the prefix
  decode reads only the first formula, so the grammar does not itself
  compose two rung objects into a wider instance; a product encoding would
  be an import (Fig 6 :23) or a new grammar; (ii) a COMPOSITION THEOREM:
  minDNF(product) >= minDNF(f) * minDNF(g) with a certificate-side checker
  composed from the two checkers (the K-pair's +1 composition is the
  banked precedent, and it is additive); (iii) the FIND side for the
  composed object (the completeness gate carries up).
- The figure-side warning, kept: more arrangements inside the closed set
  do not produce a seventh member (Fig 13 :116-118): composing rungs
  inside the toy grammar is arrangement, not a new kind; the amplification
  question is about the reach, and today's reach holds the linear lift.

Reversed by: a banked product instance whose tier multiplies (a measured
row, not a design), or a composition theorem landing in the corridor's
currency.

### Q78: the EXACT sense in which the ladder is "toy"

**Verdict: all three senses named; uniformity binds at the find side,
grammar binds the reduction, size is the demonstrated budget boundary.
None is incidental in the sense of removable; the sizes of their bite
differ.**

- SIZE (widths n <= 24, budgets s <= 10 as constants): status = the
  demonstrated scope, an unreachable-at-this-budget fact (Fig 8 :40-43:
  the remedy would be more search and census, not another atom). The
  record's own line: "s = 8 is a CONSTANT; the scaled cells do not approach
  the super-polynomial demand" (q71b_ladder.py's registration). Binds as
  the boundary of what is demonstrated; does not bind the translation's
  validity (the landing was measured AT these widths and carries to wider
  widths only as a scaling question, Q71).
- UNIFORMITY: status = BINDS, and it is the binding sense. The certificates
  are found by census (2^n); the translation landed CONDITIONAL on the
  presentation being already posed CNF-side ("DEC-COR'S INPUT SPEC
  REFINED (prime CNF + anchor + named predicate + oracle handle)" and "the
  pose layer's cost IS the census tier... DEC-COR's input is a cell ALREADY
  posed CNF-side", Run 1076); the find side sits ONE COMPLETENESS GATE
  above the check side (Run 1095), with FIND-NU the unbought core; the
  generator G is a definition-gap name flagged FRONTIER (Run 1101's
  17-name list). In the figures' terms: the habitat is enumerated, never
  composed (Fig 11 :43), and what the census finds at 2^n is not a method
  that crosses up (Fig 4 :22-23). This is the sense that keeps the
  separation unreal: a per-instance certificate family with no uniform
  find path is a substituted habitat's wiring (Fig 11 :70), not the
  generator the leaf demands.
- GRAMMAR (the toy encoding: the 2-variable prefix-free dense-padded code,
  the base parse f versus the variant f): status = real, and it binds the
  reduction (Q70) while it SURVIVED the check-side landing. The landing
  carried every banked verdict byte-matched across the presentation change
  (0 mismatches), and the predicate-relativity finding is banked as an
  input-spec refinement (the verdict is a fact about the (presentation,
  predicate) pair, so DEC-COR names the predicate per cell). But the
  grammar is exactly what blocks the toy-to-real lift (the restriction
  inequality, Q70) and exactly what makes the toy SAT_n's semantic content
  small (two-variable satisfiability) while its DNF complexity grows
  (s_top >= 27 at n = 12): the complexity lives in the grammar, which is
  the toy-ness.

One line: the ladder is toy by uniformity where it must find, by grammar
where it must reduce, and by size only where it has demonstrated.

## THE WORLD (secondary; each source read, verdicts kept separate)

1. Achlioptas, Chtcherba, Istrate, Moore, "The Phase Transition in 1-in-k
   SAT and NAE 3-SAT", SODA 2001 (pp. 721-722), plus the authors' posted
   full text. Prediction here: an ensemble satisfiability threshold,
   second-order. Relationship to the figures: no figure line governs
   ensemble thresholds; the paper's own closing ("There is no direct
   connection between the order of phase transitions and computational
   complexity") corroborates the suite's no-meeting verdict for Q73.
   Corroborates; the two stated threshold values differ between the
   abstract and the full text (a model-dependence reported, not averaged).
2. Molloy, "The Satisfiability Threshold for a Seemingly Hard Random
   Satisfiable Structure" (arXiv 1202.0042; 2012, revised 2018). Prediction:
   the known-threshold NP-complete ensemble family is small. Corroborates
   Q73's coverage statement.
3. Jackson and Servedio, "On Learning Random DNF Formulas Under the
   Uniform Distribution", Theory of Computing, vol. 2 (2006), pp. 147-172.
   Prediction: the random-DNF literature's home is learnability.
   Corroborates Q73's read that no random-DNF satisfiability threshold
   line exists in the sources read.
4. Karp and Lipton, "Some connections between nonuniform and uniform
   complexity classes", STOC 1980. Prediction: NP in P/poly collapses PH
   to the second level. Corroborates Run 1101's banked strength statement
   (Q76).
5. Beame, "Proof Complexity" (lecture notes, University of Washington),
   restating the standard consequence of the resolution-line lower bounds:
   resolution cannot prove natural formalizations of NP not in P/poly, in
   particular that SAT is not computable by a polynomial-size DNF formula.
   Prediction: the DNF-strength statement is proof-hard, not just unproven.
   Corroborates Q76's bind (b) and Q70's proof-side note.
6. Allender et al., "Minimizing DNF Formulas and AC Circuits Given a Truth
   Table" (the paper restates Masek's reduction and proves Min-DNF
   NP-complete, with the inapproximability conditional on NP not in
   quasipolynomial time). Prediction: exact DNF-minimization on a given
   table is NP-hard. Corroborates the instrument's cost profile (the
   per-rung MILP covers are an NP-hard core) and Q71's check-cost wall.
7. "On converting CNF to DNF", Theoretical Computer Science (publication
   date 2003-12-11 per the DOI record; read via the abstract). Prediction:
   the worst-case CNF-to-DNF conversion blow-up is near-total
   (dnfsize(n^c, n) = 2^(n - theta(...))). Corroborates the presentation
   gate's refusal logic (Q68) as the field's own shape.

No world source conflicts with a figure verdict. The world layer is
corroboration only; nothing above was decided by it.

## VERDICT (from the figures and the compute)

1. The landed translation PRESERVES the certificate's size (per instance,
   ratio 1.53 to 1.82 at the pairing-certificate cells; the q67 cells'
   larger ratios are the scan-receipt form's small denominator, marked,
   not averaged; the one table-scale presentation was refused by design).
2. The prime-CNF check side is NOT poly-cost in general: the actions are
   |P| + 2^(n-|T|) - 1 (exact at 9 of 9 K-pair cells), the deficit scan's
   bits are C(n, 0..nu) x m (exact at 6 of 6 cells); sub-table by x212 to
   x1,260 at the tested cells, exponential in the co-dimensions; the find
   side stays priced high.
3. No reduction in either direction is claimed; both shapes bind at named
   places (the grammar and the quantifier for toy -> real; the slice step
   and the certification obligations for real -> toy).
4. The instances can be poly-describable (demonstrated: m <= 41 clauses at
   the corridor cells); the scaling walls are the tier's growth law and
   the check cost at nu = Theta(n); the demonstrated pair is (24, 10).
5. The NO side implies nothing about the (1,s)-SAT or random-DNF
   thresholds: different quantity, different anchor; the threshold
   literature is quoted (SODA 2001 with its own two values reported; the
   random-DNF line is learnability).
6. PADDING: the separation shape preserves or strengthens under every
   pre-registered pad at every measured width; zero collapse-direction
   moves; the flips live entirely in the failed-decode class, all 0->1
   (the banked PadSlotAll form confirmed on its own scope).
7. The toy-ness: uniformity binds (the census find; the conditional
   landing; FIND-NU unbought; the generator a definition gap), grammar
   binds the reduction (and survived the landing), size is the
   demonstrated budget boundary.
8. Self-composition: the lift family is the banked composition (linear,
   +1 per lift); amplification needs a product object and a composition
   theorem, both unbought.

Cost if wrong: the suite's readings are per-instance and reversible; the
one expensive-if-wrong item is the poly-cost verdict (Q69), whose reversal
route is named (a poly-cost check protocol at tau, nu ~ n/2). Undoable:
yes throughout. Reversed by: the named refuters RS1-RS3, the per-question
reversal routes above, and any reproduced count disagreeing with its
banked pair (none did).

## THE RECOMMENDATION

1. The size-preservation table and the pad census bank as measured rows
   under PT-6; the translation's landing statement gains its missing
   half: the crossing preserved the receipt (Fig 4's round trip, metered).
2. Do not price any all-n or DNF-to-circuit step off this suite: those are
   the named binds, and no instrument here touches them.
3. The one follow-on this suite's rows point at, in the corridor's own
   currency: the FIND side (FIND-NU) remains the single gate between the
   landed check side and the record's priced-high half; Run 1095's
   branch (A) is the banked candidate crossing and nothing here changes
   its price.
4. The padding rows strengthen the encoding's standing datum: the
   PadSlotAll form holds on its declared scope, and the flip hazard it
   excluded lands on the strengthening side. If a Q68-class re-attribution
   or a corridor-form amendment ever re-opens the encoding floor
   (CANDIDATES.md's C9 falsifiers), this census is the first row to
   re-run.

## Unknowns and the searched closure (named, per LOCAL_PRACTICE 8)

- Not known: the growth law of s_top(n) beyond the banked rows (the n=10
  rung cap in this pass's fresh run sits five rungs short of the banked
  collapse rung 13; the banked floors at 12/14 stand and were not
  re-derived here). Searched closure: the record's banked instrument rows
  (Runs 183/816/1042/1066) and this pass's fresh rows at 6..12.
- Not known: any reduction in either direction between the toy ladder and
  a real separation (no instrument exists in the record for the grammar
  map; the shape is stated, the existence is open). Searched closure: the
  record's reduction-adjacent rows (Runs 1073, 1046, 1101) and the field's
  DNF-lower-bound literature as read.
- Not known: a random-DNF satisfiability threshold (searched in the
  threshold and learning literature as read; absence banked as a SEARCHED
  result, not proof of absence, Fig 8 :39).
- Not known: whether FIND-NU crosses (the record's own priced-high half;
  untouched here by the dependency-chain discipline, Fig 3 :22-23).

## Artifacts

- scripts/translation_scaling_compute.py (the registration frozen in the
  header before any measurement; three harness bugs caught and fixed
  before any verdict was read: an anatomy-key off-by-one, a MILP constraint
  shape, a decoder-arity mismatch; the failed early runs banked in the
  log).
- translation_scaling_out.json (this folder: the 16 per-instance rows with
  both encodings and both currencies, the per-pad per-width campaign rows,
  the reproduction-gate status, the walls anchor).
- Temp\opencode\translation_scaling_main.log (the unique log; 3,537 s of
  compute, one pass).
- TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
- No existing watson_* or posts file edited.

NO P=NP OR P!=NP CLAIM anywhere. Toy functions only; no circuit-class
claims; the filters remain filters; the kernel is the arbiter. Circle.
