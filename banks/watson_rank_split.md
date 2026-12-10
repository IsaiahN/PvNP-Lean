# WATSON RANK SPLIT SWEEP: PT-8's PRICED FOLLOW-ON, FIRED AND ADJUDICATED

Mode: **grounded, specified, general**. Grounded: the ladder rows are the
record's banked CERT/floor measurements (measure_ladder_691113_out.json,
byte-checked in PT-8), the function is the banked toy encoding
(run177_toy_witness.py, census-asserted per width), and the instrument's
validity is settled by exact arithmetic certified in this pass. The
computed values are candidate until the grounds check them; two grounds
did check them, and both refused. Date: 2026-12-10.

THE RESIDUAL THIS LOOP ENTERS FROM (C5: no pass begins from a fresh
place): PT-8 (watson_pt8_techniques.md) closed its programme verdict with
one live edge PRICED NOT REFUSED: "K4's split sweep ... does a split
exist at which rank(SAT_n) meets the ladder's CERT rows?" PT-8's K4 had
computed the rectangle-rank bound at ONE declared split only (the median,
Alice = first ceil(n/2) coordinates), landing at rank 19 at n = 13
against the banked floor minDNF >= 17, and had banked that as a floor
amendment. The sweep was priced, unfired. This pass fires it.

---

## LOOP 1 (SEARCHED, asked first, A3)

The closure searched = the banked record on disk: watson_pt8_techniques.md,
pt8_techniques_out.json, measure_ladder_691113_out.json, scripts/
pt8_techniques.py, run177_toy_witness.py, and the record's transfer file.
Result: the split space was searched and the median split is the ONLY
split point anywhere in the banked record; no sweep row exists. The
absence is banked (PT-8 K4's own falsifier row names the sweep as priced
and unfired). The question is live, not refuted (Fig 8 :39).

## LOOP 2 (the split space's structure, stated BEFORE the draws; then the pre-registration)

**The split space, stated honestly.** A split is an ordered pair (A, B)
partitioning the n variables; the communication matrix M_f(A,B) is the
2^|A| x 2^|B| 0/1 matrix with entries f(x_A, x_B). Rank-invariant
symmetries: (i) the A/B swap (transpose of M); (ii) relabeling variables
within A or within B (row/column permutations); (iii) bit-complementing
one variable on one side (row/column permutation). So the rank is a
function of the 2^(n-1) unordered partitions. THE SWEEP IS THEREFORE
COMPLETE, NOT A SUBSAMPLE: all 2^n ordered subsets A were enumerated at
every width n = 6..14 (32704 matrices), which covers every unordered
partition and checks the swap symmetry empirically. The claimed
"monotone under refinement" was ALSO committed as a pre-registered
prediction and was REFUTED by the run (below); with monotonicity dead,
no subsample rule could ever have been valid, and the complete
enumeration is what makes this pass's close airtight.

**The pre-registration, committed BEFORE any number was read (C2, Fig 5
:65-66), verbatim from scripts/rank_split_sweep.py:**

- P1 refinement monotonicity: zero violations at every width.
- P2 the sweep reproduces PT-8's banked median ranks
  (1,2,3,7,8,10,14,19,22 at n = 6..14) byte-exactly; a mismatch refuses
  the run.
- P3 no meet at any CERT width n >= 8 (8/9/10/11); meets possible only
  at n = 6/7 where the CERT minDNF is 2/3.
- P4 n = 13's certified max rank lands in the integer range [19, 26].
- P5 n = 14's certified max rank stays below the floor value 33.
- P6 every argmax split is balanced (|A| = floor(n/2)).

## LOOP 3 (the sweep: one light compute pass, 5.1 minutes wall clock)

scripts/rank_split_sweep.py; log Temp/opencode/rank_split_sweep_compute.log;
out rank_split_out.json (every per-split reading banked, none deduped or
erased). Certification: GF(2) rank exact everywhere (integer elimination);
real rank via SVD, and wherever the SVD value exceeded the GF(2) value or
threatened a meet, the real rank was certified exactly by fraction-free
Bareiss elimination (6484 certifications across the pass, ZERO refusals:
every SVD reading survived exact certification).

**Caught during the pass (A8's refutations are the deliverable):**

1. A construction bug was caught by P2's own ground on the first run: a
   spread-index cache keyed without n leaked n = 6's row weights into
   n = 7 (the median byte-check refused the run at n = 7). Fixed; the
   pass was re-run from scratch (Fig 6 :42-43: the banked median ranks
   were the pre-existing term that refused).
2. P1 is REFUTED. Refinement monotonicity is FALSE for this function and
   in general: the sweep logged 24 violation pairs at n = 6, rising to
   55985 at n = 14 (a violation = a parent split whose rank EXCEEDS its
   child's). The shape is the XOR-flavored one: for f = x1 XOR x2 the
   split A = {x1} has rank 2 while the refined split A = {x1,x2} has
   rank 1. The claimed proof was wrong: M_{A,B} is not a submatrix of
   M_{A+{v}, B-{v}} (it is only its v = 0 COLUMN half), so no monotone
   relation holds in either direction. Consequence: the maximum over
   the split space is NOT pinned to the balanced splits by any theorem,
   and only the complete enumeration can find it.

**THE SWEEP'S RESULTS (per width; verdicts kept separate, never averaged,
A4/D4):**

| n | ladder row | median rank (P2 byte-check) | max rank GF(2) | max rank SVD | certified max | argmax sizes | parity-split rank | mono violations | transpose violations |
|---|---|---|---|---|---|---|---|---|---|
| 6 | CERT 2 | 1 OK | 2 | 2 | 2 | 1..5 | 2 | 24 | 0 |
| 7 | CERT 3 | 2 OK | 3 | 3 | 3 | 2..5 | 3 | 84 | 0 |
| 8 | CERT 6 | 3 OK | 6 | 6 | 6 | 3..5 | 5 | 388 | 0 |
| 9 | CERT 10 | 7 OK | 9 | 9 | 9 | 4,5 | 8 | 1005 | 0 |
| 10 | CERT 13 | 8 OK | 13 | 13 | 13 | 4,5,6 | 10 | 2269 | 0 |
| 11 | CERT 21 | 10 OK | 18 | 18 | 18 | 5,6 | 15 | 5247 | 0 |
| 12 | floor >= 28 | 14 OK | 25 | 25 | 25 | 5,6,7 | 23 | 11709 | 0 |
| 13 | floor >= 17 | 19 OK | 37 | 37 | 37 | 6,7 | 33 | 25839 | 0 |
| 14 | floor >= 33 | 22 OK | 54 | 55 | 55 | 6,8 | 48 | 55985 | 0 |

Readings per width, each kept its own:

- P2 CONFIRMED at every width: the median ranks reproduce PT-8's banked
  values byte-exactly (the matrix construction is the same object PT-8
  measured; falsifier (ii) of PT-8's K4 is discharged).
- Transpose invariance: ZERO violations across all swap pairs at every
  width (the symmetry structure holds).
- The maximum-over-splits rank is FAR above the median split at the
  larger widths: n = 13 gives 37 against the median's 19; n = 14 gives
  55 against 22. PT-8's median split was a poor point in the space, not
  its structure.
- The per-size profiles are symmetric around the balanced size
  (transpose invariance made visible) and rise roughly by doubling
  (1, 2, 4, 8, 16) before saturating: e.g. n = 14's profile is
  1,2,4,8,16,32,54,54,54,32,16,8,4,2,1 over |A| = 0..14.
- The parity split (even vs odd string positions) is a strong simple
  split: rank 33 at n = 13 (vs max 37) and 48 at n = 14 (vs max 55).
- Real rank strictly exceeds GF(2) rank at many splits (8 at n = 10,
  18 at 11, 116 at 12, 492 at 13, 818 at 14), every excess Bareiss-
  certified: PT-8's median-split equality of the two ranks was a point
  coincidence, not a law.
- P4 REFUTED (certified max at n = 13 is 37, outside [19,26]); P5
  REFUTED (55 at n = 14 is not below 33); P6 REFUTED (the n = 14 argmax
  certified splits sit at sizes 6 and 8, not at the balanced 7; the
  n = 6 argmax spans sizes 1..5).
- Under the sweep's committed instrument (minDNF >= rank(M)), the raw
  readings gave MEETS at n = 6 (2 = 2), n = 7 (3 = 3), n = 8 (6 = 6),
  n = 10 (13 = 13), and floor-row meets at n = 13 (37 >= 17) and n = 14
  (55 >= 33); no-meet at n = 9 (9 < 10), n = 11 (18 < 21), n = 12
  (25 < 28). Every one of those meets was at stake on this pass's
  numbers, so the instrument itself was derivation-checked before any
  meet was banked. That check is the next loop.

## LOOP 4 (the instrument certification: the rank chain derivation-checked; the run's central refutation)

PT-8's K4 chain was a DERIVED claim, not a quoted theorem: "a cover by k
1-rectangles has M <= sum of k 0/1 rank-1 indicators, so rank(M) <= k
over any field, giving minDNF >= rank(M) at any split." The step from an
entrywise inequality to a rank inequality is INVALID (rank is not
monotone under entrywise <=; the zero matrix is below everything). A
DNF's terms COVER the 1s and may overlap, so M is not the exact sum of
the terms' indicators, and no rank bound follows.

**The counterexample, certified by exact arithmetic
(scripts/rank_split_verify.py; log Temp/opencode/rank_split_verify.log):**
f = x1x2 OR x3x4 on {0,1}^4.

- minDNF(f) = 2: the two terms compute f exactly, and NO single subcube
  computes f (all 81 subcube patterns checked exactly; the ON set of 7
  points is not a subcube).
- At the split A = {x1,x3}, B = {x2,x4} the communication matrix is
  rows: 0000, 0011, 0101, 0111; its rank is 3 over the reals (Bareiss,
  exact) and 3 over GF(2).
- 3 > 2: **minDNF >= rank(M) is FALSE in general.** Every rank "meet"
  from Loop 3 is VOID as a bound, and PT-8's K4 rank column, PT-8's
  "sharpest instrument" reading, and PT-8's n = 13 floor amendment
  minDNF(SAT_13) >= 19 are RETRACTED (A8; the retraction is the
  deliverable). The banked ladder floor minDNF(SAT_13) >= 17 STANDS: it
  came from the ladder's own rungs, independent of the rank.

**The corrected theorem (derived and certified in the same pass):** an
s-term DNF satisfies f = 1 - PROD_t (1 - T_t) as 0/1 functions; the
expansion has at most 2^s terms, each a product of subcube indicators,
and a subcube indicator is a rank-1 rectangle at EVERY split; so
rank(M_f(A,B)) <= 2^s, i.e. **minDNF(f) >= ceil(log2 rank(M_f(A,B)))**
at every split. The cap held on the counterexample (3 <= 2^2 = 4) and
the corrected bound is consistent with every banked CERT row and floor
at every width.

**THE ADJUDICATION (arm (b) of the pre-registered fork, under the
corrected instrument):** the corrected per-width bounds are
ceil(log2 2/3/6/9/13/18/25/37/55) = 1, 2, 3, 4, 4, 5, 5, 6, 6 at
n = 6..14, against the ladder rows 2, 3, 6, 10, 13, 21 (CERT) and
28, 17, 33 (floors). **NO MEET EXISTS AT ANY SAMPLED SPLIT AT ANY
WIDTH under the valid instrument.** The rank instrument's ceiling, at
its best split over the ENTIRE split space (complete modulo the proved
symmetries), sits 2x to 5.6x below the ladder at every width. The
question closes honestly: the sweep's landing is that the
rectangle-rank instrument, correctly stated, is one of the WEAKER
classical instruments on this function, not the sharpest; PT-8's
comparative story inverted on certification.

**The honest scope (Fig 8 :39, Fig 9 :44):** the close is complete over
the split space at n = 6..14 modulo the three proved rank-invariant
symmetries; it says nothing about n >= 15, nothing about other
field-based measures (nonnegative rank, rank of derived matrices), and
nothing about the AREA instrument (the ON-count over the max
1-rectangle area), which is valid and was computed by PT-8 at the
median split only. Those are named, not claimed.

## LOOP 5 (the rows: four-column shape; PT-8's verdict updated)

| # | the claim | what it consumed | the measured result | falsifier |
|---|---|---|---|---|
| R1 | The rank sweep is complete over the split space at n = 6..14 (all 32704 ordered splits; the 2^(n-1) unordered partitions up to the three proved rank-invariant symmetries, transpose checked with zero violations) | the banked truth tables (census-asserted), the byte-checked median ranks | certified max ranks 2,3,6,9,13,18,25,37,55; per-size profiles symmetric and near-doubling; parity-split ranks 2,3,5,8,10,15,23,33,48 | a byte error in the matrix construction (guarded by the P2 median byte-check, which refused and re-ran once); any width n >= 15 (out of scope, stated) |
| R2 | Refinement monotonicity (PT-8-adjacent structure claim, pre-registered as P1) | all parent-child split pairs at every width | REFUTED: 24 to 55985 violation pairs; the XOR counterexample shape; the claimed submatrix proof was wrong (M_{A,B} is only the v = 0 column half of the refined matrix) | none needed: the run's own exhaustive pair check is the refutation; any monotonicity proof would have to explain the 55985 measured violations |
| R3 | The instrument minDNF >= rank(M) at any split (PT-8 K4's derived chain) | PT-8's derivation, derivation-checked | REFUTED by exact counterexample: f = x1x2 OR x3x4 has minDNF = 2 (no 1-term DNF among all 81 patterns) and rank 3 (reals, Bareiss exact; GF(2) exact) at split ({x1,x3},{x2,x4}). PT-8's K4 rank column, its "sharpest instrument" reading, and the n = 13 floor amendment minDNF(SAT_13) >= 19 are RETRACTED. The banked floor >= 17 stands | a proof that the counterexample's rank is 2 or its minDNF is 3 (both are exact-arithmetic certifiable and neither holds) |
| R4 | The corrected instrument: minDNF >= ceil(log2 rank(M)) at any split, hence minDNF >= ceil(log2 max-over-splits rank) | the sweep's certified max ranks + the 2^s expansion | corrected bounds 1,2,3,4,4,5,5,6,6 at n = 6..14 vs ladder 2,3,6,10,13,21,28,17,33: NO MEET at any width; the ladder sharper by 2x to 5.6x | any width where ceil(log2 certified max rank) reaches a ladder row (the sweep is complete at n <= 14, so this falsifier needs n >= 15 or a new ladder row) |
| R5 | The function's matrix structure (findings, not bounds): the max-over-splits rank grows like ~2^(n/2) x 0.3-0.45 (55/128 at n = 14, 37/64 at n = 13, 25/64 at n = 12); real rank exceeds GF(2) rank at many splits (all Bareiss-certified); the parity split is near-optimal | the sweep's per-split readings (all banked in rank_split_out.json, nothing erased) | the findings as stated | any per-function rescue claim ("rank <= minDNF holds for SAT_n at every split") is OPEN: the sweep's data never contradicts it at a CERT width (max rank = minDNF exactly at n = 6,7,8,10), but no theorem supports it and the general bound is false; treat the equalities as unexplained structure, not as bounds |

**PT-8's verdict, updated (the record reads this alongside
watson_pt8_techniques.md; that file is NOT edited):**

PT-8's programme verdict ("the ladder is the sharper instrument at every
width where it has paid; the classical techniques' direct route to an
all-n demand theorem closes at this cost line") SURVIVES, and is now
STRONGER and simpler: after this pass's certification, NONE of PT-8's
computed instruments was ever as strong as PT-8's K4 row claimed. The
rectangles/rank arm of PT-8's table is void as a bound (its exact Cov_1
and greedy-fooling rows SURVIVE: minDNF >= Cov_1 and C_1 >= fooling-set
size are valid; the Khrapchenko, Nechiporuk and GF(2)-degree rows
survive on their own theorems). PT-8's one floor increment (minDNF(SAT_13)
>= 19) is RETRACTED; the standing floor is the ladder's own
minDNF(SAT_13) >= 17. PT-8's priced edge is now SPENT: the split sweep
was fired, the complete space was searched, and the corrected
instrument meets nothing. The live edges this pass leaves PRICED, not
refused: (i) the AREA bound sweep (|ON| over max 1-rectangle area:
valid, computed by PT-8 at the median split only); (ii) PT-8's K1
Khrapchenko max-over-subsets search (untouched); (iii) the open
per-function question of whether SAT_n's rank stays <= minDNF at every
split (the four exact equalities at n = 6/7/8/10 are unexplained
structure).

Cost if wrong: one read plus two light compute passes (5.1 min + the
certification pass). Undoable: yes, every row is re-walkable from
rank_split_out.json and the two logs. Reversed by: a valid proof of
minDNF >= rank(M) that explains the certified counterexample (none can
exist; the counterexample is exact arithmetic), or a corrected
recomputation landing at or above a ladder row under a VALID instrument.

---

## THE FULL CENSUS (all fifteen figures, each quoted verbatim and applied or marked silent; A1)

| Figure | governing line (verbatim) | how it applies here (or: silent) |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." | One question, one slot: the split space at each width is its own reading; the nine width verdicts are banked separately and never pooled into one density or one average. |
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | No "the ranks average 18.7" line exists anywhere in this pass; the meet check is per width, per row. |
| Fig 1 | :25-27 "coverage, and compression achieved / predicates minted, and credibility accrued / They are frame-internal. A frame cannot score itself with a quantity it also produces." | The sweep's own ranks never certify the sweep; the grounds that refused things are the banked median ranks (P2), the banked CERT rows, and the counterexample's exact determinant arithmetic. |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." | The anchor is the banked ladder row set plus exact arithmetic. The anchor did not move under this pass's preferences: the pass wanted a meet (PT-8 priced it as the live edge) and the certified arithmetic took the meets away. |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence. ... Independence is what makes agreement mean something." | The instrument certification is a frame independent of the sweep: a 4x4 determinant derivation against a 32704-matrix enumeration. They agree that no valid meet exists, and they share no code path. |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | The sweep and the certification were deliberately kept separate passes with separate logs; the meets were never allowed to stand on the sweep's own output alone. |
| Fig 3 | :20-21 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step that cannot use it." | The order was: function banked -> ladder rows banked -> instrument stated -> sweep -> instrument certified -> verdict. The certification came BEFORE any meet was banked, because a meet banked on an invalid instrument would be a reading taken below the break. |
| Fig 3 | :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." | PT-8's n = 13 "floor sharpened" reading was exactly this: a reading taken below the break (an invalid derivation upstream). It is retracted here, not softened. |
| Fig 3 | :27 "A link with no instrument is not a link that works. It is a link nobody has looked at." | The split dimension of the rank bound was the uninstrumented link. It is now instrumented and its reading is banked. |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." | What lands is the method row (complete-split-space enumeration + certify-the-instrument-before-banking), not a recording of one pass's numbers. |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up." | The gap between the corrected bound (log2 rank) and PT-8's claimed bound (rank) is the honest report of what the invalid step was pretending to buy. |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting." | The census asserts, the P2 byte-check, the transpose check and the monotonicity pair check were the guards; two guards fired and stopped the pass rather than letting a wrong number through. |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly." | The corrected theorem (rank <= 2^s) costs two lines to state and explains the whole sweep's consistency at once; PT-8's invalid chain explained one table and cost a retraction. |
| Fig 5 | :65-66 "make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a residual like anything else. ... Committing a prediction before a run is this, already working." | P1-P6 were committed before any number was read; five of six were refuted by the run, and the run's verdict went against the shape the programme priced. Direction checked (C2); the refutation is banked, not buried (A8). |
| Fig 6 | :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." | The bound that moved (the retraction + the corrected theorem) moved on contact with exact arithmetic outside the record's closure, not by re-searching the record. |
| Fig 6 | :28-31 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Neither answer tells you much about the other." | INWARD (this pass): sharpen the rank instrument in the record's own terms; the corrected log2 form is that sharpening. OUTWARD (priced, not read against it): whether another frame (nonnegative rank, fractional covers) holds a stronger VALID per-function cover bound. |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted." | Three refusals banked (the stale cache, the monotonicity claim, the minDNF >= rank chain); nothing erased: rank_split_out.json keeps every per-split reading including the pre-registration as committed. |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | This room differs from PT-8's (a complete enumeration where PT-8 took one declared point) and matched the residual PT-8 surfaced (the priced split question). |
| Fig 7 | :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff, the ground's pressure on the room." | Fidelity: the P2 byte-check pins this pass's matrices to PT-8's. Ground pressure: the exact-arithmetic certification refused two of the pass's own would-be results. |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | "No meet exists" is scoped to: the valid instrument, the complete split space, n = 6..14. It is not "the rank can never bound SAT_n's DNF size". |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The original sweep was unreachable-at-budget for PT-8 and was fired here at its price. The outward reads (nonnegative rank, fractional covers) are priced next loops, not claims of absence. |
| Fig 8 | :51-52 "Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them" | The corrected theorem was derived here, not imported; its provenance (the 2^s expansion) is written in Loop 4 and distinguishable from PT-8's adopted chain. |
| Fig 8 | :53 "Residual first, frame second." | The residual (does a split meet a row) was described and pre-registered before the enumeration frame was built. |
| Fig 9 | :4-5 "First: is there a fact here? Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | The question was one well-formed question per loop: the sweep loop, then the instrument-certification loop when the meets became bankable. No bundling. |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." | The no-meet close names its searched closure exactly (the split space at n <= 14) and stops there. |
| Fig 9 | :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | The census asserts and byte-checks were filters. The verdict witnesses are the CERT rows and the counterexample's exact arithmetic. |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." | The Bareiss/GF(2) certifications and the counterexample are checkers that cannot reconstruct the sweep's claim from the sweep's own outputs; they derive from the definition of the function. |
| Fig 10 | :45-46 "It does author conventions ... A convention makes no claim about the world" | The variable-indexing convention and the median-split convention are declared conventions; this pass's conclusions do not depend on them (transpose symmetry with zero violations; the counterexample is convention-free). |
| Fig 10 | :61 "standing is a stake that survives the outcome it was earned on." | PT-8's n = 13 amendment was earned on an invalid derivation, so it carries no standing and is retracted; the ladder floors' standing is untouched. |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record." | PT-8's K4 row was legitimately reached and wrong; this pass's retraction is the correction the ground required. |
| Fig 11 | :40 "A system cannot be made more capable by improving the agent in isolation. An improvement that does not change contact changes nothing, however much it improves." | The pass changed contact (the rank instrument now touches the complete split space and exact certification), not the ladder's measurement. |
| Fig 11 | :43 "The habitat is enumerated, never composed." | The split space was enumerated (32704), not composed into a super-instrument; no blended bound exists in this document. |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | The toy-width enumeration proves the instrument's wiring on this function; it makes no capability claim about SAT at scale. |
| Fig 12 | :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording." | The invalid chain was exactly the missing bond: PT-8 recorded the ingredients (rank values, CERT rows) and dropped the derivation bond between them. The retraction restores the bond. |
| Fig 12 | :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. ... Summing them into one figure is the error this names, not the fix for it." | The rank values (bits, the description's reading) and the certification passes (actions, finding out whether it holds) are held apart; the meet claims died in the second currency. |
| Fig 13 | :115-118 "The set is closed. The arrangements are not. That gap is why import exists." | The instrument set (rank at a split) is closed for this pass; the arrangements over it (area sweeps, nonnegative rank, other fields) are the priced residue for the next loops. |
| Fig 13 | :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence" | The honest close: the split sweep is banked as a completed search with a no-meet verdict under the valid instrument, with the unexplained equalities at n = 6/7/8/10 named as lacking an explanation. |
| Operators | :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." | The invalid chain is not an argument this record is missing; it is a claim that was made and is now refused. The corrected bound is the claim that HAS been made, with its derivation. |
| Symbols | (definitions) "|phi| its cost ... charges the atoms and the bonds between them" | The pass's price: one enumeration pass, one certification pass, both logged; the retraction's cost (a retracted floor amendment) is stated, not hidden. |

No figure line was strained to fit; no two width verdicts were averaged;
every silent entry would be a finding, and none was needed: every figure
had an application here.

---

## WHAT IS NOT KNOWN, AND THE CLOSURE SEARCHED

- Not known: minDNF(SAT_n) at n >= 12 beyond the banked floors (>= 28 at
  n = 12, >= 17 at n = 13 with the rank-19 amendment RETRACTED, >= 33 at
  n = 14). This pass's corrected instrument adds nothing to those rows.
- Not known (surfaced, priced, not fired): whether SAT_n's rank stays
  <= minDNF at every split at every n (the sweep's data never
  contradicts it at a CERT width, and max rank = minDNF exactly at
  n = 6, 7, 8, 10; no theorem supports it and the general bound is
  false). Whether the AREA instrument sweeps to a meet (valid,
  PT-8-computed at the median only). Whether a stronger VALID
  per-function cover bound lives in another frame (nonnegative rank,
  fractional covers): an OUTWARD read, priced.
- Not claimed: anything about circuits at scale, anything asymptotic,
  anything about P vs NP. Every number in this document is a
  formula/DNF-size statement about the toy function SAT_n at toy width
  n <= 14 (the banked encoding's own honest scope).
- Closure searched: the banked record on disk for a prior split-sweep
  row (none; Loop 1), and the PT-8 K4 derivation for validity (found
  invalid; Loop 4).

## Sources

- The record: run177_toy_witness.py (the banked encoding, exec'd head
  verbatim); measure_ladder_691113_out.json (the banked CERT/floor
  rows); watson_pt8_techniques.md (the priced edge, the median-split
  ranks, the K4 chain under certification); pt8_techniques_out.json
  (the median-split computed table).
- The instrument's communication-side statement, as quoted in PT-8 Loop
  2(d) and carried verbatim: R. Rao's McGill "Notes on Communication
  Complexity", Proposition 1.5 ("D(F) >= log rank M_F"); M. Goos,
  S. Kiefer, W. Yuan, ECCC 2022/015 (rectangles and cover numbers);
  M. Goos, T. Pitassi, T. Watson, ECCC 2015/050 (the DNF/
  nondeterministic-decision-tree identification). The rank-as-minDNF
  chain was THIS record's own derivation and is now refused; the
  corrected 2^s cap is derived in this pass (Loop 4).

New artifacts: watson_rank_split.md (this document), rank_split_out.json
(every per-split reading plus the instrument certification, nothing
erased), scripts/rank_split_sweep.py, scripts/rank_split_verify.py,
Temp/opencode/rank_split_sweep_compute.log, Temp/opencode/
rank_split_verify.log. NO existing watson_*/posts/Lean file was edited;
TETHER_VPVNP_TRANSFER_RECORD.md was NOT written.

NO P=NP OR P!=NP CLAIM. The filters remain filters. Circle.
