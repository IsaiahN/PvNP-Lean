# WATSON PASS: THE CANDIDATE-FAMILY EXAMINATION (Route A)

Run-class: the circularization converted from a priced generality (Run 1272) into a named, examined object.
Mode: **grounded** (per-technique verdicts settled by published theorems + banked record rows; the family's own faces banked at measurement scope). A7 held.

## SEARCHED (first, A3)

- Record closure searched: no candidate-family row exists. Run 1272 banks the circularization as a GENERALITY ("a fixed arbitrary F IS an arbitrary NP search instance") with no F named and no technique run against a definition. The absence is banked; this pass fills exactly that slot.
- The examination EXPECTS the collapse. Its value is the SPECIFIC FORM banked: which face each technique fails at, for this family. EF-F3 governs.

## Direction check (C2, pre-registered BEFORE the definition)

The sought shape was made an ordinary term before the definition: the deliverable is a per-technique face map (condition / family face / verdict), refusable row by row. The frame's preference ("the family resists formalization") is stated so it can accrue residual: branch (b) below is the live refusal channel - if a technique APPLIES and proves hardness, that row banks immediately and the preference is refuted by the same test. B8/C2 held.

## The falsifiers (stated first)

- **EF-F1**: a technique's failure claimed without its EXACT condition named. Per technique below: the condition, the family's face, the verdict. No failure without a named condition.
- **EF-F2**: the family defined loosely. The definition below is exact: fixed function, fixed threshold, exact relation. No hand-waved family.
- **EF-F3**: the collapse read as a hardness proof. REFUSED on sight: the collapse is a LIMITATION MAP, never a proof. No P=NP or P!=NP claim anywhere; P VS NP: OPEN.

## Branch table (stated first)

- (a) ALL techniques fail at NAMED faces -> the collapse's form banks as the family's limitation map. EXPECTED.
- (b) a technique APPLIES -> the face named; if it proves hardness for the family, THAT IS A MAJOR EVENT: main session notified immediately, row banked as the first candidate-family hardness result, NEVER claimed as P!=NP.
- (c) the family's definition ITSELF blocks (faces too thin) -> the honest face.

## STEP 1: THE FAMILY'S EXACT DEFINITION (EF-F2)

**The environment.** For each n, fix phi_n: a concrete 3-CNF over variables x_1..x_n with m(n) = 4.26n clauses, drawn once from the planted-solution ensemble with planted assignment sigma_n (seed fixed; the construction is exactly computable and its description travels). The environment is FIXED per n: no co-evolution, no re-sampling at solve time.

**The fitness.** F_n: {0,1}^n -> {0..m(n)}, F_n(x) = number of clauses of phi_n satisfied by x. (Max-3-SAT fitness. Chosen over leading-ones because leading-ones is poly-solvable by greedy - a trivially easy family would produce a degenerate map and would fail the corridor's own shape; the SAT-landscape fitness is the family Run 1272 itself names, made concrete.)

**THE SEARCH FORM (primary - the corridor's own shape).** The one-way relation, exact:

    R_SAT(n) = { (specification, witness) : witness = x in {0,1}^n with F_n(x) = m(n) }

Given the specification (phi_n, m(n)), OUTPUT x with phi_n(x) = TRUE. The two faces:
- the CHECK face: given x, verify F_n(x) = m(n) in O(m(n)) time. Cheap. (Fig 10 :42-43's soundness condition: the checker cannot produce what it checks cheaply.)
- the FIND face: produce x from the specification alone. This is 3-SAT on phi_n. Expensive at the tested band.

This is exactly the corridor's 15.6x find/check asymmetry (Run 1161) as a relation rather than a ratio, and exactly Run 1272's "find a genome achieving a fitness target" with the environment fixed.

**THE DYNAMICS FORM (defined, examined secondarily - evolution's own shape).** The generation operator G_F: a population (multiset of genomes) maps to the next population by selection proportional to F_n and mutation/crossover at a fixed rate. The one-way relation:

    R_F(n, g) = { (pop, transcript) : transcript certifies gen reachable from pop within g applications of G_F }

Each step of a transcript is poly-checkable in population size and n; the hardness face is whether a transcript (the lineage = the receipt, Run 1271's protocol) is checkable cheaper than it is produced. Defined so the dynamics form cannot be claimed undefined; examined secondarily because its hardness face reduces through the search form's threshold face at t = m(n).

**The measure clause (named now, because T4 forces it).** The family's only admissible average is over the planted ensemble (the named non-uniform measure), never over all functions. This clause is a consequence of T4 below, pre-banked here as part of the definition.

## STEP 2: THE TECHNIQUE CHECKLIST (per technique: condition, family face, verdict)

**T1 - NATURAL PROOFS (Razborov-Rudich 1997).**
- Condition (exact): a proof technique for hardness is "natural" if it works through a property C_n that is (1) LARGE: C_n contains at least a 2^{-O(n)} fraction of the relevant functions; and (2) CONSTRUCTIVE: membership in C_n is poly-time decidable. RR97: under the existence of strong pseudorandom function families, no natural property can prove super-polynomial circuit lower bounds for the PRF functions - so a natural proof of the family's hardness would itself yield a distinguisher against the family.
- Family face: the corridor's census fields (the nine Tier-1 punctured fields, Run 1227's banked instrument) ARE poly-checkable predicates over the family's carriers: the instrument set is constructive BY CONSTRUCTION. Largeness over the all-functions population is UNMEASURED - the record's own density rows (the 2.56%-class lesson, A4) are over the record's carrier population, a different population, never averaged.
- Verdict: **BLOCKED-FOR-TECHNIQUE, at the CONSTRUCTIVITY face.** Any census-grade separating field is exactly the object RR97 bars from being the hardness proof: the corridor's own instrument sits on the barred face. Largeness is not the failing face for this family (it is merely unmeasured); the failing face is that the family's only available test instruments are constructive. Technique-limitation grade (Run 1113's scope, Run 1266's point-1). Never read as unprovability.

**T2 - RELATIVIZATION (Baker-Gill-Solovay 1975).**
- Condition (exact): a proof technique relativizes if it survives the passage to relativized worlds P^A vs NP^A. BGS75 exhibit an oracle A with P^A = NP^A and one with P^A != NP^A, so any technique whose argument carries through oracle relativization cannot decide the unrelativized question for the content it bounds.
- Family face: the CHECK face survives trivially (a finite check of a finite object; no oracle construction touched - Run 1113's C-face). The HARDNESS face does not: an oracle world can make the family's find face easy while the unrelativized find face stays plausibly hard (Run 1113's X-face killed-by-BGS75, realized by a PSPACE-complete oracle).
- Verdict: **CHECK SURVIVES / HARDNESS KILLED-BY-BGS75.** The failing face is the hardness claim itself: no relativizing argument can establish the family's one-wayness. The check face banks (a (b)-shape certificate row that relativizes), the hardness face blocks.

**T3 - ALGEBRIZATION (Aaronson-Wigderson 2008).**
- Condition (exact): a technique algebrizes if it survives oracles agreeing with A on most inputs but differing on low-degree algebraic extensions of A's points.
- Family face: Run 1113 names the exact bite for the machinery: stage 3's EXACT-ZERO REALIZATION TEST needs the algebraic closure of the low-degree extension and cannot have it inside a bitwise-only composition. For the family: the census predicates are bitwise pointwise tests of F_n's values; an algebrizing adversary replaces pointwise fitness evaluations with their low-degree extension, under which the solution-isolation property of the planted family is NOT preserved (the LDE of the satisfying-assignment indicator is dense).
- Verdict: **KILLED AT THE NAMED FACE** - the same stage-3 exact-zero face Run 1113 banks for M. The family's certificates ride the check face (survive); the machinery's hardness route blocks at the algebraic closure step.

**T4 - NO-FREE-LUNCH (Wolpert-Macready 1997).**
- Condition (exact): for finite search spaces X, Y and algorithms that do not re-sample points, ALL search algorithms perform IDENTICALLY when performance is averaged UNIFORMLY over ALL functions X -> Y. ("Any two optimization algorithms are equivalent when their performance is averaged across all possible problems" - Wolpert-Macready's 2005 restatement.)
- Family face: the OWF definition requires hardness ON AVERAGE over the family. At the uniform all-functions average, the family's one-wayness is FALSE BY THEOREM: random functions are as findable as anything (uniform random fitness functions are easy to satisfy at threshold ~ m/2 + O(sqrt m), and no algorithm beats another on the average). This is Run 1272's obstruction, now at the family's exact face.
- Verdict: **REFUSED-AT-THE-AVERAGE-FACE.** The uniform average is the one face where the family's one-wayness is false by theorem. Consequently the family's formalization MUST carry a named non-uniform measure - the planted ensemble, the measure clause above - and ALL remaining hardness burden sits on that named measure, which is unmeasured at all-N (band-scoped only, Runs 1231/1263's shape). Evolution's dodge (Run 1272: the environment is non-uniform and co-evolving) is exactly the refusal of this face.

**T5 - BLACK-BOX LOWER BOUNDS (Levin's universal search framework, 1973).**
- Condition (exact): Levin search solves inversion problems within a multiplicative constant (plus a linear additive term) of the OPTIMAL algorithm - where optimality is measured over algorithms with BLACK-BOX access to the function (fitness-query access only). Black-box lower bounds are statements about query complexity against an oracle for F.
- Family face: F_n is a WHITE-BOX object - the clause list of phi_n is given and explicitly computable. The black-box model binds only the black-box FACE of the family: an algorithm restricted to querying F_n's values. On that face a query-count separation exists in principle (adversary arguments against fitness-only access), and Levin's optimality prices the best achievable black-box find cost. On the WHITE-BOX face the framework prices NOTHING: DPLL/CDCL read phi_n's structure, which is outside the oracle model.
- Verdict: **APPLIES-BLACK-BOX-ONLY.** This is the branch (b) face, stated at coupon grade per PT-16 (Run 1212): a black-box query lower bound is a coupon for a DIFFERENT question - it bounds query complexity, never circuit size, never white-box algorithms, never the corridor's find side at the all-N grade. The exact query bound for the planted-3SAT ensemble is NOT DERIVED HERE (unmeasured; the derivation is the family's one live priced T5 face). No hardness proof claimed. PT-16's scope line governs: the black-box face is the corridor's own brute-force face (the censuses' scan IS fitness-query search), so the coupon prices the corridor's find-side instrument class, not the family's one-wayness.

## STEP 3: THE COLLAPSE MAP (the deliverable - the family's limitation map)

| Technique | Its exact condition | The family's face it acts on | Verdict | The failing face |
|---|---|---|---|---|
| T1 natural proofs | largeness + constructivity | the corridor's census fields (constructive) | BLOCKED-FOR-TECHNIQUE | CONSTRUCTIVITY (the fields sit on the barred face); largeness unmeasured, not failing |
| T2 relativization | survives P^A = NP^A worlds | check face vs hardness face | CHECK SURVIVES / HARDNESS KILLED-BY-BGS75 | the HARDNESS claim itself |
| T3 algebrization | survives low-degree extensions | the machinery's exact-zero stage | KILLED at the named stage | the ALGEBRAIC-CLOSURE face (Run 1113's stage 3) |
| T4 NFL | uniform average over ALL functions | the average-case definitional face | REFUSED-BY-THEOREM | the UNIFORM-AVERAGE face (the only face where one-wayness is false by theorem) |
| T5 black-box | fitness-query access only | the black-box face | APPLIES (coupon grade) | the WHITE-BOX face it cannot cross (PT-16: a different question's coupon) |

The map's shape: four techniques block at four DIFFERENT faces (constructivity, hardness-relativization, algebraic closure, uniform average) and one applies on a face the white-box object escapes. NO face of the family carries a general-technique hardness proof; the single applying coupon prices a different question. This is Run 1272's generality converted to five named faces. Branch (a) fires, with the branch (b) T5-coupon face banked inside at coupon grade - NOT a hardness proof (EF-F3 held).

## STEP 4: THE CORRIDOR FACE

- The censuses' brute-force IS the black-box search: T5's face prices the corridor's own find-side instrument class (the scan, the targeting candidate Run 1213). The map is the first named-object version of the corridor's technique-limitation face.
- The corridor's census fields sit exactly on T1's barred (constructive) face: the record's instruments can separate and measure, and by RR97's conditional can never BE the hardness proof. This prices the UP-CB-2c / separating-field lane's ceiling honestly: a separating field banks a STRUCTURE face (Run 1232's WM-L5), never a hardness row.
- The 15.6x (Run 1161) is the measured find/check asymmetry of the SAME relation R_SAT at the band - Run 1232's fit discipline holds: OWF-analogues at the band, never OWFs.
- The measure clause names where the corridor's all-N face actually lives: the planted ensemble's average-case hardness is the family's formal bill - the all-N face's average-case sibling (Run 1272's wording, now with a measure attached).

## STEP 5: THE ADJUDICATION

- Branch fired: **(a)**, with the T5 black-box coupon banked inside at coupon grade.
- The limitation map's shape: four distinct blocking faces, one applying coupon that does not transfer.
- Corridor face: the map prices the corridor's census fields as constructive instruments barred from being proofs, and the scan as black-box query work.
- Next moves: [1] derive the adversary query lower bound for the planted-3SAT fitness family under fitness-only access (minutes-class derivation, banked beside, coupon grade); [2] the dynamics form's transcript-certificate check prices the corridor's receipt instrument (the lineage-as-receipt face, Run 1271); [3] the measure clause's unmeasured face (planted-ensemble average-case hardness at all-N) stays named, never claimed - it is the WITNESS leaf's average-case sibling and rides the same bill.

## The all-figures compliance (A1, all 15 referenced)

- Fig 1 :19 "The residual is indexed by object slot, not aggregated." -> the map is per-technique, per-face; never averaged into one obstruction.
- Fig 2 :29-30 anchor -> the published theorems (RR97, BGS75, AW08, WM97, Levin 1973) are the anchors; they do not move on this pass's preference.
- Fig 3 :20-23 -> the definition precedes the examination; a reading taken before the exact definition is a reading of nothing.
- Fig 4 :21 "not a wall: a filter with a direction" -> the map filters techniques by face; the search does not die (Run 1266's verb correction).
- Fig 5 :65-66 -> the sought shape bound as an ordinary term before the run (the C2 pre-registration).
- Fig 6 :23 -> no frame escapes its closure: the checklist enumerates the techniques IN the record's closure; a technique outside (e.g. a new proof system) is an import, priced separately.
- Fig 6 :42-43 -> the examination's refusals remove standing to compose over; nothing deleted.
- Fig 7 :35-36 -> this room differs from the last (named object vs generality) and matches the residual Run 1272 surfaced.
- Fig 8 :40-43 -> underivable-in-principle vs unreachable-at-this-budget kept apart per technique: T1/T2/T3 are limitation grade (technique, not truth); T4 is a theorem (the average face); T5 is budget/model grade.
- Fig 8 :39 -> the T5 coupon's absence of a white-box transfer is a model face, never a proof of absence.
- Fig 9 :44 -> no sealed room: the five techniques are the searched closure, not the whole space.
- Fig 10 :42-43 -> the check face's soundness condition is the family's own shape.
- Fig 11 :43 -> the habitat enumerated, never composed: five techniques enumerated exactly, no sixth invented.
- Fig 12 :125-126 -> two currencies held apart: query complexity (actions) and circuit size / description complexity (bits) never sum; T5's coupon is in one currency only.
- Fig 13 :115-118 -> the set closed, arrangements not: no arrangement of the five techniques produces a hardness proof; the map is why.
- Operators :58 -> the refusals are negations: each verdict says a technique does NOT hold at a face; the map can refuse and therefore is not merely accumulating.
- Symbols :38-44 -> R per slot: the family's faces tracked separately, the corridor's 15.6x banked beside, never averaged in.

## Scope line and no-claim check

Every row carries its scope: the family is FIXED per n, band-scoped wherever measurement is cited, theorems quoted at their published form. NO P=NP OR P!=NP CLAIM ANYWHERE; the collapse is a limitation map, never a hardness proof; no OWF-existence claim; the T5 coupon never claimed as a white-box or circuit result. P VS NP: OPEN.

Banked: watson_evolfamily.md + evolfamily_out.json. The record not written (the main session stamps).
