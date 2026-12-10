# WATSON NP-vs-coNP ANGLE PASS (dedicated subagent, 2026-12-10)

Mode: grounded. Scope line (carried in every row): the record's currency; toy functions; no circuit-class claims; NO P=NP OR P!=NP CLAIM ANYWHERE; NO NP!=coNP CLAIM ANYWHERE; the general statement PRICED, NEVER ATTEMPTED.

QUESTION (one well-formed question, entering from the prior loop's residual - the external review's "UNSAT has no short certificate ... seems tractable enough to validate" claim, triaged): DOES THE RECORD'S OWN CERTIFICATE STRUCTURE CARRY THE NP-vs-coNP ASYMMETRY - do the NO-side certificates' costs GROW with width while the YES-side's stay sub-tier, at the banked widths - and what exactly would the general statement cost?

Artifacts: np_conp_angle_out.json (the measurement, per cell, nothing erased); logs np_conp_angle_preregistration.log, np_conp_angle_measure_py.log, np_conp_angle_json_final.log in Temp\opencode. The record (TETHER_VPVNP_TRANSFER_RECORD.md) consumed READ-ONLY; not written. No existing watson_*/posts file touched.

SEARCHED FIRST (A3): the record's closure already holds the angle's pieces: the strength asymmetry (Run 1108 Q19), the find/check asymmetry (Run 1095 FN-3), the check-cost table (Run 1118 Q69/Q70), the poly subclass (Run 1125 C1), the FIND-NU scale landing (Run 1127), the barrier split (Run 1113), the toy UNSAT-side discharge at n = 6 (Run 863), the terminal signature's strength lines (Run 1101: strictly stronger than P != NP, marked). What the closure did NOT hold: the per-cell NO/YES ratio table over the 174 deficit cells (this pass), and the corrected wording of the deficit-scan cost (this pass, banked below). Both are banked as new rows; neither reopens anything.

---

## SECTION 1. THE LOGICAL STRUCTURE, BANKED (META, standard, cited)

THE CONTRAPOSITIVE, STATED PRECISELY:

- P is closed under complement: a deterministic polynomial-time decider for L yields one for the complement by swapping accept and reject; the running time is unchanged. So coP = P.
- Assume P = NP. Then NP = P = coP. Also coNP = co(NP) = coP = P. Hence NP = coNP.
- Contrapositive: NP != coNP implies P != NP.

WORLD (read 2026-12-10, Wikipedia "Co-NP", citing Mayordomo, "P versus NP", Monografias de la Real Academia de Ciencias de Zaragoza 26, 2004, pp. 57-68, and Arora-Barak 2009, p. 56): "Because P is closed under complementation, and NP and co-NP are complementary, it cannot be strict in one case and not strict in the other: if P equals NP, it must also equal co-NP, and vice versa." Verbatim match with the derivation above. Status: META-level theorem statement, standard, clearly marked, NO CLAIM (the statement's truth value is open; only the implication is banked, and it is textbook).

THE DIRECTION THE REVIEW GETS RIGHT: NP != coNP implies P != NP. Correct as stated, banked as META above.

THE DIRECTION IT SLURS: the phrase "UNSAT has no short certificate" is not a per-instance or per-width observation. Stated precisely:

- UNSAT is coNP-complete: it is the complement of SAT, and SAT is NP-complete, so its complement is coNP-complete (the same page: "Determining if a formula in propositional logic is a tautology is coNP-complete" - tautology and UNSAT sit on the same coNP-complete spine up to the dual encoding).
- NP = coNP iff UNSAT is in NP: if UNSAT is in NP then every coNP language poly-time many-one reduces to UNSAT (completeness), hence is in NP (NP is closed downward under poly-time reductions), so coNP subset-of NP; complementing both sides gives NP subset-of coNP; hence NP = coNP. The converse is trivial (UNSAT is in coNP).
- Therefore "UNSAT has no short certificate" (UNSAT not in NP) is EXACTLY the statement NP != coNP. It is not a restriction of it and not a weaker sibling; via completeness the SAT-side phrasing and the class phrasing are the same statement. The record's own terminal-strength discipline already prints this shape: Run 1101 (the leaf META-equivalent to NP not in P/poly, "STRICTLY STRONGER THAN P != NP (it implies P != NP; the converse NOT priced by anything banked)") and Run 1117's X-mapping.

THE TRAP, NAMED (the review's "seems tractable enough to validate"): what is tractable is a FINITE-WIDTH MEASUREMENT of certificate costs on banked instances. That is a filter on the record's reach, not a witness for the class statement. Section 4 runs exactly that tractable measurement and it lands FLAT at the pre-registered rule: the tractable part does not even measure a widening trend, and it could not have validated the class statement in any case (Fig 8 :39; A5; Run 1117's refusal of the all-widths promotion).

---

## SECTION 2. THE TETHER READ (figures first, verbatim, before concluding)

Fig 8 :39 "So a search that finds nothing is never a proof of absence." -> The review's "tractable enough to validate" sits exactly here: any finite scan of certificate costs that finds no widening proves nothing about NP vs coNP. This is the governing line for the whole angle.

Fig 8 :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." -> The class statement is not a budget item for the record; the toy widths are the budget regime. The measurement below lives entirely in the budget regime.

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." -> The banked width measurements (Runs 1095/1118/1125/1127 and this pass) are filters on the record's reach. The verdict "NP != coNP" would need a witness this record's currency does not carry.

Fig 5 :51 "The four kinds sort a gap by what is missing. None of them sorts a gap by what is wrong." -> The external claim's gap, sorted: it is a NEW/mechanism gap (no instrument for the all-n certificate statement exists in the record's currency), not a REFUTED one. Nothing banked is wrong here; something is unbought.

Fig 4 :22 "Only methods cross up. Only head starts come down." -> What could cross from the record toward the class statement is a method (an all-n certificate construction), never the recording of per-width cost measurements. The asymmetry table is a recording; its crossing is not claimed.

Fig 12 :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." -> The certificate table's two columns (Run 1095 FN-3: find is clause-side bits, check is oracle-side actions). Held apart throughout; never summed.

Fig 5 :33 "The three guards are a product, not a checklist." -> Run 1108 Q19's reading: "the composed hold inherits the MINIMUM of the two columns' strengths". The asymmetry is the product structure's consequence at the certificate level.

Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." -> The deficit scan's soundness shape: the scan verifies a presented family, a verified SUBSET of the realized family; the anchor (subset soundness) is what lets the clause-side verdict carry (the banked absence_scan docstring). The NO-side certificate exists only where the verifier's non-access is preserved.

Fig 13 :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence." -> The record's own form for pricing the class statement: priced, named, never attempted (Runs 1101/1109/1122: T7 PRICED, NEVER ATTEMPTED).

Fig 1 :19 "The residual is indexed by object slot, not aggregated." -> The measurement is per cell; the per-width rows report ranges, never one number.

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average." -> The FLAT verdict is adjudicated on per-cell ranges, not on a mean; the max-tail structure survives because nothing was averaged away.

Fig 1 :23 "The ground enters as the only metric." -> The ground here: the banked per-cell f-evaluation counts and the frozen pre-registration; the branch fires mechanically.

Fig 1 :28 "The gap is measured per object, not per step." -> Per carrier, per width; no cross-width averaging of cells.

Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor." -> The anchor for the measurement: the banked census (the 174 deep cells, Run 937's verified population). The class question's anchor: no instrument in this record's currency; named as such.

Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" -> The measurement and Runs 1118/1127 share one evidence pool (the same banked census). No triangulation is claimed from this pass; it extends one pool.

Fig 3 :20-23 "The chain is ordered by dependency, not by importance. ... A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing." -> The class statement sits above the break (the demand theorem T7 unbought). The measurement below the break measures the record's reach, not the class statement.

Fig 6 :21 "MINT composes inside the closure and can never add an atom." -> The asymmetry table mints nothing; it reads banked instruments.

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." -> The class statement's proof would need contact with a frame the record does not hold; the pricing (never attempting) is the honest statement of that.

Fig 6 :28-31 "Which makes reachability two questions, not one. The instruments are opposed. inward: is our representation adequate to hold it? ... outward: does another frame already hold it?" -> The angle's inward leg ran (the measurement); the outward leg (Section 5) is read, never imported against a budget limit.

Fig 6 :42-43 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted." -> The wording correction banked in Section 4 adds a term that refuses the "x m exact" wording; the record's verdict stands, its wording corrected.

Fig 7 :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." -> This pass is a different room from the corridor loops: the certificate-asymmetry question, not a capacity question.

Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." -> The FLAT landing is a SEARCHED result at the banked widths, never an absence proof at all widths.

Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." -> The toy encoding's certificate costs prove the record's wiring; the class statement is capability-shaped and is not claimed.

Fig 12 :44 "the arrangement is priced or it is free" -> The certificate structure's asymmetry is priced per cell; no free bond is taken (the estimate band is marked, never passed as measured).

Fig 13 :115-118 "The set is closed. The arrangements are not. That gap is why import exists." + "a frame can search without end and still not arrive: infinite effort inside a finite reach." -> The record's finite reach over the toy encoding; the class statement outside it; import priced, not performed.

Operators :68 "A relation that fails all seven is not an operator you are missing; it is a claim that has not been made yet." -> The NP-vs-coNP certificate relation is a claim not yet made in the record's operator set; named, not minted.

Operators :73-74 "Subtraction is the nearest bond and is not it. ... Negation is the refusal of a claim." -> The refusal this pass banks (the wording correction) is a negation of one clause's wording, not of the verdict.

Symbols (R, s, the ground, atoms/closure): the per-cell residual is the ratio table; the slot is the carrier; the ground is the banked census; the closure is the record's banked instruments.

Compliance table (all fifteen referenced simultaneously):

| Figure | Governing line | How this ruling upholds it |
|---|---|---|
| Fig 1 | :19, :22, :23, :28 | per-cell measurement; ranges not means; the banked census as the only metric |
| Fig 2 | :29-30, :40 | the banked census as anchor; no triangulation claimed from a shared pool |
| Fig 3 | :20-23 | the class statement above the break; the measurement measures reach only |
| Fig 4 | :22 | methods up, recordings down; the table crosses as nothing |
| Fig 5 | :33, :51 | the product structure (the minimum of the columns); the gap sorted as NEW |
| Fig 6 | :21, :23, :28-31, :42-43 | nothing minted; two questions kept separate; the wording refusal adds, never deletes |
| Fig 7 | :36 | a different room from the corridor loops |
| Fig 8 | :39, :40-43 | the governing trap; budget regime vs in-principle |
| Fig 9 | :60, :44 | filters for the budget, witnesses for the verdict; the FLAT result is a SEARCHED result |
| Fig 10 | :42 | the scan's verifier non-access shape |
| Fig 11 | :70 | toy wiring, never capability |
| Fig 12 | :44, :125-126 | two currencies held apart; the estimate band priced, not free |
| Fig 13 | :115-118, :134-135 | finite reach; priced-not-attempted as a verdict form |
| Operators | :68, :73-74 | the claim not yet made; the refusal is a negation of wording |
| Symbols | R, s, ground, closure | named above |

No figure line fits only with a strain; no "no line governs" entries needed. Triangulation: single-source (one evidence pool, the record's own banked data, plus the field's standard theorems as corroboration of Section 1). The world corroborates Section 1; it is silent on Sections 3-4 (the record's objects are not published objects).

---

## SECTION 3. THE MAPPING (the angle in the record's currency)

THE RECORD'S OWN NP-vs-coNP SHAPE:

- THE YES SIDE = the packing certificates. FIND-NU: the input is the prime mask family as monotone CNF clauses plus the f-oracle; the output is the exact max packing nu (Run 1095's statement). Measured: 381/381 exact at sub-tier per-cell cost (Run 1095, 0.133 s, 0 oracle calls); extended to the deep family 174/174 exact WITH the stronger bound named as a priced component, 165/174 under the registered form alone (Run 1127). Run 1095 FN-3 banked the asymmetry's numeric form: "find is CLAUSE-SIDE BITS, check is ORACLE-SIDE ACTIONS, ONE COMPLETENESS GATE HIGHER."
- THE NO SIDE = the covering/deficit certificates. (a) The WITNESS rungs: Run 1108 Q21 "the WITNESS rung IS EXACTLY a poly-check certificate that demand cannot be met at budget s; its general-n poly-check and completeness OFF THE LP-GAP TIER are UNBOUGHT." (b) The deficit scan: the absence check that tau(presented) >= nu + 1, costing the subsets term C(n, 0..nu) (Run 1118 Q69; the corrected wording banked in Section 4). (c) The unsat-completion mechanism at n = 6: Run 863's cov_flip_dichotomy (UNSAT-COMPLETION KEEPS THE VALUE; SAT-COMPLETION FLIPS IT), the n = 6 pair discharging unconditionally - THE RECORD'S TOY UNSAT SIDE HAS SHORT CERTIFICATES AT n = 6.

THE ASYMMETY QUESTION IN THE RECORD'S CURRENCY: do the NO-side certificate costs grow with width while the YES-side's stay sub-tier? This is exactly the strength asymmetry Run 1108 Q19 banked ("TODAY THE GAP IS TOTAL: supply LANDED at certificate strength, demand-side certification UNBOUGHT AT EVERY STRENGTH") and the check-cost reading Runs 1118/1125 banked: the NO side's cost is exponential in the co-dimensions - ALREADY MEASURED (Run 1118: "THE SUB-TABLE IS EXPONENTIAL IN THE CO-DIMENSIONS (x212 to x1,260 at the tested cells)"). Run 1125 C1 priced where the asymmetry dissolves: poly-cost exactly when BOTH co-dimensions are logarithmic; the terminal obligation's 12-witness set NOT inside the subclass.

THE MAPPING'S PRECISION: the two sides' certificate structure maps pointwise onto the NP/coNP certificate structure's shape: YES-certificates (a packing: checkable against the oracle in actions) vs NO-certificates (a covering/deficit proof: the scan consumes exact nu as input and is exponential in it). The find/check gate (Run 1095 FN-3) is the record's own measured instance of the NP-vs-coNP asymmetry's shape.

THE MAPPING'S LIMIT (stated, which part is identity and which is not): the record's certificates are about packing/covering relations on the toy encoding, NOT NP-witnesses for general SAT. What maps: the certificate-cost asymmetry STRUCTURE (check exponential in the co-dimension vs find sub-tier; bits and actions in separate currencies). What does NOT map: the language membership itself - the record's SAT_n at toy widths is decidable by table; NP and coNP are all-n class statements over languages; no circuit-class claims and no language-level claims are made or imported. The toy UNSAT-side discharge at n = 6 (Run 863) is the record's own per-width datum that the NO side can hold short certificates at toy widths: exactly the shape that does not compose into the class statement without the all-n promotion (Run 1117 refused that promotion shape on four named grounds).

---

## SECTION 4. THE MEASUREMENT (one light compute; Python; the banked data read-only)

PRE-REGISTRATION (B0, logged BEFORE any compute: np_conp_angle_preregistration.log): quantities fixed (NO cost per cell = the record's stated deficit-scan cost; YES cost per cell = the find-nu nodes; ratio per cell; per-width ranges, never means); branches: (i) WIDENING (both ends of the per-cell per-width ratio range strictly increase 17 -> 19), (ii) FLAT (ranges overlap, neither directional rule), (iii) SHRINKING (both ends strictly decrease), (iv) MIXED (disjoint ranges, one end). Falsifier registered: any reproduction mismatch fails the run closed before any verdict.

THE GATE FIRED (the run's own refutation, banked under A8): the record's wording "the deficit scan = C(n, 0..nu) x m (EXACT at 6/6)" is CONTRADICTED by the banked JSON. Verified: the exact term is C(n, 0..nu) (6/6 cells, byte-exact: 39,203 at n = 16, 89,846 at n = 17, 41,226 at the q67 cells). The banked measured scan costs are SHORT-CIRCUIT counts (the scan stops per subset at the first clause miss): 66,440 / 157,451 / 155,542 / 69,118 / 69,230 / 68,466 - i.e. 1.661..1.752x the subsets count, far below the subsets x m worst case. The "x m" form is the UPPER BOUND (verified at 6/6 as an upper bound). The verdict "exponential in nu" is UNTOUCHED (the subsets term carries it). Banked as a wording correction; the record stays append-only; the main session stamps.

THE CERTIFICATE-ASYMMETRY TABLE (per width, the banked census extents: the 174 deep deficit cells; NO cost = the record's stated form C(n, 0..nu) x m as upper bound; YES cost = the find-nu nodes at Run 1127's honest conditional-survival form, the stronger bound at its 21 cells; per-cell, never averaged):

| n | cells | NO cost range (x m upper bound) | YES nodes range | per-cell NO/YES ratio range | NO as fraction of the 2^n table | YES all below the floor |
|---|---|---|---|---|---|---|
| 17 | 20 | 1,113,102 .. 2,226,204 | 10,533 .. 109,327 | 15.08 .. 187.87 | 8.49 .. 16.98 | yes (with the priced bound) |
| 18 | 44 | 1,827,116 .. 4,972,224 | 9,639 .. 238,628 | 14.79 .. 385.65 | 6.97 .. 18.97 | yes (with the priced bound) |
| 19 | 110 | 2,731,336 .. 19,398,656 | 3,552 .. 481,361 | 12.72 .. 3985.3 | 5.21 .. 37.0 | yes (with the priced bound) |

Named extremes (per cell): n = 17 max 17/10110001110000000 ratio 187.87 (m = 48, nu = 7, stronger-bound YES 10,533); n = 17 min ratio 15.08; n = 18 max 18/101100011100000000 ratio 385.65 (m = 59, nu = 7, stronger-bound YES 9,639); n = 19 max 19/1011010001100000000 ratio 3985.3 (m = 54, nu = 9, stronger-bound YES 3,552); the min end sits at 12.72..15.08 across all three widths. The sub-tier facts: all 174 YES costs below the 2^n floor WITH the stronger bound named as a priced component (Run 1127's form); the registered form alone refused sub-floor at exactly 21 cells (the 4 + 4 + 13 stronger-bound cells).

SHORT-CIRCUIT-CORRECTED ESTIMATE BAND (marked: an ESTIMATE, the per-cell deep-cell scan costs are NOT banked; the 1.661..1.752 factor is banked at 6 cells only): dividing the x m upper bound down to the measured scan regime puts the per-cell NO/YES ratio band at n = 17: 0.63..6.86; n = 18: 0.44..11.45; n = 19: 0.33..129.3. Under the measured scan regime the ratio overlaps 1 at the min end (at many cells the check and the find cost the same order), with the max end still growing.

THE CO-DIMENSION'S OWN GROWTH (the structural datum where the class statement's substance would live): the deficit population's max nu grows with width: 7 -> 9 -> 12 over n = 17 -> 18 -> 19; the subsets term grows through BOTH n and nu (41,226 at n = 17 nu = 7; up to 480,492 at n = 19 nu = 12).

THE ASYMMETRY VERDICT: BRANCH (ii) FLAT fires on the frozen rule (the per-width ranges overlap; the min end drifts down 15.08 -> 12.72 while the max end jumps 187.87 -> 3985.3). The max-end jump is a per-cell structure, not a population trend: it is driven by the named n = 19 cells where the registered form exhausted its 10^6-node budget and the priced stronger bound closed them cheaply (Run 1127's trigger cells). So: THE RECORD'S CURRENCY CARRIES NO MEASURED WIDENING OF THE NO/YES RATIO AT THE BANKED WIDTHS. The asymmetry is banked as a STRUCTURE (the subsets term exponential in the co-dimension vs the YES side sub-tier at the same cells; Run 1118's x212..x1,260 at the tested cells) and as the strength asymmetry (Run 1108 Q19's total gap), NOT as a measured widening trend. Two honest readings, held apart, never averaged (A4): the record's stated x m form gives a flat-banded ratio with a max tail; the measured short-circuit regime gives a ratio overlapping 1 at the min end. Branches (i) and (iii) do not fire.

The 381-cell census families (the YES side's own extent at the sub widths, Run 1095, reproduced read-only): kpair 106 cells, nodes 1..2,016; tau_gt_nu 3 cells, 5,467..12,952; gap2 22 cells, 2,514..28,097; pure3 250 cells, 85..200; all exact, all sub-tier. Run 930's (P, C) witness: 5-7 f-calls at the three tau > nu cells - the NO side's certificate is COMPACT where the odd cycle is realized; the scan is the general-n form's cost, a different object.

---

## SECTION 5. THE PRICE OF THE REAL STATEMENT (what "UNSAT has no short certificate" for general SAT would cost)

THE STATEMENT IDENTIFIED: proving UNSAT not in NP IS proving NP != coNP (Section 1's completeness reduction). Its conditional consequences, quoted verbatim (all read 2026-12-10):

- Wikipedia "Polynomial hierarchy" (the page cites Stockmeyer, "The polynomial-time hierarchy", Theoretical Computer Science 3, 1976, pp. 1-22, and Arora-Barak 2009, Theorem 5.4): "If any Sigma_k^P = Sigma_{k+1}^P, or if any Sigma_k^P = Pi_k^P, then the hierarchy collapses to level k" and, specifically: "If NP = co-NP then NP = PH. (co-NP is Pi_1^P.)" Plus the difficulty line: "The question of collapse to the first level is generally thought to be extremely difficult. Most researchers do not believe in a collapse, even to the second level."
- Wikipedia "Co-NP": "NP and co-NP are also thought to be unequal, and their equality would imply the collapse of the polynomial hierarchy PH to NP. If they are unequal, then no NP-complete problem can be in co-NP and no co-NP-complete problem can be in NP."
- Baker, Gill, Solovay, "Relativizations of the P =? NP Question", SIAM Journal on Computing 4(4), 1975, pp. 431-442 (abstract read 2026-12-10): "We construct a recursive set A such that P^A = NP^A. On the other hand, we construct a recursive set B such that P^B != NP^B. Oracles X are constructed to realize all consistent set inclusion relations between the relativized classes P^X, NP^X, and coNP^X, the family of complements of languages in NP^X." -> oracle worlds exist with NP^A != coNP^A AND worlds with NP = coNP relativized consistently: any proof must be non-relativizing.

THE HONEST PRICE: the statement is AT LEAST as hard as P != NP's route (it implies it), and its proof must additionally be non-relativizing (BGS75) and, by the same barrier family the record already carries, non-algebrizing (the record's Run 1113 banked the split: "THE CERTIFICATES SURVIVE RELATIVIZATION, THE MACHINERY KILLED-BY THE BGS75 ORACLE" - C survives, X is killed-by; the same shape the Run 1117 X-mapping prices for the record's own final clause). This is the record's T7-shaped unbought mass: Run 1101's T7 (the demand theorem, "PRICED (THE LARGEST UNBOUGHT MASS)"), carried through Runs 1109/1122/1124/1125 as "T7 PRICED, NEVER ATTEMPTED". What the record's chain would need for its own currency's version of the class statement: the demand theorem's landing at certificate strength over all n (T7), the all-n keying (T4), the minted-term chain (T10), the A-to-Boolean crossing (T11) - all priced, none bought. The review's "seems tractable enough to validate" is the Fig 8 :39 trap: the tractable part (a finite-width certificate-cost scan) is what Section 4 ran, and it is a measurement about the record's reach, never the class statement.

Corroboration status: the field's standard theorems corroborate Section 1 (META); the field is SILENT on Sections 3-4 (the record's objects are unpublished); no conflicts. Never averaged with the figures (A4/B4).

---

## SECTION 6. THE ROWS + THE RECOMMENDATION

ROW NP-CONP-1 (the angle's landing row, four-column shape):

| column | entry |
|---|---|
| claim (scoped) | The record's certificate structure CARRIES the NP-vs-coNP asymmetry's SHAPE (YES = packing certificates, find sub-tier, bits-currency; NO = covering/deficit certificates, check exponential in the co-dimension, actions-currency), banked at the 174 deficit cells as a per-cell table; the NO/YES cost ratio is measured FLAT at the frozen pre-registered rule over the banked widths 17/18/19 (min end 12.72..15.08, max end 187.87 -> 3985.3 driven by the named stronger-bound trigger cells); the co-dimension's max grows 7 -> 9 -> 12; the general statement (NP != coNP) is PRICED, NEVER ATTEMPTED, and is at least as hard as the P != NP route, META-banked as the contrapositive. |
| ground (what settled it) | The banked per-cell instrument outputs (findnu_scale_out.json, findnu_loop_out.json, translation_scaling_out.json), the frozen B0 pre-registration, the mechanical branch rule, the reproduction gate (the subsets formula exact at 6/6), and the field's standard theorems for the META implication (Mayordomo 2004 as cited by the co-NP page; Arora-Barak 2009). |
| falsifier | For the FLAT landing: any re-measurement whose per-cell per-width ranges satisfy branch (i) or (iii) on the frozen rule (reversed by data, not by argument). For the META implication: it is textbook; reversed only by arithmetic error, not by evidence. For the pricing: a demand-theorem landing (T7) would MOVE the row, not refute it. |
| status | Measured (per cell, the record's currency) + META-banked (the implication) + priced (the class statement). No claim anywhere: NO P=NP OR P!=NP CLAIM; NO NP!=coNP CLAIM; P VS NP: OPEN. |

WHAT THE ANGLE ADDS:

1. The certificate-asymmetry table as a banked row (174 per-cell rows, np_conp_angle_out.json; the first per-cell NO/YES ratio reading over the deep deficit population).
2. The corrected tractability assessment: the contrapositive banked as META standard; "UNSAT has no short certificate" identified exactly with NP != coNP via completeness (not a restricted statement); the "tractable enough to validate" reading located inside the Fig 8 :39 trap and its tractable part actually run, landing FLAT.
3. A wording correction the record owes (A8, append-only, main session stamps): the deficit-scan cost's exact term is C(n, 0..nu) (6/6 verified); the "x m" form is the upper bound; the measured scan costs are short-circuit counts at 1.661..1.752x the subsets count. The Run 1118 verdict is untouched.
4. The mapping's precision and its limit stated (Section 3): the asymmetry's SHAPE maps; the language membership does not; the toy UNSAT-side discharge at n = 6 (Run 863) is the standing per-width counterexample-shape to any per-width-to-class inference.

WHAT IT DOES NOT ADD: no route unblocks (Run 1122's clause 3 unchanged; T4/T7/T10/T11 unmoved; the C15 gate unchanged; the FIND-NU crossing's status unchanged at Run 1127's conditional survival); no new instrument class; no claim of any sign anywhere.

UNKNOWNES NAMED (the closure searched): the per-cell short-circuit scan costs at the 174 deep cells are not banked (the corrected band is an ESTIMATE from the 6 banked cells' factor); widths beyond 19 are unbanked for the deficit population; the class statement's truth value is open in the field and unpriced-as-provable here; the closure searched was the record's banked instruments and the field's standard statements on NP vs coNP; no oracle-construction or algebrization literature beyond BGS75's abstract and the two encyclopedia pages was read, and none is needed for the verdict.

RECOMMENDATION: bank this pass's three deliverables (the row, the JSON, the correction); the main session stamps the wording correction into the record per its append-only discipline; keep T7 PRICED, NEVER ATTEMPTED; the one priced follow-on, minutes-class, IF ever priced: the per-cell short-circuit scan counts at the deep cells to replace the estimate band with measured per-cell costs (the same frozen-shape discipline); do NOT open the world leg on NP-vs-coNP proofs beyond what Section 5 quotes. The record continues.
