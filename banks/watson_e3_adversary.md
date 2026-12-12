# WATSON RUN [E3 PRICE FORM + THE ADVERSARY QUERY BOUND] - THE TWO-PURCHASE PRICING PASS

Spawned by the main session's recursive-loop mandate, two named purchases: [P1] E3's price form (Run 1276's named purchase), [P2] the adversary query lower bound for the planted-3SAT fitness family under fitness-only access (Run 1273's named next move).

**Mode: grounded** (the kernel rows and the field's standard theorems both settle instances; say which: this run is grounded).

**One question, split per Fig 9 :4-5:** the two purchases are two well-formed questions priced separately, never averaged, never summed.

---

## THE PRE-REGISTRATION (C2, committed BEFORE the pricing; from the spawn's frontload, verbatim in structure)

- [P1]'s form candidates: the per-width metering price = the population x the per-carrier probes (the measured: 7.19e11 probes at 24 for 9.24M carriers = ~7,776 probes/carrier average - the curve's shape priced).
- [P2]'s bound candidates: the known planted-SAT black-box bounds (which: the fitness-level method? the drift theorem? the unbiased-degree lower bounds?) applied to the 4.26n-clause planted ensemble.
- The falsifiers: [P-F1] a white-box claim from a black-box bound (the coupon grade's refusal); [P-F2] the bound applied outside the family's measure clause (the planted ensemble only, Run 1273); [P-F3] the pricing averaged across grades (the E3 face and the black-box face separate).
- The branch table: (a) both purchases price cleanly; (b) a purchase's known results GAP (the honest face: the bound does not exist for this family's exact shape - the gap named, priced); (c) the pricing needs compute beyond read grade (priced, deferred).

---

## DOMAIN CENSUS (before any figure line)

1. **The corridor's metering domain.** Actors: the censuses' engine class (the E1/E2/E3 lineage; E3 = the corridor's exponential-time search instrument, the find-side constructor face, unpriced at record :23668). Currency: the record's own probes (cascade/verdict instrument probes, census depth 4) and the fail share (population-normalized). Anchor: the banked census measurements (census24_out.json, census25_out.json, q71b growth rows, Run 1162's increment series).
2. **The black-box query domain.** Actors: fitness-only black-box algorithms (the T5 coupon's class, Run 1273: "fitness-query access only - APPLIES-BLACK-BOX-ONLY"). Currency: fitness evaluations F_n(x) = the number of satisfied clauses. Anchor: the published theorems (LW12, DJL24, Sutton-Neumann, Doerr-Hansen), read below, each quoted.
3. **The family domain.** Actors: per n, a fixed planted 3-CNF phi_n with m(n) = 4.26n clauses, planted sigma_n, seed fixed; fitness = Max-3-SAT count; search form R_SAT(n) = {(spec, witness): F_n(x) = m(n)}; the measure clause: the only admissible average is the PLANTED ENSEMBLE (Run 1273 [EF-F2], verbatim).

Dependency order: the family definition feeds both purchases; the metering domain prices [P1]; the black-box domain prices [P2]; the two currencies never add (Fig 12 :125-126).

---

## [P1] THE E3 PRICE FORM ROW (branch (a) fires: the form prices cleanly from banked measurements, read grade, no fresh compute)

### The curve, assembled from the banked rows

| width | population (accepted) | pop. ratio | bill (total probes) | probes/carrier | ppc ratio | fail share (tier) | increment |
|---|---|---|---|---|---|---|---|
| 19 | 277,778 | 2.0000 | - | - | - | - | - |
| 20 | 560,749 | 2.0186948 | - | - | - | 1.9078% (exact = tier) | - |
| 21 | 1,131,324 | 2.0175230 | - | - | - | 2.2280% (tier) | +0.3202 |
| 22 | 2,280,240 | 2.0155499 | - | - | - | 2.5627% (tier) | +0.3347 |
| 23 | 4,592,362 | 2.0139819 | (tier leg 29,397,538,945) | 6,408.4 (G3 sample: 51,273,428 / 8,001) | - | 2.8843% (tier) | +0.3216 |
| 24 | 9,242,857 | 2.0126586 | 71,872,912,529 | 7,776.0 | 1.2137 | 3.22243% | +0.3381 |
| 25 | 18,594,632 | 2.0117840 (measured) | 174,216,874,906 | 9,369.2 | 1.2049 | 3.53448% | +0.3120 |

Receipts: census24_out.json (probes 71,872,912,529; accepted 9,242,857; probes_per_carrier 7,776.0; wall 1,475 s), census25_out.json (probes 174,216,874,906; accepted 18,594,632; probes_per_carrier 9,369.2; wall 5,262.4 s; measured_ratio 2.0117840187 vs the drift form ~2.0113), census25_out.json gates.G3 (23 sample), q71b growth rows, Run 1162 / census25 A4 (the tier increments +0.3202/+0.3347/+0.3216/+0.3381, the 25 thinning +0.3120).

### The form, stated in the record's terms

**E3's metering bill per width is a two-factor product: Bill(n) = Population(n) x ProbesPerCarrier(n).**

1. **F1 the population factor: x2.012 per width**, Run 1188's M-B law, the ratios' measured downward drift (2.0187 -> 2.0175 -> 2.0155 -> 2.0140 -> 2.0127 -> 2.0118 at 25; the drift form predicted ~2.0113, the measured 25 ratio landed beside it, both banked, never averaged).
2. **F2 the per-carrier factor: x~1.21 per width** (6,408 -> 7,776 -> 9,369; measured growth 1.2137 then 1.2049). The metering's marginal cost per carrier is mildly super-constant across widths.
3. **The bill's growth = the product: x2.4239 per width, measured 24->25** (composition check: 2.0117840 x 1.20489 = 2.42391, consistent with the direct ratio 174,216,874,906 / 71,872,912,529 = 2.4239).

**The shape's answer: NOT linear-in-population.** The per-carrier term carries its own growth factor, so the bill grows super-linearly in the population (x2.42 vs the population's x2.01). Per-carrier is the price-bearing face of the curve.

**The share face (the Levin mapping's cost curve):** the increment series +0.3202/+0.3347/+0.3216/+0.3381/+0.3120 pp/width is the metering's per-width price on the POPULATION-NORMALIZED fail-share face (Run 1276 R3: "the increment series = the cost curve"). It is a different quantity from the bill face's x2.42: the fail count grows x2.2477 (23->24) then x2.2064 (24->25) = population x share growth, the share growth being the increment's own face. **The two faces are never averaged (P-F3 honored): the increment series is not the bill's growth rate.**

**The falsifier's status (Run 1276's named falsifier: a super-constant constructor gap re-prices the within-order near-optimality row):** NOT FIRED on this data. The measured x1.21/width per-carrier growth is the metering's CROSS-WIDTH face. The within-order near-optimality row is a PER-WIDTH constant-factor claim (the 5x targeting faces and the 15.6x are constant-factor coupons against the paid ftab bill, LV-F1, Run 1241). The falsifier's firing condition is a BETWEEN-ORDER comparison, and the between-order instrument is the record's banked absence ("between-order comparison has no instrument", watson_levin3ways :181). The falsifier stays armed, named unmeasured. The Levin composition prices E3's price form as the two-factor curve the theorem references ("the theorem prices the corridor's metering within its own enumeration order", Run 1276 R3); the form's cross-width growth does not touch per-width near-optimality: different quantities, separate rows.

**Run 1276's row [2] lands priced:** E3's price form = the two-factor multiplicative curve (population law x per-carrier probes), with the increment series as the share face's marginal cost and the falsifier armed on the between-order face.

---

## [P2] THE ADVERSARY QUERY LOWER BOUND ROW (branch (b) fires: the known-results gap named and priced; the conditional coupon banked with its precondition stated; no fresh compute, no new proof attempted)

### The family, fixed per Run 1273 [EF-F2]

Per n, a fixed 3-CNF phi_n with m(n) = 4.26n clauses from the planted-solution ensemble, planted sigma_n, seed fixed; fitness F_n(x) = the number of satisfied clauses; search form R_SAT(n) = {(spec, witness): F_n(x) = m(n)}; the measure clause: the only admissible average is the planted ensemble. Fitness-only access = the T5 face (Run 1273: "T5 BLACK-BOX/LEVIN fitness-query access only - APPLIES-BLACK-BOX-ONLY [the white-box face it cannot cross - the PT-16 coupon: a different question's bill]").

### SEARCHED (asked first, both closures)

- In the record's closure: no fitness-only query lower bound for the family exists in any banked row (Run 1273 named it as the next move precisely because it was unfound).
- In the world's closure: searched and found the applicable literature (quoted below). The closure searched: the unbiased black-box complexity literature, the planted-SAT EA runtime literature, the black-box model foundations, and the planted-clique/SQ neighborhood (surfaced, refused at the source gate where it did not apply). The absence of a bound at the corridor's exact density is itself a banked result, never a proof of absence (Fig 8 :39).

### The world read (each source opened, quoted, with provenance)

**W1. Lehre and Witt, "Black-Box Search by Unbiased Variation", Algorithmica 64(4):623-642, 2012.** Quote (from the paper's abstract, read via the ACM/Springer listing): "significantly better lower bounds on the black-box complexity are proved, amongst them an Omega(n log n) bound for functions with unique optimum." Also (Doerr's TCS 2013 survey, summarizing [LW12]): "all pseudo-Boolean functions with a single global optimum have a unary Hamming-unbiased black-box complexity of Omega(n log n)". Prediction here: IF the corridor's phi_n had a unique optimum, any unary unbiased fitness-only algorithm would need Omega(n log n) queries to find the witness. Applicability check: the precondition is uniqueness, and the corridor's family at m = 4.26n does not meet it (W4 below). CORROBORATES THE SHAPE at the high-density face; does not cover the corridor's density.

**W2. Doerr, Janett, Lengler, "Tight Runtime Bounds for Static Unary Unbiased Evolutionary Algorithms on Linear Functions", Algorithmica 86(10):3115-3152, 2024.** Quote (Theorem 14, from the paper's abstract/introduction as read): "The expected runtime of any static unary unbiased algorithm with flip distribution D = (p0, p1, ..., pn) satisfying p1 + p(n-1) = n^-o(1) on any function f: {0,1}^n -> R with unique global optimum is at least (1 - o(1)) 1/(p1 + p(n-1)) n ln n." Prediction here: sharpens W1's constant under the same uniqueness precondition. Same applicability check: conditional, precondition unmet at 4.26n.

**W3. Sutton and Neumann, "Runtime Analysis of Evolutionary Algorithms on Randomly Constructed High-Density Satisfiable 3-CNF Formulas", PPSN 2014 (LNCS 8672), extended to k-CNF in Algorithmica ("Time Complexity Analysis of Evolutionary Algorithms on Randomly Constructed High-Density Satisfiable k-CNF Formulas").** Quote (Theorem 6, PPSN 2014 version, read from the paper): "If F is a random planted 3-CNF formula constructed as in Corollary 1, then with high probability F has exactly one satisfying assignment. In this case, the expected runtime of the (1+1) EA on F is bounded below by Omega(n log n)." And (Algorithmica Theorem 5): "On asymptotically almost all satisfiable k-CNF formulas of density m/n > c ln n, c a sufficiently large constant, the runtime of the (1+1) EA is Omega(n log n) with high probability." Prediction here: the tight Theta(n log n) face EXISTS at density >= c ln n (the matching upper bound is W4's Theorem 2). Applicability check: density precondition unmet at 4.26n.

**W4. Doerr and Hansen (with the GECCO 2015 paper "3-CNF Formulas Based on Fitness-Distance Correlation", proceedings p. 1415).** Quote (Theorem 2, read from the paper): "Let m/n >= cn for a sufficiently large positive constant c. The runtime of the (1+1) EA is bounded by O(n log n) with probability 1 - o(1) on every planted formula with n variables and m clauses except for a set of measure tending to zero exponentially fast with n." And (Theorem 3): "Let F ~ P_n,m, m/n > c ln n for a sufficiently large positive constant c. The runtime of the (1+1) EA is bounded by O(n log n) with probability polynomially close to one." AND the same paper's experimental face, quoted: "Remarkably, our experiments suggest that there is also a critical density in the planted model P_n,m for the (1+1) EA at which formulas are on average more difficult to optimize. We also observe that the hardness peak for the (1+1) EA occurs close to density values of m/n ~ 4.26 ... An interesting open problem is the location of the critical density below which formulas become difficult on average for the (1+1) EA." Prediction here: the field's own experiments place the hardness peak EXACTLY at the corridor's density, and the field names the constant-density face open. This is the gap row's anchor: the bound does not exist at 4.26 BY THE FIELD'S OWN RECORD.

**W5. Coja-Oghlan, Coja-Oghlan (the random satisfiable process result, arXiv 0807.4326, "On the random satisfiable process"), Corollary 1 and Theorem 1.** Quote (Corollary 1): "Let F be random k-CNF from P_sat_n,m, m/n >= c log n, c = c(k) a sufficiently large constant. Then whp F has only one satisfying assignment." And (Theorem 1's third item, at constant density m/n >= c): "Letting beta(F) be the number of satisfying assignments of F, we have 1/n log beta(F) = e^-Omega(m/n)." Prediction here: at the corridor's m/n = 4.26 (a constant), the solution space is whp EXPONENTIALLY large (log beta/n = e^-4.26 ~ 0.014), so the unique-optimum precondition of W1/W2/W3 is not merely unverified at 4.26n, it is FALSE with probability tending to 1. The unique-optimum coupon composes to vanishing weight on the planted-ensemble average at the corridor's density. (Falsifier P-F2 honored: the precondition check is shown, not assumed, per LOCAL_PRACTICE rule 4.)

**W6. Krivelevich, Vilenchik et al., "On the Complexity of Random Satisfiability Problems with Planted Solutions", SICOMP/STOC lineage (2013/2015).** Quote: "while the planted solution can always be identified given a formula with O(n log n) clauses, there are distributions over clauses for which the best known efficient algorithms require n^(k/2) clauses" and "drawing satisfied k-SAT clauses uniformly at random from all those satisfied by an assignment sigma often does not result in a difficult instance of satisfiability even if the number of observed clauses is relatively small." Prediction here: the WHITE-BOX/unrestricted-access face of the naive planted ensemble is EASY (majority-vote class). This is a DIFFERENT ACCESS MODEL from the corridor's T5 face (Run 1273). It prices the ensemble's structure face and constrains what any fitness-only lower bound can claim; it is NEVER read across the seam (P-F1 honored: no white-box easiness or hardness claim is drawn from it, in either direction).

**W7. Droste, Jansen, Wegener, "Upper and Lower Bounds for Randomized Search Heuristics in Black-Box Optimization", Theory of Computing Systems 39:525-544 (2004/2006).** Quote: "the class of black-box algorithms is not restricted enough ... NP-hard problems can have a polynomial black-box complexity." Prediction here: at the UNRESTRICTED grade no super-linear lower bound is known for Max-3SAT, and the model is by construction too generous. The corridor's coupon lives at the restricted grades (unary unbiased / specific algorithms), never the unrestricted grade.

**W8. Antipov, Buzdalov, Doerr, "Fast Mutation in Crossover-Based Algorithms", Algorithmica 84:1724-1761, 2022.** Quote: "This result is complemented by an empirical study which shows the effectiveness of the fast mutation also on random satisfiable MAX-3SAT instances"; the experiments use planted instances at density 4n ln n ("these are easy instances of the MAX-3SAT problem"). Prediction here: the runtime face at logarithmic density is per-algorithm and empirical; no lower bound. Consistent with W3/W4's density-preconditioned face.

**W9. SURFACED AND REFUSED at the source gate:** an August 2025 arXiv preprint claiming "Any simplicial algorithm solving random 3-SAT at alpha > 4.26 requires 2^Omega(n) queries" (arXiv 2508.13200, "An Intrinsic Barrier for Resolving P = NP"). Refused: unrefereed preprint; the model ("simplicial algorithm", simplex-containment oracle queries) is NOT the fitness-only access model the corridor's family is priced under; adopting it would be a budget-limit import of a wrong atom (Fig 6 :24, P-F1/P-F2 both implicated). The refusal is banked with its face named.

### The adversary bound's coupon-grade row, assembled

**[P2-ROW] For the corridor's exact family (planted ensemble, m = 4.26n, fitness-only access), no published fitness-only query lower bound exists. The known instruments and their exact applicability:**

1. **The conditional coupon (banked, precondition stated):** at any density m/n >= c ln n, the family's fitness-only query face is Theta(n log n) for the (1+1) EA class: Omega(n log n) whp (Sutton-Neumann, W3, via the unique-optimum coupon-collector argument, itself composed of LW12's W1 bound) and O(n log n) whp (Doerr-Hansen, W4 Theorem 2/3). The unary-unbiased grade: Omega(n log n) for any unique-optimum fitness (W1; sharpened to (1-o(1)) n ln n / p1 by W2).
2. **The precondition's measured face at the corridor's density:** at m/n = 4.26 (a constant), the solution space is whp exponentially large (W5: log beta/n = e^-Omega(4.26)), so the uniqueness precondition FAILS on the planted ensemble average; the unique-optimum coupon composes to vanishing weight. The conditional coupon is valid at exactly one till and the corridor's density is not it.
3. **The field's own open face:** the experiments of W4 (and the k-CNF extension in W3's Algorithmica paper) place the (1+1) EA's planted-model hardness peak at ~4.26 and state the critical density's location as an open problem. The corridor's family sits exactly on the field's named open face.
4. **The unrestricted grade:** no super-linear lower bound known; the model is too generous (W7). **The white-box face:** the naive planted ensemble is whp easy under unrestricted access (W6); this is a different access model and is never read across the seam (Run 1273's T5: the black-box coupon "prices query complexity and does not transfer to the white-box face where SAT's solvers live").

**Grade line: COUPON GRADE on every row.** This is a black-box query bound at the T5 face, never a white-box hardness claim, never a P=NP or P!=NP claim in either direction, never a lower bound against any circuit class. **No fresh compute was run; no new proof was attempted; the derivation Run 1273 estimated at minutes-class is re-priced by this search: the minutes-class estimate was available only if the bound were a reuse, and the reuse covers only the high-density precondition. At 4.26n the derivation is a new proof against the field's own open face, which is branch (c)'s shape for the derivation lane: priced (a field-grade open problem, not a minutes-class read), deferred.**

---

## TETHER (primary; the full 15-figure compliance table)

| Figure | Governing line (verbatim) | How the ruling upholds it |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." :22 "Aggregating across slots is how a live signal disappears into an average." | The bill face, the share face and the query face are three slots, each read separately; no single "E3 cost" scalar is stated. UPHELD |
| Fig 2 | :31-32 "Independence, between two frames, is how little they draw on the same evidence... Independence is what makes agreement mean something." :42 "Buy independence in proportion to the cost of being wrong." | The corridor's measured rows and the EA-theory theorems draw on disjoint evidence pools (instrument census vs. theorem); the corroboration at the 4.26-peak face is low-overlap, priced at coupon grade. UPHELD |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | W1/W2/W3's precondition (uniqueness/density) sits upstream of the bound; applying the bound without checking the precondition would be a reading taken below the break; the check is shown (W5). UPHELD |
| Fig 4 | :22 "Only methods cross up. Only head starts come down." :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | The theorems' METHODS (uniqueness argument, fitness-level method) are what imports; the corridor's particular bills do not port. The import's R_T is the precondition gap (4.26n vs c ln n), reported as the honest gap. UPHELD |
| Fig 5 | :42-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | The conditional coupon states cheaply, removes the "no bound known" confusion on the high-density face, leaves the 4.26 face unexplained and named. The branch table was bound before the run (:65-66). No REFUTED-kind row fired this loop. UPHELD |
| Fig 6 | :21-24 "MINT composes inside the closure and can never add an atom... Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives." | W1-W8 are imports debited per source; W9 refused as a wrong atom. :29-30: P1 ran INWARD (the record's own metering sharpened), P2 ran OUTWARD (the frame whose closure predicts the bound's shape); the two tracks not read against each other. UPHELD |
| Fig 7 | :35-36 "A room's agreement is variation, not a verdict... A chain of mirrors is one long room." | The EA-theory room differs in closure from the record's room (it holds theorems about ensemble runtimes); not a mirror chain; the agreement on the 4.26 face is a measurement match, never a verdict. UPHELD |
| Fig 8 | :39-43 "So a search that finds nothing is never a proof of absence... Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions." | The 4.26 lower bound is unreachable-at-this-budget (a new proof's bill), NOT underivable-in-principle: the instruction is defer-and-name, never import-a-fake-bound. The union's surplus is real (the theorems' shapes the record did not hold). UPHELD |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort... are not one hard question but several well-formed ones. Split it rather than search." :43 "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." | The question was split into P1/P2 before searching; for P2: verdict (the bound is not in here), lookup (the EA frame holds the high-density shape), narrowing (the precondition fails at 4.26). UPHELD |
| Fig 10 | :42-43 "A verifier that can reconstruct the claim cannot verify it." :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right." | The coupon's soundness face is the access-model non-transfer (the black-box checker cannot reconstruct the white-box claim). Every row carries its receipt (the census JSONs, the theorems quoted with venue and year). UPHELD |
| Fig 11 | :39-40 "capability is a property of agent-and-habitat, never of the agent alone." :70 "A test harness is a substituted habitat." | The metering's cost curve is a property of instrument-and-population, priced in its habitat; the literature's easy planted instances (4n ln n, W8) are a substituted habitat, never read as the corridor's 4.26 face. UPHELD |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds." | The query-count coupon and the corridor's probe bill are different currencies; held apart, never summed, never averaged (P-F3). UPHELD |
| Fig 13 | :115-118 "The set is closed. The arrangements are not... a frame can search without end and still not arrive: infinite effort inside a finite reach." :134-135 "Unreachable is a verdict here, not a silence." | The density axis is the arrangement dimension: the known bounds at other densities are the same atoms arranged elsewhere; the 4.26 face is unreachable by arranging them; the unreachability is stated as a verdict with its receipts. UPHELD |
| Operators | :63-67 "A bond costs what it could have been. The price of an arrangement is the choice it records..." :70-78 (negation as refusal) | The price form is stated as a product of its two recorded choices (population x per-carrier); the refusals (W9; the white-box transfer) are written as negations, not deletions. UPHELD |
| Symbols | :R "the residual... always a slice: what cannot be perceived yet is residual and simply cannot be read." | The falsifier rows are residuals with named slices: the between-order gap (P1) and the 4.26 lower-bound gap (P2), both carried, neither closed. UPHELD |

No figure line was strained. The silent-face check: no figure is silent on the question's priced quantities; every figure above is applied or carries the row's slice.

---

## TRIANGULATION

- **[P1]:** the two-factor form is corroborated by two independent evidence pools: the census receipts (24 and 25, both full-population fires) and the composition identity (pop ratio x ppc ratio = the direct bill ratio, 2.42391 vs 2.4239). The population factor alone was already banked (Run 1188); the per-carrier factor is the new measured face. Triangulated at the record side.
- **[P2]:** the gap row is corroborated by two low-overlap sources: the field's own theorems (every lower bound preconditioned on density >= c ln n or uniqueness) and the field's own experiments (the hardness peak at ~4.26, the critical density named open). The corridor's Run 1273 T5 face independently predicts the coupon's non-transfer. Triangulated.

---

## VERDICT (from the figures, the two landing rows)

**[P1 ROW, BRANCH (a)]:** E3's price form = Bill(n) = Population(n) x ProbesPerCarrier(n); the population factor x2.012/width (drifting down, measured 2.0118 at 25); the per-carrier factor x~1.21/width (6,408 -> 7,776 -> 9,369); the bill's growth x2.4239/width measured 24->25; the increment series (+0.320/+0.335/+0.322/+0.338/+0.312) is the share face's per-width marginal cost, a different quantity from the bill's growth, never averaged. The shape: NOT linear-in-population; per-carrier is the price-bearing face. The falsifier (a super-constant constructor gap re-prices the within-order row) NOT FIRED: the firing condition is between-order, which has no instrument; armed, named unmeasured. Cost if wrong: the within-order near-optimality row's fine print (the 5x constant). Undoable: yes, the row re-prices on a between-order instrument or on a 26-28 ppc divergence. Reversed by: a measured between-order comparison, or a per-carrier growth face leaving the x1.2 band at 26-28.

**[P2 ROW, BRANCH (b)]:** The adversary query lower bound for the planted-3SAT fitness family under fitness-only access AT THE CORRIDOR'S EXACT DENSITY does not exist in the literature: the field's own record says so (every published bound preconditioned on uniqueness/density >= c ln n; the hardness peak at ~4.26 named an open problem by the field's own papers). The conditional coupon banks: at density >= c ln n the family's query face is Theta(n log n) for the (1+1) EA class and Omega(n log n) unary-unbiased, precondition uniqueness whp, which is FALSE at 4.26n (the solution space is whp exponentially large). COUPON GRADE throughout: a black-box query bound, never a white-box hardness claim, never a P=NP or P!=NP claim, no lower bound against any circuit class. The derivation lane re-priced: not a minutes-class reuse; a field-grade open problem; deferred, priced. Cost if wrong: the T5 face's fine print only (a query-count coupon); the record's rows stand unchanged. Undoable: yes. Reversed by: a refereed planted-SAT fitness-only lower bound at constant density, or a uniqueness theorem at m/n = O(1).

---

## THE NEXT MOVES

1. **[P1's falsifier lane] the 26 fire's ppc face:** the next census fire (26, population projected ~37.4M under the drift form) measures the per-carrier factor's third point; a measured PPC outside the x1.2 band re-prices the bill's growth law; the population law's check (the ~2.0113 drift form) rides the same fire. The main session's gate.
2. **[P2's derivation lane] DEFERRED, priced:** a fitness-only query lower bound for the planted ensemble at constant density is the field's own open problem (W4's quote); the record's attempt would be a new proof, not a reuse. Parked beside the WITNESS leaf, riding the same bill's shape.
3. **[The between-order instrument] stays the named start for E3's pricing itself** (watson_levin3ways :181): the within-order near-optimality row's falsifier and E3's constructor pricing both wait on it.
4. **The W9 refusal** is banked in the refusal ledger: the simplicial-algorithm 2^Omega(n) claim is not consumable at any till.

## SAY WHAT YOU DO NOT KNOW, AND THE CLOSURES SEARCHED

- Not known: whether the corridor's enumeration order is the corridor's optimal order (banked absence, no instrument).
- Not known: any fitness-only query lower bound for the planted ensemble at m/n = 4.26 (the field's open face; the searched closure named above: the unbiased black-box literature, the planted-SAT EA runtime literature, the black-box foundations, the SQ neighborhood surfaced-and-refused where the access model did not match).
- Not known: the corridor family's planted-ensemble subtype beyond Run 1273's "planted-solution ensemble" wording (naive uniform vs xk-biased quiet planting); named as part of the gap, never filled by assumption.
- Not known: the PPC curve at widths 13-22 at full-population census depth 4 (only the 23 G3 sample and the 24/25 full fires are banked; the curve's two measured points + one sample point price the form; the lower widths' census runs were on other instruments and are not re-read here).

## Sources

- Lehre and Witt, Algorithmica 2012 (Springer): https://dl.acm.org/doi/10.1007/s00453-012-9616-8
- Doerr, Janett, Lengler, Algorithmica 2024: https://doi.org/10.1007/s00453-024-01258-9
- Sutton and Neumann, PPSN 2014: https://cs.adelaide.edu.au/~frank/papers/PPSN14-SAT.pdf ; the Algorithmica k-CNF extension: http://cs.adelaide.edu.au/%7Efrank/papers/Algorithmica-SAT.pdf
- Doerr and Hansen (GECCO 2015, "3-CNF Formulas Based on Fitness-Distance Correlation"): http://www.cmap.polytechnique.fr/~nikolaus.hansen/proceedings/2015/GECCO/proceedings/p1415.pdf
- The (1+(lambda,lambda)) GA on planted Max-3SAT (GECCO 2017): https://doi.org/10.1145/3071178.3071297
- Antipov, Buzdalov, Doerr, Algorithmica 2022: https://arxiv.org/abs/2004.06538
- Krivelevich et al., planted k-SAT complexity (SICOMP 2013): https://doi.org/10.1137/16m1078471
- Coja-Oghlan et al., the random satisfiable process: https://doi.org/10.48550/arxiv.0807.4326
- Droste, Jansen, Wegener, Theory of Computing Systems (black-box foundations): https://doi.org/10.1007/s00224-004-1177-z
- Doerr's TCS survey (black-box complexities of combinatorial problems): https://doi.org/10.1016/j.tcs.2012.10.039
- REFUSED, surfaced only: arXiv 2508.13200 (2025), the simplicial-algorithm claim.

**NO P=NP OR P!=NP CLAIM ANYWHERE; P VS NP: OPEN. The black-box bound is a COUPON-GRADE row, never a white-box hardness claim, never a lower bound against any circuit class. The two purchases were priced separately and never averaged. Circle.**
