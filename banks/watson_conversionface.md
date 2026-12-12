# The Conversion-Face Audit (Run 1290, banked 2026-12-12)

Loop question (one, well-formed): does the conversion face close - can an exact combinatorial explanation of S (an ARG + mutation placement consistent with S under the infinite-sites model, produced at the poly-grade by ARGinfer's initial construction or the poly exact combinatorial cases) be converted in poly time into (History', r') with H_constrained(History', r') = S byte-exact, the initial population the map's fixed stationary P_0, and the mutation draws within the legality band?

Mode: **specified** (candidate-grade audit; nothing here is settled by the ground; no P=NP or P!=NP claim anywhere).

Provenance: this is Run 1289's named next room (watson_argthread.md: the machinery face CHECKED AND CLOSED, sub-bill 1 narrowed to the conversion face). The room differs from the last (a conversion audit over the output-space gap, not another machinery audit) and matches the surfaced residual (does the conversion close) (Fig 7 :36).

Direction check (C2, filed before the audit): the pre-registration below was drafted BEFORE the audit, both branch directions refusable. One pre-registered row is itself bound as a refusable preference, not a term: the pre-registration's S2 and S5 framings hold the shape "the conversion discards detail the DTWF needs, therefore the conversion is obstructed." That shape was carried as a candidate claim and put to the refusable test per step (does byte-exactness require the discarded detail?). The audit's outcome on that shape is reported in the rows, not assumed.

## SEARCHED (first)

The record was searched before the world: H_constrained's definition, the OWF clauses, the two refusal constructions, the machinery audit's three-face method, and Run 1289's landing (the representational gap priced; "the conversion's existence per realization is not established by the paper") are banked in watson_meiosis_owf.md, watson_hcandidate.md and watson_argthread.md and reused verbatim. No prior run read the DTWF-to-ARG conversion literature; Run 1289 priced it absent explicitly ("Whether any continuous-time CwR ARG converts to a DTWF realization at all ... was not settled by the sources read; the conversion face is the named next room precisely because nothing read prices it"). The world read was owed and taken.

World reads (read this loop, not assumed):

1. **Kelleher J, Thornton KR, Ashander J, Ralph PL (2018), "Efficient pedigree recording for fast population genetics simulation", PLoS Comput Biol 14(11):e1006581.** Read: the recording algorithm (Algorithm W: a forward Wright-Fisher simulation that records the genealogical history as node and edge tables), and the tree-sequence simplification section (the four simplification properties; the paint-pot description).
2. **Wong Y, Ignatieva A, Koskela J, Gorjanc G, Wohns AW, Kelleher J (2024), "A general and efficient representation of ancestral recombination graphs", Genetics 228(1):iyae100 (PMC11373519).** Read: the gARG definition and its pedigree embedding (Fig 1), the eARG encoding, ancestral material and sample resolution, the eARG-to-gARG two-step conversion (Fig 3), the levels of simplification (Fig 5, Appendix G), and the inference-uncertainty discussion. CITATION CORRECTION (logged, nothing edited): PMC11373519 is Wong et al. 2024; the prior bank's source line pairing that id with "Lewanski, Grundler, Armstrong, Genetics 2024" is corrected here; Lewanski et al.'s own id was not re-verified this loop.
3. **Bhaskar A, Clark AG, Song YS (2014), "Distortion of genealogical properties when the sample is very large", PNAS 111(6):2385-2390.** Read: abstract, the model comparison (multiple and simultaneous mergers), the hybrid method.
4. **Nelson D, Kelleher J, Ragsdale AP, Moreau C, McVean G, Gravel S (2020), "Accounting for long-range correlations in genome-wide simulations of large cohorts", PLoS Genet 16(5):e1008619 (PMC7266353).** Read: main text (motivation, lineage counts, the DTWF implementation).
5. **Kelleher J, et al. (2021), "Efficient ancestry and mutation simulation with msprime 1.0", PMC9176297.** Read: the DTWF model description and the hybrid model (Nelson et al. 2020's model details priced as read secondhand here).
6. **tskit simplification documentation (tskit.dev/tutorials/simplification.html).** Read: the simplify description ("Any nodes, edges, and mutations ... that are not needed to represent that ancestry are discarded").

No figure line in the corpus governs coalescent-to-Wright-Fisher conversion as a quantity; the figures govern the audit's shape, the world prices the conversion's faces.

## THE PRE-REGISTRATION (before the audit)

### The conversion's steps (each with the refusable test attached)

- **[S1 THE TIME-DISCRETIZATION]** the ARG's continuous time -> the DTWF's generation index. Refusable test: does byte-exactness of S require the continuous precision, or only a CONSISTENT generation ordering?
- **[S2 THE POPULATION-SCALING]** the ARG's limit-object lineage structure -> a finite-N pedigree embedding. Refusable test: does the explanation's structure embed at the map's fixed (P_0, T, N), and is any of what the ARG discarded NEEDED rather than fabricable?
- **[S3 THE P_0 EMBEDDING]** the sample-relative ARG -> the population-absolute history from the fixed stationary P_0. Refusable test: does the preimage need P_0 RECOVERED from S, or is P_0 a constant of the map with only the ancestry constrained?
- **[S4 THE MUTATION-DRAW LEGALITY]** the mutation placement -> the mutation draws within the legality band. Refusable test: are the draws an input the conversion must name (construct) or an output it must recover?
- **[S5 THE RANDOMNESS VECTOR]** the ARG's structure -> the full r' (parent choices, crossover breakpoints, mutation draws). Refusable test: at the any-preimage quantifier, is the unconstrained remainder of r' a loss or a free variable?

### Falsifiers

- **CF-F1:** a step's loss smoothed. Per step the loss is named exactly, including "no loss for this task" where it is none.
- **CF-F2:** the conversion claimed poly-time without the steps' costs priced. Per step the computability grade and the cost's size are stated.
- **CF-F3:** the direction of the limit confused. The ARG is the DTWF's limit, not the other way; the conversion runs AGAINST the limit's direction; wherever that bites, the honest face is named, not hidden.

### Branch table (bound in advance)

(a) the conversion closes at poly grade [all steps lossless and poly]: the machinery's output IS a preimage route; the conditional candidate DIES at the conversion face. (b) the conversion carries NAMED LOSSES [per step the loss and the price]: the conversion face OPEN; sub-bill 1 stays open with its face exact. (c) the conversion is IMPOSSIBLE information-theoretically: the losses destroy the information the preimage needs.

## THE AUDIT, PER STEP (per-step rows, never averaged)

### S1 THE TIME-DISCRETIZATION

- **Input:** the explanation's ARG with continuous (or ARGinfer-continuous) node times.
- **Operation:** longest-path ranking into generation indices with slack padding; every ARG edge becomes at least one generation, because the DTWF's parents are drawn from the immediately previous generation.
- **Cost: POLY, constructible** (a topological order plus padding, linear in the ARG's size).
- **Loss: NONE for this task.** The continuous times do carry more information than generation indices (the pre-registration's face is real as a fact about the objects), but the test REFUSES the inference: the preimage does not need the continuous times; it needs a consistent generation ordering, and the any-preimage quantifier makes the ordering choice free. The discarded precision is not consumed by byte-exactness.
- **Direction (CF-F3):** the step runs against the limit's direction. What it re-supplies is the generation grid the limit dropped, and the grid was dropped as free detail, not as constraint.
- **Residual named (a check, not a loss):** events within one generation window must be orderable compatibly (a partial-order check), and the padded total height must fit within the map's fixed T (the T-fit check). The outcomes on the machinery's actual outputs are unknown.

### S2 THE POPULATION-SCALING

- **Input:** the explanation's ARG (sample-relative, limit-object structure).
- **Operation:** embed the ARG into a DTWF pedigree: each ARG node becomes a haploid genome in a generation; each recombination becomes one diploid parent whose two genomes carry the left and right inheritance intervals (exactly the gARG-of-pedigree structure: Wong et al. 2024, Fig 1, "the gARG for a given set of individuals is embedded in their pedigree"); each coalescence becomes two lineages choosing the same parent genome; distinct genomes allocated within N per generation.
- **Cost: POLY, constructible** (allocation over the ARG's nodes and edges; N is the map's fixed parameter).
- **Loss: THE REALIZABILITY FACE, named as a CHECK the explanation can FAIL, not as an information loss.** World-priced, three sub-faces:
  1. **The lineage-excess face.** Nelson et al. 2020: "for 10,000 samples the number of lineages in the coalescent simulation increases very rapidly to reach 10 times the haploid population size 2N"; and "In the Wright-Fisher simulation, the initial growth in number of lineages is much slower and can never exceed the haploid population size, regardless of sample size." A DTWF history cannot realize an explanation whose extant-lineage count exceeds N at any generation. At genome scale this is a NAMED FAILURE CLASS of the conversion: CwR-produced explanations exist that no DTWF history at the map's fixed N realizes.
  2. **The ancestor-excess face.** Nelson et al. 2020: "whereas diploid individuals carry at most 2^t ancestors at generation t in the past, coalescent simulations allow for many more ancestors." Per sample, the same shape: an explanation can demand more ancestors in the last t generations than the map's fixed (N, T) can hold.
  3. **The one-parent-per-gamete face.** Nelson et al. 2020: the DTWF implementation "model[s] the number and spatial distribution of breakpoints as a Poisson process ... This model ensures that each gamete has a unique diploid parent." A CwR explanation whose recombination structure requires inheritance paths incompatible with one diploid parent per transmission fails the embedding.
- **Direction (CF-F3):** this is where the limit's direction bites hardest, and the honest face is named: the limit object permits structures the pre-limit population cannot hold (lineage counts above N; ancestors above 2^t). "The ARG discarded the detail the DTWF needs" is REFUSED as a loss claim; what is TRUE is that the ARG's own structure can be ILLEGAL at finite N. The obstruction is legality, not information.
- **Typicality row (priced separately, never blended with legality):** where the embedding succeeds, the converted history lacks the structures the DTWF typically carries: "a significant number of multiple- and simultaneous-merger events under the DTWF model, which are absent in the coalescent by construction" (Bhaskar, Clark, Song 2014), and the back-and-forth recombinations between two parental lineages (Nelson et al. 2020, Fig 1). The converted history is legal but measure-atypical. This loss is carried by the explanation, not created by the conversion.

### S3 THE P_0 EMBEDDING

- **Input:** the explanation's ARG (its roots are the sample's MRCAs).
- **Operation:** P_0 is a constant of the map, not an input. Place the explanation's root lineages as a subset of P_0's genomes at generation 0; fabricate the rest of P_0 and all non-ancestral descent from the map's own stationary law.
- **Cost: POLY, constructible** (fabrication is sampling under the map's law; N x T x n total).
- **Loss: NONE for this task.** The pre-registration's framing ("the conversion needs the P_0 the sample does not determine") is REFUSED by the test: the preimage does not need P_0 RECOVERED from S; P_0 is fixed by the map, and the ancestry it must hold is constrained only where the explanation places lineages. The sample-relative root structure is EMBEDDED, not converted. The discarded non-ancestral ancestry is fabricable at the quantifier.
- **Residual named (the T-fit check, shared with S1):** the explanation's padded height must fit within the map's fixed T. If it does not fit, THIS explanation converts to no preimage: a check outcome, priced; not a loss.

### S4 THE MUTATION-DRAW LEGALITY

- **Input:** the explanation's mutation placement (per SNP, on a branch).
- **Operation:** for each SNP, schedule the mutation draw in the generation where the carrying lineage sits, applied to the embedded lineage's genome; every other mutation draw is set to no-change.
- **Cost: POLY, constructible.**
- **Loss: NONE. The face CLOSES.** The draws are INPUTS of the preimage (r' includes the mutation draws): the conversion NAMES them, it does not recover them. The ISM's one-mutation-per-segregating-site density is inside any reasonable legality band (Run 1289's row stands, reused verbatim). Byte-exactness of S is by construction: the placed draws reproduce S exactly.
- **Direction:** no limit-direction face; the mutation process is on both sides of the limit.

### S5 THE RANDOMNESS VECTOR

- **Input:** the embedding's choices and the map's law.
- **Operation:** assemble r' = (the ancestral parent choices: fixed by the embedding; the ancestral crossover breakpoints: the explanation's recombination positions; the ancestral mutation draws: the placed ones; the filler parent choices, crossover breakpoints and mutation draws: fabricated at the map's law).
- **Cost: POLY in (N, T, n), constructible.**
- **Loss: NONE for this task.** The pre-registration's framing ("converting back = REGUESSING the randomness") is REFUSED at the quantifier: the any-preimage task does not ask for the TRUE randomness vector; it asks for ANY r' consistent with the output. The unconstrained components are free variables, and free variables are fabricable by sampling in poly time. The explanation carries exactly the constrained component.
- **The figure's own analogue (Fig 13 :127-129):** "Nothing about a composed term tells you, from looking at it, which route produced it ... the order is not recoverable from the artefact. It is recoverable from the lineage." S is the artefact; the ARG explanation is a partial lineage record; the DTWF preimage is the full lineage; the remainder the artefact never carried is fabricable, not unknowable.

## THE TOTAL FACE

- S4 and S5 close: lossless, poly, constructibly.
- S1, S2 and S3 carry NO information loss for the byte-exact task. Each carries CHECKS (orderability, T-fit, lineage-excess, ancestor-excess, one-parent-per-gamete) that are poly-time computable and whose outcomes on the machinery's actual outputs are UNKNOWN: nothing read prices whether ARGinfer-class CwR explanations embed in a DTWF history at the map's fixed (P_0, T, N), and the literature prices a named genome-scale failure class (the lineage-excess face).
- The one TRUE loss the conversion carries is NOT in its steps: the MEASURE-TYPICALITY of the converted preimage (the explanation's over- and under-reticulation transfers into the history's recombination structure; the converted history lacks the DTWF's simultaneous mergers and back-and-forth recombinations). Whether that loss matters is exactly the measure's reading: under the bill's distributional-inversion clause AS BANKED ("the preimage must lie in the coalescent support"), a legal DTWF history is in the support and the loss does not block the preimage; under a typicality reading it does. Sub-bill 3 carries this, and it is now load-bearing for sub-bill 1.

## THE ADJUDICATION

**Branch (b) fires: the conversion face is OPEN with the losses named.** The audit's structural finding, stated on every row: **the losses are NOT in the conversion's computational steps.** The steps close at poly grade constructibly (the audit's positive face, priced honestly, never smoothed). The two named obstructions:

1. **THE REALIZABILITY FACE (embeddability).** An ISM-consistent CwR explanation can carry structures no DTWF history realizes at the map's fixed (P_0, T, N): lineage counts above N, ancestor counts above 2^t, recombination structures above one diploid parent per gamete. The embeddability check is poly-time computable; its TOTALITY on the machinery's output class is unknown; at genome scale a named failure class is world-priced.
2. **THE MEASURE FACE.** Where the embedding succeeds, the converted preimage is legal but typicality-atypical; whether that satisfies the bill's premise is sub-bill 3's support-vs-typicality ambiguity, now load-bearing.

**Branch (c) does NOT fire.** No information-theoretic barrier exists in the conversion direction: the any-preimage quantifier converts the ARG's discarded detail from "lost" to "fabricable" (the audit's load-bearing finding, and the correction of the pre-registration's S2/S5 framing, filed under C2 and reported, not buried: A8).

**Branch (a) does NOT fire.** The conversion does not close unconditionally: the realizability face and the measure face are named obstructions, and the composed route's success is a product (Fig 5 :41), any factor at zero stopping it.

**The bill's sub-bill 1, final shape: NARROWED to the composed construction's success probability.**

```
A_composed(S) = explanation (the machinery) then conversion (the audit's steps)
success = machinery-success AND embeddability AND the measure reading
machinery-success: unknown (Run 1289: the initial construction is a heuristic,
  termination on all inputs unstated)
embeddability: unknown, with a named genome-scale failure class (the
  lineage-excess face)
the measure reading: open (sub-bill 3, support vs typicality)
```

Per regime, never averaged (A4): at small sample and short region, the regime where the CwR approximates the DTWF well (Bhaskar, Clark, Song 2014's validity rows), the composed construction is a LIVE third-construction candidate and the candidate's evasion face is live there. At genome scale, the lineage-excess face prices the composed construction toward failure. The question stays OPEN, with the compound now exact.

Sub-bill 2 (the bill proper): unchanged, unwritten anywhere found. Sub-bill 3 (the measure): SHARPENED: the support-vs-typicality reading is now load-bearing, priced as this audit's second deliverable.

**Next move (one well-formed question for the next loop):** Is the DTWF-embeddability check TOTAL or PARTIAL on the machinery's output class: can an ARGinfer-class CwR explanation of S fail to embed in any DTWF history at the map's fixed (P_0, T, N), and on what named class of samples? Falsifier-bearing: if a concrete explanation class provably fails (the lineage-excess construction made formal), the composed route of sub-bill 1 dies on that class and the next room is the explanation class itself (the galled-tree exact cases' embeddability).

## No-claim discipline (paramount)

No P=NP and no P!=NP claim appears anywhere in this bank. The audit prices a CONSTRUCTION (five steps, each with its cost and its loss named) and TWO obstructions (realizability, measure); it does not establish hardness and it does not claim tractability beyond the priced steps. H_constrained remains a CONDITIONAL candidate: C1/C3 by construction, C2 open. The composed route's viability is priced per-step and per-regime; nothing averaged; the branch-(c) refusal is by the quantifier's own structure (fabricable vs recoverable), not by a lower bound. No absence claim: what is unknown is named as unknown.

## The figure census (all fifteen, applied or silent)

| figure | line (verbatim) | application here |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | per-step rows S1-S5, per-face sub-rows, per-regime rows; no averaged row exists |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | the papers' performance rows are frame-internal; the preimage conditions are the external check; carried from Runs 1288-1289 |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | the preimage conditions (byte-exact replay, DTWF r', fixed P_0, fixed (N,T), the band) are the anchor; they did not move to accommodate the conversion's steps |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the tskit-family sources (Kelleher et al. 2018; Wong et al. 2024; msprime 2021; Nelson et al. 2020) share one pool, counted once; the separate pool is Bhaskar, Clark, Song 2014 plus the definition's own clauses |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | the conversion's computable steps work (poly, constructible); the break is the realizability and measure faces; no polish of the construction rescues the embeddability check |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | no verdict banks on presumed embeddability or presumed failure; the check's outcomes are priced unknown, not assumed either way |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | the per-step conversion-audit method (input, operation, cost, loss, direction) is reapplicable, generalized from Run 1289's three-face shape |
| Fig 4 | :27-29 "The transform between scales loses information, and that is the point. Going up throws away detail ... the trip is not reversible, and something carried up and brought back down will not match what was sent." | THIS LOOP IS the round trip: DTWF->ARG is the upward transform (the simplify projection, Kelleher et al. 2018), the conversion is the downward leg, and R_T is measured per step; the any-preimage quantifier is what makes the mismatch fabricable rather than fatal |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | the priced remainder (the embeddability question, the measure reading) is the gap, reported honestly |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | the composed route's success is a product: machinery-success x embeddability x the measure reading; any factor at zero stops it |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the audit's bargain: stating the five steps' prices plus the two named obstructions costs less than either an unearned closure claim or an unpriced "unprovided conversion" |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over." | the pre-registration's S2/S5 loss-shape is refused by its own refusable test; nothing deleted; the audit reports the refusal as the direction check's outcome |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | the conversion's construction composes from the record's own atoms (the DTWF definition, the gARG pedigree embedding, the fabrication move at the map's law); no import was needed to build the steps |
| Fig 6 | :29-30 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it?" | inward: is the DTWF-embeddable class adequate to hold CwR explanations (the realizability check, open); outward: the hybrid simulators (msprime dtwf, ARGON) RESAMPLE histories, they do not convert - a different quantity, named and not imported |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | Run 1289's "the conversion is unprovided" face is replaced by a priced conversion; that face's standing to be composed over falls because something was added |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the room differs (a conversion audit, not a machinery audit) and matches Run 1289's surfaced residual (the conversion face) |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | no reverse-conversion construction found in the literature read is an absence, not a proof the conversion cannot close; the composed route's success stays open |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | the embeddability outcome is unreachable-at-this-budget: the remedy is the named check and the next room, not a new atom |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | the one question was split into five steps by pre-registration, each priced separately |
| Fig 9 | :54-59 "A bundled problem is usually a union of overlapping conditions ... the residue is finally describable." | the pre-registration's "conversion face" was a union; unbundled, what remains is categorically different: two named obstructions (legality, measure), not a harder case of a missing conversion |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | inverted as in Runs 1287-1289: the conversion is a would-be reconstructer, and the audit's finding is that it CAN reconstruct a legal preimage when the explanation embeds - which would fire the evasion IF the composed route's success probability is non-negligible; that probability is the open face |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | every quote carries venue/year; the ground is the construction, the definition, and the world rows, independently checkable |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | the conversion's capability is priced as construction-and-output-class: the steps work on the embeddable class; the question is whether the machinery's explanations land in that class |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the hybrid DTWF/coalescent simulators are substituted habitats: they resample histories from the models rather than convert between them; their existence prices the sampling face, never the conversion face |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... A recipe that names only its ingredients has recorded half of itself." | the DTWF preimage's bond is the generation-indexed draw vector; the ARG's bond is the interval-annotated ancestry; the conversion is a re-bonding of the same ingredients, and the re-bond's missing half is fabricable at the quantifier, not unrecoverable |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits: the papers and the construction; actions: what would settle the embeddability question and the composed success probability; held apart |
| Fig 13 | :127-129 "Nothing about a composed term tells you, from looking at it, which route produced it ... the order is not recoverable from the artefact. It is recoverable from the lineage." | the audit's exact analogue: S is the artefact, the ARG explanation is a partial lineage record, the DTWF preimage is the full lineage; the remainder is fabricable, not unknowable |
| Operators | :73-74 "Negation is the refusal of a claim." | the branch-(b) verdict negates the closure claim; nothing removed from the record; sub-bill 1 survives, narrowed |
| Symbols | :56-59 "How much residual remains once phi explains what it can. ... May be greater than zero." | the leftover is nonzero and priced: the embeddability question, the composed success probability, the measure reading, the bill proper |

## Unknowns, named

- The embeddability check's totality on ARGinfer-class outputs is unknown; nothing read prices whether the machinery's CwR explanations embed at the map's fixed (P_0, T, N).
- Whether the lineage-excess face fires on the CwR ensemble's TYPICAL samples at the map's parameters (the typical sample's own ARG may be non-embeddable at genome scale) is open; the Nelson et al. 2020 rows price the simulation regime, not the map's ensemble directly.
- The eARG one-crossover encoding versus the DTWF's Poisson-multi-breakpoint transmissions: the converted history's per-transmission breakpoint count is lower than typical; priced as typicality, never as legality.
- The exact legality-band formalization (Run 1288's open parameter) is unchanged.
- Citation correction logged: PMC11373519 is Wong et al. 2024; the prior bank's pairing of that id with Lewanski et al. is corrected in this bank's source list; Lewanski et al.'s own id was not re-verified.
- The poly grades of the steps are readings of the constructions' structure (as in Run 1289), marked as readings; no formal complexity statement was found in anything read for the conversion itself, because the conversion, as an object, appears nowhere in the literature read (the absence is a SEARCHED result).

## Sources

- Kelleher J, Thornton KR, Ashander J, Ralph PL (2018), "Efficient pedigree recording for fast population genetics simulation", PLoS Comput Biol 14(11):e1006581 (PMC6233923)
- Wong Y, Ignatieva A, Koskela J, Gorjanc G, Wohns AW, Kelleher J (2024), "A general and efficient representation of ancestral recombination graphs", Genetics 228(1):iyae100 (PMC11373519)
- Bhaskar A, Clark AG, Song YS (2014), "Distortion of genealogical properties when the sample is very large", PNAS 111(6):2385-2390
- Nelson D, Kelleher J, Ragsdale AP, Moreau C, McVean G, Gravel S (2020), "Accounting for long-range correlations in genome-wide simulations of large cohorts", PLoS Genet 16(5):e1008619 (PMC7266353)
- Kelleher J, et al. (2021), "Efficient ancestry and mutation simulation with msprime 1.0", e1009699 (PMC9176297); tskit simplification documentation (tskit.dev)
- Prior-run definitions reused verbatim: watson_meiosis_owf.md (Run 1287), watson_hcandidate.md (Run 1288), watson_argthread.md (Run 1289)
