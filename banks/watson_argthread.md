# The ARG-Threading Right-Inverse Check (Run 1289, banked 2026-12-12)

Loop question (one, well-formed): does the known poly-time ARG-consistency machinery (ARGweaver's threading; ARGinfer's initial-ARG construction) take the sample genomes S and PRODUCE (History', r') with H_constrained(History', r') = S in poly time [which would REFUSE the conditional candidate at its own evasion face], or does the machinery's output fail the preimage conditions, the approximations pricing the gap?

Mode: **specified** (candidate-grade check; nothing here is settled by the ground; the hardness faces remain unproven; no P=NP or P!=NP claim anywhere).

Provenance: this is Run 1288's named next room (watson_hcandidate.md, the third-construction question, sub-bill 1). The room differs from the last (a right-inverse check over existing machinery, not another unrestricted variant) and matches the surfaced residual (does the evasion fire?) (Fig 7 :36).

Direction check (C2, filed before the check): the pre-registration below was drafted BEFORE the check, both branch directions refusable; the sought-for shape (the machinery killing the candidate, OR the candidate surviving) is refusable by the same test as anything else.

## SEARCHED (first)

The record was searched before the world: H_constrained's definition, the OWF clauses C1/C2/C3, the two refusal constructions (the constant-history face and the mutation-bridge face), and the bill's three sub-parts are banked in watson_hcandidate.md and reused verbatim. No prior run read the ARG machinery's algorithmic cores at the output-guarantee grade (Run 1288 priced the complexity rows; it did not read the papers' output statements). The world read was owed and taken.

World reads (read this loop, not assumed):
1. **ARGweaver**: Rasmussen, Hubisz, Gronau, Siepel, "Genome-Wide Inference of Ancestral Recombination Graphs", PLoS Genetics 2014, e1004342. Read: abstract; The Sequentially Markov Coalescent; The Discretized SMC; The Threading Problem; Markov Chain Monte Carlo Sampling; the simulation results. (First fetch attempt hit a wrong PMC record; corrected to the PLOS article page; logged.)
2. **ARGinfer**: Mahmoudi, Koskela, Kelleher, Chan, Balding, "Bayesian inference of ancestral recombination graphs", PLoS Comput Biol 2022, 10.1371/journal.pcbi.1009960. Read: full main text including the Methods (the CwR prior, the likelihood, the six proposal types, the acceptance ratio).
3. **ARGinfer S1 Text** (supplementary PDF, downloaded and read in full, 13 pages): the Initial ARG construction's two operations and step list; Recording mutations; the proposal-type details.

No figure line in the corpus governs posterior-sampling machinery's lift to an inverter; the figures govern the check's shape, the papers price the faces.

## THE PRE-REGISTRATION (before the check)

### The preimage conditions (the anchor, unchanged from Run 1288)

H_constrained: the initial population fixed at stationarity (a constant of the map); the rates fixed; the input = the randomness r' alone; the forward map is discrete-time Wright-Fisher, poly per generation; the inversion task under the distributional-inversion clause (the preimage must lie in the coalescent support, the measure named CwR, not SMC) or under a legality band on the mutation draws. A preimage of S is a pair (History', r') in the map's domain with H_constrained(History', r') = S exactly.

### The faces, stated first

- **[RT-1 THE EXACT-PREIMAGE FACE]** Does the machinery's output satisfy H_constrained(History', r') = S EXACTLY [the forward replay of the produced history reproduces the sample BYTE-EXACT], or only approximately [the SMC approximation, the threading's local moves, the likelihood-based rejections]?
- **[RT-2 THE POLY-TIME FACE]** Is the machinery's runtime poly in the sample's size [the threading's per-genome cost, the MCMC's iterations; the MCMC's ITERATION COUNT IS THE HIDDEN COST FACE: is the threading's output poly-time or MCMC-time]?
- **[RT-3 THE DETERMINISM FACE]** Is the machinery's output deterministic [a function of S] or MCMC-random [a SAMPLE from the posterior, not a function, which the OWF inversion task requires]?

### Falsifiers

- **RT-F1:** the machinery's approximate output counted as a preimage [the exactness face: the SMC approximation is not H_constrained].
- **RT-F2:** the MCMC's posterior sampling counted as a function [the inversion task needs A(ALL, S) deterministic per the OWF definition; a posterior sampler is not an inverter].
- **RT-F3:** the machinery's guarantees inherited without reading [the papers' actual statements checked, never assumed; an unread detail priced as absent, not assumed].

### Branch table (bound in advance)

(a) the machinery COMPUTES an exact poly-time preimage: the conditional candidate DIES at its own evasion face; the next room named. (b) the machinery does NOT: the gap priced per face [exactness / determinism / poly-time]; the conditional candidate SURVIVES the evasion face at that grade, with the honest face stated: the machinery is not a right inverse, but its absence is not a hardness proof either. (c) the faces partially check: per-face rows.

## THE CHECK, PER MACHINERY (per-face rows, never averaged)

### Machinery 1: ARGweaver's threading (Rasmussen et al. 2014)

**What the machinery actually is (read from the paper):**

- The output object is an ARG under the **Discretized Sequentially Markov Coalescent (DSMC)**: the SMC prior with time discretized into a user-set number of intervals, at most one recombination per adjacent site pair, and a Jukes-Cantor mutation model. Paper: "The DSMC approaches the SMC as the number of intervals and the sequence length grow large"; "we assume a Jukes-Cantor model for nucleotide mutations along the branches of the tree"; "while the recombinations are required to define the ARG completely, the probability of the sequence data given the ARG depends only on the local trees."
- The threading operation: "The key idea of our approach is to sample an ARG of n chromosomes conditional on an ARG of n-1 chromosomes, an operation we call 'threading.'" The threading samples the coalescence threading from the exact conditional under the DSMC: "the problem of drawing a coalescent threading from the desired conditional distribution can be solved exactly by dynamic programming using the stochastic traceback algorithm for HMMs." Exactness here is of the SAMPLING STEP relative to the APPROXIMATE model.
- Delivery: "Repeated application of these threading operations results in highly efficient Markov chain Monte Carlo samplers for ARGs"; three modes: sequential sampling (an initializer), single-sequence Gibbs, subtree Metropolis-Hastings.

**[RT-1] THE EXACT-PREIMAGE FACE: FAILS, at two grades.**

1. **The representational grade (the deepest one).** The output object is a continuous-time (discretized-time) SMC ARG with a mutation-model likelihood. H_constrained's preimage is a pair (History', r') where r' is the discrete-time Wright-Fisher randomness vector (per-generation parent choices, crossover breakpoints, mutation draws) and History' is a T-generation forward history from the FIXED stationary initial population. The machinery outputs neither; the paper nowhere claims to. The DSMC ARG is an object for a probabilistic mutation-likelihood model over local trees, "a full generative model for ARGs and sequence data" in the SMC's sense, not a DTWF realization. A forward replay under H_constrained cannot even be attempted on the machinery's output without an unprovided conversion; the conversion's existence per realization is not established by the paper (RT-F3: priced absent, not assumed).
2. **The model grade.** The SMC prior is an approximation of the CwR, and H_constrained's measure names CwR, not SMC. The paper's own bias row: "we do observe a slight tendency to under-estimate the number of recombinations, particularly at low values [of rho]. This underestimation is paired with an over-estimation of the joint probability, suggesting that it reflects model misspecification of the DSMC." Corroborated by the ARGinfer comparison: "ARGweaver significantly underestimates" the recombination rate (Mahmoudi et al. 2022, Fig 4). The banked SMC-support row stands: "the distribution of ancestries produced in this way only approximates the 'true' distribution" (Frontiers Bioinformatics 2026 review; reused as banked from Run 1288, not refetched this loop). The approximate output is NOT counted as a preimage (RT-F1 respected).

**[RT-2] THE POLY-TIME FACE: PARTIAL, with the hidden cost face located.**

- The poly pieces are real: the threading step "can be completed in time linear in both the number of sequences n and the alignment length and quadratic only in the number of time intervals." Per operation, poly.
- The delivered output is MCMC-time: the sampler's convergence is empirical, "ARGweaver converges rapidly to the posterior distribution" is a simulation observation ("With 20 sequences 1 Mb in length, the sampler converges within about 500 sampling iterations, which takes about 20 minutes"), with a stated scaling wall: "The main limitation of this method is that it leads to poor mixing when the number of sequences grows large... this mixing problem becomes progressively worse as n grows larger." No polynomial bound on the iteration count with any output-quality guarantee is stated anywhere in the paper (RT-F3: priced absent). The iteration count is the hidden cost face, and it is unbounded-in-guarantee.

**[RT-3] THE DETERMINISM FACE: FAILS.**

- Every delivery path is random: "randomly choosing one sequence" in sequential sampling; "the stochastic traceback algorithm samples from the desired conditional distribution over subtree threadings"; Gibbs and Metropolis-Hastings samplers of the posterior. The paper's own words on the initializer: "an ARG derived in this manner is not a valid sample from the posterior distribution... Nevertheless, the sequential sampling algorithm is an efficient heuristic method for obtaining an initial ARG." A posterior sampler is not an inverter (RT-F2 respected).

**Verdict, ARGweaver: the machinery does NOT compute a poly-time preimage of H_constrained.** The gap: representational (output object not in H_constrained's domain) + model (SMC, not CwR) + deterministic-function (posterior sampling) + runtime-guarantee (iteration count empirical). No face of the preimage condition is met.

### Machinery 2: ARGinfer's initial-ARG construction (Mahmoudi et al. 2022, main text + S1 Text)

**What the machinery actually is (read from the paper and S1 Text):**

- The output object is an ARG under the **full CwR prior** (no SMC approximation; continuous time), stored in the Augmented Tree Sequence with each SNP's mutation placed on a branch. "ARGinfer uses the Coalescent with Recombination, allowing more accurate inference of key evolutionary parameters." The MCMC samples the posterior "P(G|D;Theta) proportional to P(D|G;Theta) P(G;Theta)."
- The initial construction (S1 Text, "Initial ARG construction"): "We devised a heuristic algorithm to construct a compatible ARG from D based on some ideas from [Nguyen et al. 2017]." Backward-in-time simulation of CwR events with the two operations: a Recombination operation (split a lineage at a uniformly chosen position, selected proportional to recombination links) and a Coalescent operation that merges only where compatibility under the infinite-sites model survives: "Let H denote the set of branches that retain compatibility under the ISM after coalescing with u... If H is not empty, the lineage with the highest overlapping genomic material with u is chosen to coalesce with u. Let S denote a set of SNPs that have not mutated yet. The newly recognized mutations (if any) are placed on the parent branch." Incompatibility is forced out: "Proposed ARGs that are incompatible with the dataset are rejected immediately" (main text), and the MCMC's compatibility check: "We now check whether Gj+1 is compatible with D under the ISM."
- Runtime in the paper's own experiments: run length 2 x 10^6 iterations, of which 4 x 10^5 burn-in, "19 CPU hours" for 10 sequences of 10^5 sites at R=1, on one core.

**[RT-1] THE EXACT-PREIMAGE FACE: FAILS at the representational grade; the honest positive face priced separately.**

1. **The honest positive face (the machinery's real strength).** The initial construction DOES produce an exact combinatorial explanation of S at the infinite-sites grade: an ARG with a mutation placement under which every SNP of S is explained by exactly one mutation on a branch, with incompatible ARGs rejected. "Compatible" here is a consistency notion (each SNP's derived set must be explainable by mutations on the ARG), far stronger than ARGweaver's likelihood-notion (under Jukes-Cantor, any ARG gives any alignment positive likelihood; ARGweaver's machinery never targets consistency). This face is priced and banked as the machinery's achievement.
2. **The representational grade (where it still fails).** The output is a continuous-time CwR ARG + mutation placement. H_constrained's preimage is a DTWF (History', r'): generation-indexed parent draws for every individual of the population per generation, T generations forward from the FIXED stationary initial population P_0. The CwR is the large-N continuous-time limit of the DTWF; a CwR ARG is not a DTWF realization, carries no generation index, no P_0 embedding (the ARG's root is the sample's MRCA, not the map's founding population), and no r' vector. The paper provides no conversion and claims none (RT-F3: priced absent). Byte-exact forward replay cannot be attempted on the machinery's output without that conversion.
3. **The mutation-band grade (premise-dependent).** The ISM explanation carries exactly one mutation per segregating site, which is inside any reasonable legality band. This face does NOT fail. It is the one premise-face the machinery naturally respects, and it is why the conversion face below is the critical open face for the third-construction question.

**[RT-2] THE POLY-TIME FACE: PARTIAL, same shape as ARGweaver's.**

- The initial construction is poly-grade from its description: a bounded number of CwR events (coalescences O(n), recombinations linear in the recombination count), each event comparing one lineage against the existing lineages. No formal complexity bound is stated in the paper or S1 Text (RT-F3: priced absent, the poly grade read from the algorithm's structure, marked as a reading).
- The delivered output is again MCMC-time: "run length 2 x 10^6 iterations"; convergence assessed by Gelman R-hat and autocorrelation lags ("We conclude that convergence is good for R = 2 or 4, and adequate for output chain lengths much greater than 10^3 when R = 1"). No polynomial iteration bound with a quality guarantee exists in the paper. And the mixing wall is stated: "The current proposal steps in ARGinfer are relatively small rearrangements of the ARG... can contribute to poor mixing for large sample sizes."

**[RT-3] THE DETERMINISM FACE: FAILS.**

- The initial construction is randomized throughout (exponential time draws, uniform position choices, proportional lineage selection). The delivered output is a Metropolis-Hastings posterior sample with acceptance ratio "A = min{1, ...}"; "each ARG visited by the Markov chain can be regarded as a sample from the CwR+." A posterior sampler is not an inverter (RT-F2 respected).

**Verdict, ARGinfer: the machinery does NOT compute a poly-time preimage of H_constrained.** The gap is narrower than ARGweaver's (the SMC face and the mutation-band face do not fire here) but the two decisive faces fail: the output space (CwR ARG, not a DTWF preimage) and determinism (posterior sampling, randomized construction).

## Falsifier outcomes

- **RT-F1: RESPECTED.** No approximate or likelihood-level output was counted as a preimage; the representational gap was priced before any exactness reading.
- **RT-F2: RESPECTED.** Neither machinery's posterior sampling was counted as a function; the inversion task's determinism requirement was held.
- **RT-F3: RESPECTED.** Every quote verbatim from the papers and the S1 Text; the wrong-PMC fetch corrected and logged; formal bounds absent from the papers priced as absent, never assumed present; the initial construction's positive face read from the S1 Text directly.

## THE ADJUDICATION

**Branch (b) fires, with branch (c) per-face rows on RT-2: the machinery does NOT compute a poly-time preimage of H_constrained, for either machinery.** The three faces, per machinery:

| face | ARGweaver threading | ARGinfer initial construction |
|---|---|---|
| RT-1 exactness | FAILS twice: output object is a DSMC ARG, not a DTWF (History', r'); SMC model, not the CwR the measure names | FAILS once: output object is a CwR ARG, not a DTWF (History', r'); the ISM-consistency face is MET (the honest positive face) and the mutation band is respected |
| RT-2 poly-time | PARTIAL: threading poly per operation; delivered output MCMC-time, iteration count empirical, mixing degrades with n | PARTIAL: initial construction poly-grade per its description (no formal bound stated); delivered output MCMC-time, 2x10^6 iterations, no bound |
| RT-3 determinism | FAILS: stochastic traceback, random ordering, posterior sampling | FAILS: randomized construction, Metropolis-Hastings posterior sampling |

**The evasion face's verdict: NOT ESTABLISHED, in either direction.** The machinery is not a right inverse of H_constrained, so the evasion does not fire and the candidate does not die; but the machinery's failure is a check of ONE specific machinery against the preimage conditions, not a proof that no poly-time preimage exists (Fig 8 :39 governs any temptation to read this as absence). **The conditional candidate H_constrained SURVIVES the evasion check at the honest grade** (branch (b) at that grade): C1 by construction, C3 by construction, C2 open, the evasion bought by the strengthened premise and priced as one, exactly as Run 1288 left it. The loop's banked finding: the known machinery does not close the third-construction sub-bill.

**The gap's pricing (the machinery-to-preimage distance, the exact faces):**

1. The representational face: continuous-time coalescent ARG vs generation-indexed DTWF (History', r') from the fixed stationary P_0. Neither paper provides or claims a conversion. This is the load-bearing gap for BOTH machineries.
2. The determinism face: posterior sampling vs a function of S (and even the randomized-admissible form of the bill, where A may be randomized, gets nothing: the machinery's outputs are typically not valid preimages at all, so there is no success-probability to bound).
3. The runtime-guarantee face: poly pieces exist (the threading operator; the initial-ARG construction) but the delivered outputs are MCMC-time with empirically-tuned iteration counts and no proven bound.
4. The model face (ARGweaver only): SMC, not CwR; the papers' own bias rows price the misspecification.

**The bill's re-pricing (Run 1288's three sub-bills under this check):**

1. **The third-construction question: still OPEN, and narrowed.** The machinery face is now CHECKED and closed (the known poly-time ARG-consistency machinery is not a third construction). What the check surfaced is the next face: the machinery's strongest piece (ARGinfer's initial-ARG construction) achieves the poly-time, ISM-consistent, mutation-band-respecting combinatorial explanation, and the distance from THAT to a legal preimage is a single named face: the conversion face. The question's scope moved from "does the machinery lift" to "does the conversion close."
2. **The bill proper (the average-case statement): unchanged, unwritten anywhere found.**
3. **The measure's exact definition: unchanged**, with one corroborating row: the two machineries sit on DIFFERENT measures (ARGweaver's posterior is under the SMC/DSMC; ARGinfer's is under the CwR), which is the measure-gap made concrete by the papers themselves.

**Next move (one well-formed question for the next loop):** Does the conversion face close: can an exact combinatorial explanation of S (an ARG + mutation placement consistent with S under the infinite-sites model, produced at the poly-grade by ARGinfer's initial-ARG construction, or by the poly exact case of the combinatorial literature such as galled trees) be converted in poly time into (History', r') with H_constrained(History', r') = S byte-exact, the initial population the map's fixed stationary P_0, and the mutation draws within the legality band? A different room again: the conversion face between the machinery's output space and H_constrained's domain, not another machinery audit.

## No-claim discipline (paramount)

No P=NP and no P!=NP claim appears anywhere in this bank. The check refused a LIFT claim by reading the papers' own output statements against the preimage conditions; it did not and does not establish any hardness. H_constrained remains a CONDITIONAL candidate: C1/C3 by construction, C2 open. The machinery's failure to be a preimage is a priced fact about two named machineries, not an absence claim about all algorithms. The honest face is stated on every row: the machinery is not a right inverse, and that is not a hardness proof.

## The figure census (all fifteen, applied or silent)

| figure | line (verbatim) | application here |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | per-machinery, per-face rows throughout; ARGweaver and ARGinfer priced separately, never blended |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | "converges rapidly" and the CPU-hour tables are the papers' frame-internal performance; the preimage conditions are the external check |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | the preimage conditions (byte-exact replay, DTWF r', fixed P_0, CwR measure, determinism) are the anchor; they did not move to accommodate either machinery |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the two papers share the population-genetics pool (ARGinfer benchmarks ARGweaver directly); corroboration counted once, the second pool being the OWF definition's own clauses |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | the threading operator and the initial construction work (poly pieces); the break is the preimage conditions; no polish of the sampler rescues the output-space gap |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | no verdict banks on presumed convertibility of ARGs to DTWF realizations; the conversion is priced absent, not assumed |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | the three-face right-inverse-check method is reused from Run 1288's clause-by-clause audit as a reapplicable method |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | the machinery-to-preimage distance is measured and reported per face in the gap's pricing; not dead-reckoned |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | the preimage conditions are a product; the representational face at zero stops the lift for both machineries, whatever the other faces do |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the check's bargain: stating the per-face gaps plus the located conversion face costs less than either an unearned death or an unearned survival claim |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so" | nothing held was refuted this loop: the lift was a question, not a term; the verdict is a SEARCHED-result row, not a REFUTED row |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | the verdict composes from the papers' own output statements against the definition's own clauses; no import was needed to check |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | the machinery face of the third-construction question is now recorded as checked; the reach for compositions presuming "the machinery evades" falls; nothing deleted |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the room differs (a machinery-output check, not a construction search) and matches Run 1288's surfaced residual (the third-construction question) |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | governs the remaining open face: no positive hardness or no-preimage claim may be read from the machinery's failure; the bill proper stays unwritten |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | the third-construction question is unreachable-at-this-budget: the instruction is the next search (the conversion face), not a new atom |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | the one question was split into the three faces by pre-registration, then per machinery |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room." | the papers and S1 Text were read; the absence of any stated DTWF conversion is an absence, reported as absence and priced |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | applied inverted as in Runs 1287/1288: the machinery is a would-be reconstructer that cannot reconstruct (its output is not a preimage), so H_constrained's one-wayness claim is untouched BY THE MACHINERY; the reconstruction-refusal mechanism does not fire |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | every quote carries venue/year/section; the ground is the papers' statements plus the definition, independently checkable |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | the poly pieces' capability is priced as machinery-and-output-space: they work in the posterior-inference habitat; the lift is a different habitat question |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the SMC/DSMC and the mutation-likelihood model are substituted habitats for H_constrained's DTWF replay; convergence inside them proves wiring there, never preimage capability here |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... A recipe that names only its ingredients has recorded half of itself." | same ingredients on both sides (coalescence, recombination, mutation), different bonds: the machinery's bond is mutation-placement-on-branch; H_constrained's bond is the generation-indexed draw vector; different objects, not two names for one |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits: the papers, the S1 Text, the definition; actions: what would settle the third-construction question (the conversion face's closure); held apart |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... the arrangements over those six do not run out." | substrate untouched; the verdict is an arrangement-level check over one lift question |
| Operators | :73-74 "Negation is the refusal of a claim." | the branch-(b) verdict is a negation of the lift claim; nothing removed from the record; the third-construction question survives, narrowed |
| Symbols | :56-59 "How much residual remains once phi explains what it can. ... May be greater than zero." | the leftover is nonzero and priced: the conversion face, the bill proper, the measure's exact definition |

## Unknowns, named

- The papers state no formal complexity bound for either the threading or the initial-ARG construction; the poly grades here are readings of the algorithms' described structure, marked as readings (RT-F3), not proven statements.
- Whether an ARGinfer-compatible initial construction is guaranteed to terminate with a compatible ARG on ALL inputs is not stated (the text says "a heuristic algorithm"); its success face on the CwR ensemble is open.
- Whether any continuous-time CwR ARG converts to a DTWF realization at all (per realization or on average) was not settled by the sources read; the conversion face is the named next room precisely because nothing read prices it.
- The derandomization micro-face (could the initial constructions be made deterministic without changing their output class) is open and was not needed for the verdict: even a deterministic variant outputs an ARG, not a DTWF preimage.
- The bill proper (the average-case hardness statement) remains unwritten anywhere found; this check neither advances nor blocks it.

## Sources

- ARGweaver: Rasmussen MD, Hubisz MJ, Gronau I, Siepel A (2014), "Genome-Wide Inference of Ancestral Recombination Graphs", PLoS Genetics 10(5):e1004342 (read: model sections, threading problem, MCMC sampling, results)
- ARGinfer: Mahmoudi A, Koskela J, Kelleher J, Chan Y-b, Balding D (2022), "Bayesian inference of ancestral recombination graphs", PLoS Comput Biol 18(3):e1009960 (read: full main text)
- ARGinfer S1 Text (supplementary, 13 pp, read in full): Initial ARG construction; Recording mutations; Proposal types 1-6
- SMC-support row reused as banked: Frontiers Bioinformatics 2026 review, 10.3389/fbinf.2026.1878981 ("the distribution of ancestries produced in this way only approximates the 'true' distribution"), via watson_hcandidate.md
- Prior-run definitions reused verbatim: watson_meiosis_owf.md (Run 1287), watson_hcandidate.md (Run 1288)
