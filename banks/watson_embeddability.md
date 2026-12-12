# The DTWF-Embeddability Totality Check (Run 1291, banked 2026-12-12)

Loop question (one, well-formed): is the DTWF-embeddability check TOTAL or PARTIAL on the machinery's output class: can an ARGinfer-class CwR explanation of S fail to embed in any DTWF history at the map's fixed (P_0, T, N), on what named class of samples or explanations does the failure live, and is the lineage-excess construction formalizable?

Mode: **specified** (candidate-grade audit; nothing here is settled by the ground; no P=NP and no P!=NP claim anywhere).

Provenance: this is Run 1290's named next room (watson_conversionface.md: the conversion face audited, the composed route narrowed to machinery-success x embeddability x measure, and exactly this question booked as the next move). The room differs from the last (a totality check over the output class, not another per-step conversion audit) and matches the surfaced residual (does the embeddability factor ever hit zero on the machinery's class) (Fig 7 :36).

Direction check (C2, filed before the check): the pre-registration below was bound before the world pass. One pre-registered shape is itself bound as a refusable preference, not a term: the falsifier-bearing face holds the shape "the lineage-excess construction formalizes, therefore the composed route dies." That shape was put to the refusable test at three points: (i) does the witness survive the simplify license the conversion can take at poly cost? (ii) does the failure live on a sample class (stronger) or on the explanation class (a route-shape finding, weaker)? (iii) does the opposite-direction regime (small sample, short region) survive? The outcomes are in the rows, reported not assumed (A8). Two refinements the pre-registration did not carry emerged from these tests and both cut AGAINST the tempting overreach; they are reported in place.

## SEARCHED (first)

The record was searched before the world: Run 1290's bank (the conversion's five steps, the realizability face's three sub-faces, the measure face, the named next room) reused verbatim; Run 1289's bank (the machinery face: ARGinfer's initial construction and MCMC, the representational gap) reused verbatim; Run 1288's bank (H_constrained's definition, the two dead constructions, the minimum-recombination NP-hard rows, the 7-vs-37 reticulation row) reused verbatim. Nothing in the record prices the embeddability check's totality: Run 1290 priced it unknown explicitly. No prior run read the ancestor-count/lineage-count process literature as a quantity in its own right; the world read was owed and taken.

World reads (read this loop, not assumed):

1. **Davies JL, Simancik F, Lyngso R, Mailund T, Hein J (2007), "On Recombination-Induced Multiple and Simultaneous Coalescent Events", Genetics 177(4):2151-2160 (PMC2219491). Read in full.** The exact-discrete versus continuous-time comparison of the ancestor-count process, at human-genome recombination scale (R=36), samples 500/3000/8000 out of 2N=10,000. This is the loop's load-bearing new source.
2. **Nelson D, Kelleher J, Ragsdale AP, Moreau C, McVean G, Gravel S (2020), PLoS Genet 16(5):e1008619 (PMC7266353).** Read in Run 1290, reused verbatim; the page re-opened this loop and three passages confirmed verbatim, one of them new to the record: the lineage excess appears at ALL sample sizes at genome scale.
3. **Wiuf C, Hein J (1997), "On the number of ancestors to a DNA sequence", Genetics 147:1459-1468.** Priced SECONDHAND this loop: its own text was not fetched (the PubMed and Aarhus pages did not return it); its results enter through Davies et al. 2007's explicit citation (the expected number of ancestral segments E[S] = 1 + rho/2 at equilibrium, and the expectation and variance of the ancestral-segment count). Marked as secondhand-priced, never load-bearing alone.
4. **Wiuf C, Hein J (1999), "The ancestry of a sample of sequences subject to recombination", Genetics 151:1217-1228.** Search-visible abstract only; corroborating-secondhand; not load-bearing.
5. **Nordborg M, coalescent lecture notes (Berkeley copy).** The rate structure (recombination adds a lineage; total recombination rate k*rho/2 across k lineages) corroborating-secondhand; the same rate structure is stated in full in Davies et al. 2007, which is the direct source used.
6. Reused from Run 1290's banked reads (provenance carried, not re-read): Kelleher et al. 2018 (pedigree recording, simplify), Wong et al. 2024 (the gARG-of-pedigree embedding, the levels of simplification), Bhaskar Clark Song 2014 (the 2^t ancestor face, the validity regime), msprime 2021 (the DTWF and hybrid models), tskit simplification documentation.

No figure line in the corpus governs coalescent-to-pedigree lineage counts as a quantity; the figures govern the audit's shape, the world prices the two processes' lineage-count shapes.

## THE PRE-REGISTRATION (C2, bound before the check)

### The failure-class candidates

- **FC-1 THE LINEAGE-EXCESS CLASS.** An explanation whose ARG carries more simultaneous ancestral lineages at some depth than the map's per-generation haploid genome count G_hap holds. The formal form to construct: a grid-invariant lower bound on the realizing pedigree's per-depth genome count, derived from the ARG's branching structure alone.
- **FC-2 THE ANCESTOR-EXCESS CLASS.** The 2^t face: an explanation demanding more distinct ancestors at generation t-back than the map's fixed (N, T) can hold.
- **FC-3 THE ONE-PARENT-PER-GAMETE CLASS.** An explanation whose recombination structure requires inheritance paths incompatible with one diploid parent per gamete.
- **FC-4 THE TIME-SPAN CLASS.** An explanation spanning more generations than T allows.

### Falsifiers

- **ET-F1:** a failure class claimed without its formal construction (the class's existence proof or the shape argument from the two lineage-count processes). Per class: the construction or the shape argument, or the honest "not constructed."
- **ET-F2:** the totality claimed from the check's absence. The totality/partiality is decided by the class's existence, never by the machinery's observed behavior.
- **ET-F3:** the classes averaged. Per-class rows; per-regime rows; the strict and loose faces of the question kept separate, never blended.

### Branch table (bound in advance)

(a) a failure class is FORMALLY CONSTRUCTIBLE [existence provable from the lineage-count shapes or a direct construction] -> sub-bill 1's composed route dies on that class; the next room is the explanation class itself (the galled-tree exact cases' embeddability). (b) the check is TOTAL on the machinery's output class [every CwR explanation embeds] -> the composed route's embeddability face closes; the sub-bill narrows to machinery-success plus the measure reading. (c) the class's existence UNDECIDABLE at read grade -> the honest face priced.

## THE CHECK

### The check's domain, characterized exactly

**What the machinery outputs.** An exact CwR explanation of S: a pair (A, mu) where A is a binary CwR ARG (split nodes with exactly two parents, merger nodes with exactly two children, a time order; ARGinfer's initial construction and posterior, ARGweaver's DSMC ARGs: same representational class) and mu is a mutation placement consistent with S under the infinite-sites model.

**What embedding requires.** A DTWF pedigree at the map's fixed (P_0, T, N) whose ancestry realizes the explanation: each ARG node = a haploid genome; each ARG edge = a meiosis chain of one-generation hops; each split node's two parents = the two homologs of one diploid parent, co-generational, exactly one generation above the child; each merger node = the shared parent genome; roots placed in P_0 (Run 1290's S3, reused: no loss, poly). The per-generation genome capacity G_hap = the map's haploid count (= 2N under the diploid convention the sources use; the map's own convention carried with this units line).

**The check's predicate, now exact.** e embeds at (P_0, T, N) only if:

1. **[COUNT] k_peak(A) <= G_hap**, where k_peak(A) is the maximum, over the intervals between consecutive ARG events, of the number of ARG lineages extant on the interval.
2. **[DEPTH] the longest root-to-leaf path's edge count <= T**, because every ARG edge spans at least one generation.
3. **[LOCAL] each split node's two parents are co-generational**, so one diploid parent supplies them as its two homologs.
4. **[P_0] the roots place in P_0's genomes.**

All four are poly-time computable on A (an event sweep for k_peak; a longest-path sweep for depth; a local clause scan; Run 1290's S3 construction). **The check is well-posed and poly on every explanation: it is the embeddability it certifies that is at issue, not the check's computability.** The orchestrator's "total or partial" is read throughout as: does the predicate pass on every member of the machinery's output class.

**The necessity argument for clauses 1 and 2 (record grade: derived from the DTWF's definition, checkable line by line, not a formally published theorem).**

- Depth: every ARG edge spans at least one generation, so any root-to-leaf path spans at least its edge count in generations; the pedigree has T: path edge count <= T is necessary.
- Count: take two consecutive ARG events e1 (below) and e2 (above) with k lineages extant between them. In any realizing pedigree, each of the k lineages occupies a genome at every depth between the images of e1 and e2 (a lineage exists continuously in A's time between its creation and destruction, and its realizing chain covers each depth once). The k genomes are distinct at each such depth: two lineages sharing a genome have merged there, and A records no merger in the interval. So the pedigree holds at least k ancestral genomes at those depths, and G_hap genomes exist. The bound depends only on A's branching structure, not on the grid or padding choices: padding stretches intervals, inserts non-ARG chain genomes, and never reduces the count. k_peak(A) > G_hap therefore kills the embedding outright.
- Corroboration from the world, in the literature's own words: Davies et al. 2007 state the cap and its violation together: the continuous model's equilibrium ancestor count "can be larger than the effective population size, yielding proportions >1 ... This phenomenon cannot occur with the discrete model since ancestors are chosen from the previous generation that has constant fixed size, thereby imposing 2N as an upper bound."

**The simplify license (the first refinement; the pre-registration did not carry it).** The conversion may run a poly ancestry-preserving pre-pass (Kelleher et al. 2018's simplify; Wong et al. 2024's levels of simplification, both reused): removing nodes whose removal preserves the sample's ancestry, hence preserving mu's reproduction of S. The failure class is therefore formalized on SIMPLIFIED explanations: the class is { e : k_peak(simplify(A)) > G_hap, or the simplified longest-path edge count > T }. This shrinks the class and strengthens the construction: a member must carry the excess in structure that simplify cannot remove, i.e. in lineages carrying disjoint, genuinely distinct ancestral material.

### The per-class rows (per class, never averaged; ET-F3)

**FC-1 THE LINEAGE-EXCESS CLASS: FORMALLY CONSTRUCTED.**

- The predicate: k_peak(simplify(A)) > G_hap. The invariance argument above makes it an exact, poly-checkable, grid-independent impossibility certificate.
- The direct construction (no stochastic leg needed): take a sample of one haploid genome over a region; a backward chain of M recombination events with no coalescence (a recombination fan: the single lineage splits repeatedly, each split's two parts carrying disjoint intervals). The fan is a legal CwR ARG, it is simplify-clean (each lineage carries genuinely distinct sample material, which simplify preserves), its k_peak = M + 1, and its path edge count = M. Choose M > G_hap: FC-1 fires. Choose M > T: FC-4 fires on the same witness. The fan plus no mutations is an exact ISM-consistent CwR explanation of any no-SNP dataset. The construction composes from the record's own atoms (the CwR recombination operation, the counting argument), no import needed (Fig 6 :21).
- The shape argument from the two lineage-count processes (the regime leg, per regime):
  - The CwR (continuous) lineage-count process: recombination adds a lineage at total rate k*rho/2 across k lineages; coalescence removes one at rate C(k,2) in 2N-scaled time (Davies et al. 2007, stated in full). At genome scale (rho large) the immigration term dominates for moderate k, and the process "can be shown to reach an equilibrium distribution in which the number of sequences remains large for a significant amount of time" (Davies et al. 2007); the equilibrium mean "can be larger than the effective population size, yielding proportions >1" (same source, their Fig 3, at the human-genome rate R=36 with samples 500 to 8000 out of 2N=10,000); Wiuf and Hein 1997's expected ancestral-segment count E[S] = 1 + rho/2 grows without bound in rho (priced secondhand through Davies et al. 2007's explicit citation).
  - The DTWF's count is hard-capped: "In the Wright-Fisher simulation, the initial growth in number of lineages is much slower and can never exceed the haploid population size, regardless of sample size" (Nelson et al. 2020, reused verbatim); the cap's mechanism is Davies et al.'s "imposing 2N as an upper bound."
  - The peak face, all sample sizes: "for 10,000 samples the number of lineages in the coalescent simulation increases very rapidly to reach 10 times the haploid population size 2N ... Simulations with smaller sample sizes also show a rapid growth in number of lineages to beyond the haploid population size, but the growth is slower and the excess is less pronounced than in larger samples" (Nelson et al. 2020; the second sentence is new to the record this loop: the excess is not a large-sample artifact).
  - The density face: "the number of lineages in whole-genome coalescent simulations is so high that the time between events is on average much less than a single generation" (Nelson et al. 2020): the CwR's event density per generation exceeds what one-generation-per-hop hops can absorb on a single lineage's path.
- Honest scope lines, both carried: (i) the unconditional direct witness lives on no-SNP data, which is generally NOT in the map's range (with the map's P_0 fixed and not all-equal, no-mutation children are mosaics, so all-equal samples are out of range); (ii) on the map's range specifically, the simplified class's non-emptiness is priced toward positive at genome scale by the three legs above (the CwR prior's typical set is the excess region; the banked 7-vs-37 reticulation row prices posterior samplers returning over-reticulated, non-redundant structure; the equilibrium result shows the excess is sustained, not a brief peak), but it is NOT established as a theorem by anything read. The class's existence as a subclass of the representational output class is unconditional; its firing on the map's own ensemble is the regime row.

**FC-2 THE ANCESTOR-EXCESS CLASS: REDUCED, NOT INDEPENDENT.**

- The sample-level form (the number of the sample's ancestors at depth t) is FC-1's lineage count read at a depth: the same quantity, the same predicate. Bhaskar Clark Song 2014's 2^t row (reused: "diploid individuals carry at most 2^t ancestors at generation t in the past, coalescent simulations allow for many more ancestors") prices this same quantity at population scale; it is corroboration of FC-1, not a separate class.
- The per-genome form (one genome's ancestor count at t-back > 2^t) is AUTOMATIC under the one-generation edge structure: each meiosis at most doubles a genome's ancestor count, and slack padding only pushes depth deeper, relaxing 2^t. It binds only at T-exhaustion, which is FC-4's condition.
- Verdict: no independent failure class; the row exists to keep the pre-registration's class list honest rather than to fold it silently.

**FC-3 THE ONE-PARENT-PER-GAMETE CLASS: VACUOUS ON THE MACHINERY'S OUTPUT CLASS.**

- The local clause (each split node's two parents co-generational, one diploid parent) is satisfied BY CONSTRUCTION for binary CwR ARGs: the CwR recombination-split operation IS the two-homologs-of-one-diploid-parent structure, which is exactly the gARG-of-pedigree local structure (Wong et al. 2024, Fig 1, reused: the gARG for a set of individuals is embedded in their pedigree). The machinery's operations (recombination-splits, pairwise coalescences) produce precisely this shape.
- The global clauses reduce to FC-1 (the per-generation count) and FC-4 (the monotone fit): Run 1290's banked one-parent-per-gamete face was priced from the DTWF implementation's guarantee; this loop's finding is that for the machinery's representational class the face is not an independent obstruction.
- It would bite only on ill-formed multi-parent explanations, which the machinery's operations do not produce. Verdict: formally delimited, empty on the class.

**FC-4 THE TIME-SPAN CLASS: FORMALLY CONSTRUCTED.**

- The predicate: the simplified longest-path edge count > T. Same invariance argument as FC-1's depth clause: every ARG edge spans at least one generation; the comb witness (the fan of FC-1 with M > T) fires it unconditionally on no-SNP data.
- On the map's range: the pressure's direction is priced (the event-density quote above: the CwR packs consecutive split events on one lineage far tighter than one generation each), but whether the machinery's actual outputs exceed the map's fixed T is unknown: the T-fit check's outcomes on real outputs were already carried as Run 1290's S1 residual and remain unknown. The binding depends on the map's own T value; priced per instance, not asserted.

### The two faces of the question (the second refinement; the pre-registration did not carry it)

- **The STRICT FACE (the one the composed route's conversion runs on): the explanation itself must embed.** The conversion's poly-cost and correctness flow from the explanation: the preimage's ancestry carries the explanation's structure, which transfers mu's placement verbatim and reproduces S by construction. On this face the check is PARTIAL: the output class contains members that fail the predicate (FC-1 and FC-4 witnessed; the impossibility certificates are exact).
- **The LOOSE FACE (does some preimage of S exist): TOTAL on the map's range, and never the composed route's face.** Every map-generated S has its own true preimage, whose gARG embeds trivially (its lineage count is capped by construction: at most G_hap genomes exist per generation; its path edge count is at most T: one hop per generation). The loose face cannot rescue the composed route: finding a preimage without the explanation's guide is the open bill itself, and importing the loose face into the route's verdict would be the averaging error (ET-F3) and a circular escape. Named, kept separate, never blended.

### The machinery's exposure (per regime, never averaged)

- **At genome scale:** the machinery's output class is the CwR posterior; the CwR prior's typical members carry the excess shape (Davies et al. 2007's equilibrium above 2N at the human-genome rate; Nelson et al. 2020's peak beyond 2N at all sample sizes; the banked over-reticulation row). Three independent legs price the embeddability factor toward zero there; the sampler's own lineage-count profile is unstated anywhere read, so the factor's value remains unknown with the direction priced.
- **At small sample and short region:** the two models' ancestor-count curves concur (Davies et al. 2007 at R=0.1; Bhaskar Clark Song 2014's validity regime, reused): no excess is priced, the embeddability factor is live, and the composed route remains a live conditional candidate there (Run 1290's regime row, reused and now grounded in the count curves).

## THE ADJUDICATION

**Branch (a) fires: the failure class is formally constructed.** The lineage-excess construction is formalizable, and it was formalized: the predicate k_peak(simplify(A)) > G_hap with a grid-invariant necessity argument, a direct simplify-clean witness, and three independent world legs for the regime where the machinery's outputs are priced toward it. FC-4 is constructed on the same argument; FC-2 reduces; FC-3 is vacuous on the machinery's class. The totality/partiality is decided by the class's existence (ET-F2 honored), not by any observation of the machinery's behavior.

**The check is PARTIAL on the machinery's output class (strict face).** The embeddable explanations form a proper subclass of the CwR explanation class; the failure subclass is named, exact, and poly-checkable per member.

**The failure lives on the EXPLANATION class, not on a sample class.** No sample class of the map's range is force-failing: every map-generated S admits an embeddable explanation (its own true history's gARG). The exposure is therefore exactly the machinery's output distribution: which explanations the posterior sampler emits, not which samples exist. This is the loop's sharpest single finding and it re-aims the next room precisely.

**Sub-bill 1's composed route, final shape: dies as a total route; survives as conditional, with the condition now exact.**

```
A_composed(S) = explanation (the machinery) then conversion (Run 1290's steps)
success = machinery-success AND embeddability AND the measure reading
machinery-success: unknown (Run 1289: heuristic initial construction,
  termination on all inputs unstated)
embeddability: PARTIAL, now exact: 0 on the failure class
  { k_peak(simplify(A)) > G_hap or simplified path edge count > T },
  unknown on the complement, regime-priced (genome scale: three legs
  toward zero; small scale: live)
the measure reading: open (sub-bill 3, support vs typicality; carried)
```

The route cannot be a poly-time preimage guarantee on the map's range: on the failure class its embeddability factor is zero, and it has no mechanism to find the embeddable alternative instead (that alternative-finding is the minimum-recombination face, NP-hard, banked in Run 1288; the machinery is a posterior sampler, not a channeler, Run 1289). Direction note, filed under the bill's own arithmetic: the route's death as an evasion candidate STRENGTHENS the conditional candidate H_constrained's hardness face; the bill loses nothing and its third-construction escape loses its most composed route. The route's remaining live face is exactly the sparse explanation class: if the machinery's outputs on some non-negligible sample class were embeddable sparse explanations, the route would revive there. That is the next room, and it is the one the branch table pre-registered.

**Next room (per the pre-registered branch (a) consequence): the explanation class itself, the galled-tree exact cases' embeddability.**

**Next move (one well-formed question for the next loop):** Is every galled-tree explanation of S embeddable in a DTWF history at the map's fixed (P_0, T, N): does the galled-tree explanation class sit inside the embeddable subclass (k_peak and simplified path edge count within the map's fixed G_hap and T for every galled-tree explanation)? The ensemble-mass face (whether the map's range carries non-negligible sample mass admitting galled-tree explanations, which decides whether a revival there is worth anything) is the following loop's question, not this one's: one question per loop.

## No-claim discipline (paramount)

No P=NP and no P!=NP claim appears anywhere in this bank. The findings are about a check's domain (exact, poly, well-posed), a class's existence (witnessed on the representational class; regime-priced on the map's range), and a route's shape (dies as total, survives as conditional). The minimum-recombination NP-hardness is banked prior literature, reused, not a new claim. The necessity argument for clauses 1 and 2 is record-grade derived from the DTWF's definition and corroborated by Davies et al.'s own statement of the 2N cap; it is marked as a derived argument, not a published theorem, and it is checkable line by line. The regime pricing uses priced-direction language (priced toward, legs), never a claim of established fact beyond the quotes. Nothing averaged: per-class rows, per-regime rows, two faces kept separate. No absence claim: what is unknown is named as unknown.

## The figure census (all fifteen, applied or silent)

| figure | line (verbatim) | application here |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | per-class rows FC-1..FC-4, per-regime rows, strict and loose faces: no averaged row exists |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | the machinery's own ISM-compatibility checks are frame-internal; the embeddability predicate is the external check |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | the anchor: the map's fixed (P_0, T, N), the byte-exact preimage conditions, the one-generation edge law; none moved |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the tskit-family sources share one pool, counted once (Run 1290's carry); the separate pools: Davies et al. 2007 (Oxford, exact-discrete comparison), Wiuf and Hein 1997, Bhaskar Clark Song 2014 |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | the conversion's poly steps work; the break is the embeddability class boundary; a simplify pre-pass is the one polish available and it shrinks but does not close the class |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | no verdict banks on assumed embeddability or assumed failure; the witnesses and the regime legs are named |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | the per-class formalization method (predicate, invariance argument, witness, regime legs) is reapplicable to the next room |
| Fig 4 | :28-29 "The transform between scales loses information, and that is the point. ... something carried up and brought back down will not match what was sent." | this loop IS the round trip's measurement: DTWF to CwR is the upward transform, the conversion is the downward leg, and R_T is the lineage-count gap between the two processes' shapes, reported per class |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | the priced gap: the excess the limit object carries and the pre-limit population cannot hold |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | the composed route's success is a product; the embeddability factor is 0 on the failure class |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the audit's bargain: four formalized classes plus the two-face split cost less than either an unearned totality claim or an unpriced partiality |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | the totality claim is refused; the composed route's standing to be composed over as a TOTAL route falls; the record keeps the route as conditional |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | the invariance argument and the fan witness compose from the record's own atoms (the DTWF edge law, the gARG structure, the counting); no import was needed to build them |
| Fig 6 | :29-30 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it?" | inward: the DTWF-embeddable class is NOT adequate to hold the CwR explanation class (witnessed); outward: Davies et al. 2007 already hold the two-shape comparison (imported, debited against independence: a separate group and method from the tskit pool) |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | the composed route's reach falls because the failure class was added; nothing deleted |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the room: a totality check over the output class, not another step audit; it matches Run 1290's booked residual exactly |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | not used: the class's existence is positively witnessed; no absence claim is made anywhere |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | the machinery's mass on the failure class is unreachable-at-this-budget (a measurement not yet made); the remedy is the named next room, not a new atom |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | the question split: strict face vs loose face, and four class predicates |
| Fig 9 | :54-59 "A bundled problem is usually a union of overlapping conditions ... the residue is finally describable." | "the embeddability question" was a union; unbundled, the residue is categorically different: the failure lives on explanations, not samples |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | inverted as banked in Runs 1287-1290: the conversion is a would-be reconstructer; it reconstructs a legal preimage only on the embeddable subclass; the class boundary is where its reconstructing power ends |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | every quote carries venue and year; the ground is the construction, the invariance argument, and the world rows, independently checkable |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | the conversion's capability is priced as construction-and-output-class; the output class's habitat (the CwR ensemble) is what carries the excess shape |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the hybrid simulators resample histories rather than convert; carried from Run 1290, unchanged |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... A recipe that names only its ingredients has recorded half of itself." | the explanation's bond (ARG structure plus placement) versus the preimage's bond (generation-indexed draws); on the failure class the re-bond is unavailable at the map's fixed N; the same atoms (S) exist under a sparser arrangement, but finding it is the priced NP-hard face |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits: the sources and the predicates; actions: what would settle the machinery's mass on the failure class (a run of the machinery at the map's parameters); held apart |
| Fig 13 | :127-129 "Nothing about a composed term tells you, from looking at it, which route produced it ... It is recoverable from the lineage." | the explanation's ARG is a partial lineage record; the DTWF preimage is the full lineage; on the failure class the full lineage cannot hold the partial record's shape at fixed N: the record's own finding about lineage records |
| Fig 13 | :134-135 "Unreachable is a verdict here, not a silence" | the per-member embeddability verdict is computable (poly); what the check cannot say is which sparse ARG would explain S instead: that is the NP-hard face, priced separately |
| Operators | :73-74 "Negation is the refusal of a claim." | the refusal: the check's totality is negated on the strict face; nothing removed from the record; the route survives as conditional |
| Symbols | :56-59 "How much residual remains once phi explains what it can. ... May be greater than zero." | the leftover: the machinery's mass on the failure class at the map's parameters; the galled-tree exact cases' embeddability; the ensemble-mass face; the measure reading; the bill proper: nonzero, priced |

## Unknowns, named

- The machinery's output distribution's mass on the simplified failure class at the map's parameters: unstated in anything read; priced toward positive at genome scale by three independent legs (Davies et al.'s equilibrium, Nelson et al.'s peak at all sample sizes, the banked over-reticulation row), never established.
- The T-fit and lineage-count outcomes on ARGinfer's actual outputs (the sampler's own lineage-count profile): unstated.
- The map's own parameter values (the fixed P_0, T, N, and the haploid or diploid convention): carried as the map's constants; the classes' firing depends on them; the check computes per instance.
- Whether the map's range contains samples whose simplified explanations include failure-class members: open; the unconditional witness lives on no-SNP data, which is generally out of range.
- The exact legality-band formalization (Run 1288's open parameter): unchanged.
- The Wiuf and Hein 1997 paper's own text: not fetched; its results priced secondhand through Davies et al. 2007's explicit citation, marked as such.
- The poly grades are readings of the constructions' structure, marked as readings (the record's standing grade note, carried from Runs 1288-1290).

## Sources

- Davies JL, Simancik F, Lyngso R, Mailund T, Hein J (2007), "On Recombination-Induced Multiple and Simultaneous Coalescent Events", Genetics 177(4):2151-2160 (PMC2219491)
- Nelson D, Kelleher J, Ragsdale AP, Moreau C, McVean G, Gravel S (2020), "Accounting for long-range correlations in genome-wide simulations of large cohorts", PLoS Genet 16(5):e1008619 (PMC7266353)
- Wiuf C, Hein J (1997), "On the number of ancestors to a DNA sequence", Genetics 147:1459-1468 (secondhand-priced through Davies et al. 2007)
- Wiuf C, Hein J (1999), "The ancestry of a sample of sequences subject to recombination", Genetics 151:1217-1228 (corroborating-secondhand)
- Reused verbatim from the prior banks' reads: Kelleher et al. 2018 (PLoS Comput Biol 14(11):e1006581); Wong et al. 2024 (Genetics 228(1):iyae100); Bhaskar, Clark, Song 2014 (PNAS 111(6):2385-2390); Kelleher et al. 2021 msprime 1.0 (e1009699); tskit simplification documentation (tskit.dev)
- Prior-run definitions reused verbatim: watson_conversionface.md (Run 1290), watson_argthread.md (Run 1289), watson_hcandidate.md (Run 1288), watson_meiosis_owf.md (Run 1287)
