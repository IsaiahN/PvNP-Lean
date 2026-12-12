# The Galled-Tree Embeddability Boundary (Run 1292, banked 2026-12-12)

Loop question (one, well-formed): is every galled-tree explanation of S embeddable in a DTWF history at the map's fixed (P_0, T, N) - does the galled-tree constraint imply the embedding predicate (k_peak(simplify(A)) <= G_hap AND the simplified longest-path edge count <= T), or do galled-tree explanations exist that still violate it - and what galled-tree structure embeds always?

Mode: **specified** (candidate-grade audit; nothing here is settled by the ground; no P=NP and no P!=NP claim anywhere).

Provenance: this is Run 1291's named next room (watson_embeddability.md, reused verbatim: branch (a) fired, the failure class was formally constructed, and exactly this class-boundary question was booked). The room differs from the last (a class-boundary pass: one constraint's exact form checked against another predicate's exact form, not another totality check) and matches the surfaced residual (does the galled-tree exact case sit inside the embeddable subclass) (Fig 7 :36).

Direction check (C2, filed before the world pass): the pre-registration below (GB-1/2/3, falsifiers GT-F1/2/3, branch table) was bound before the world read. Two falsifier-bearing shapes were put to the refusable test: (i) the pre-registered count-face shape "the galled condition bounds the peak lineage count by the galls' arrangement"; (ii) the derived-bound shape "galled => k_peak <= 2n" built mid-loop from the read definitions. The tests: does the bound survive side-entries into recombinant paths (yes: the forest argument, reported in place); does the crown witness survive the single-root requirement the literature's definition imposes (yes: constructed single-root); does the chain witness survive the simplify license (yes: distinct intervals, the banked license reused). Outcomes are in the rows, reported not assumed (A8). One refinement cut AGAINST the tempting overreach and is reported in place: the pre-registered count-face shape assigned the bound to the galls' arrangement; the derivation assigns it to the SAMPLE SIZE, with the arrangement free to saturate the bound (the crown witness does exactly that).

## SEARCHED (first)

The record was searched before the world: Run 1291's bank (the exact predicate k_peak(simplify(A)) <= G_hap and simplified path <= T, the four clauses, the simplify license, the two faces, the booked room) reused verbatim; Run 1290's bank (the conversion's steps, S3, the loose face) reused; Run 1288's bank (H_constrained, the minimum-recombination NP-hard rows, the priced line "the galled-tree case is poly and the minimum case is NP-hard") reused. Nothing in the record prices the galled-tree class's embeddability: Run 1291 booked it unknown explicitly. No prior run read the galled-tree literature's definitions; the world read was owed and taken.

World reads (read this loop, not assumed):

1. **Gusfield D, Bansal V, Bafna V, Song YS (2007), "A Decomposition Theory for Phylogenetic Networks and Incompatible Characters", J Comput Biol 14(10):1247-1272 (PMC2581772). Read: the definition-bearing sections (network definition, recombination cycles and blobs, the decomposition theorem and its galled-tree corollaries) verbatim; the later multiple-crossover decomposition sections read as text, not load-bearing here.** The loop's load-bearing new source.
2. **Gusfield D, ReCombinatorics text (CSandBIO.pdf, UC Davis). Downloaded and text-extracted this loop (55 pages); the galled-tree definition, the polynomial-time theorems, and the MinARG-optimality statements read verbatim.** Second document, same definitional root.
3. **Huson DH, Scornavacca C (2011), "A Survey of Combinatorial Methods for Phylogenetic Networks", Genome Biol Evol 3:23-35 (PMC3017387). Read in full.** The second pool's phrasing (biconnected-component form, level-1) and the poly-time statement.
4. **Search-snippet-priced, not full-read (corroborating-secondhand, never load-bearing):** Gusfield 2007 lower-bound paper (ScienceDirect snippet: "The problem can be solved in polynomial time when the sequences can be derived on a 'galled-tree'"); PubMed 29028179 snippet ("any biconnected component contains at most one hybrid node (Gusfield et al., 2003)").

**The absence finding (named, not filled):** none of the read sources carries a time parameter, a per-depth lineage count, or a depth bound for galled trees. The definitions are purely topological; the only order-like statement is topological sorting of an acyclic DAG. No source read states or contradicts the k_peak <= 2n bound derived below. The galled-tree literature's class is defined on the TOPOLOGY axis; the embedding predicate lives on the TIME-COUNT axis. The implication cannot be read off the literature because the literature does not carry the quantity: that is a gap in the world's coverage of this question, and the derivation is done here from the read definitions, at record grade.

## THE PRE-REGISTRATION (C2, bound before the check)

### The boundary's candidate faces

- **GB-1 THE K_PEAK FACE.** Does the galled-tree constraint bound the peak lineage count? Pre-registered candidate shape: the galled-tree's k_peak <= 2 + (the number of simultaneous galls), bounded by the galls' arrangement.
- **GB-2 THE PATH FACE.** Does the galled-tree constraint bound the longest path (the galled-tree's depth) against T?
- **GB-3 THE ARRANGEMENT FACE.** The galls' mutual arrangement: which arrangements of legal galls still exceed the predicate, which never do.

### Falsifiers

- **GT-F1:** the boundary claimed from the names. Correction: the galled-tree condition's exact form and the embedding predicate's exact form are DIFFERENT structures; the boundary is derived from the definitions, never from the labels.
- **GT-F2:** a counterexample without the exact construction. Correction: every violating galled-tree's structure written out, with its counts computed.
- **GT-F3:** the corpus's galled-tree uses assumed. Correction: the literature's definitions READ, quoted verbatim, and the reading fork named where the record's class and the literature's class differ.

### Branch table (bound in advance)

(a) the galled-tree constraint IMPLIES the predicate -> the galled-tree class is the substrate's safe explanation class; the composed route survives ON the galled class. (b) galled-tree explanations EXIST that violate the predicate -> the counterexample's structure written; the class boundary named exactly between them. (c) the boundary is ARRANGEMENT-DEPENDENT -> the honest face: not a clean implication; the safe band named per face.

## THE CHECK

### The two structures, exactly (GT-F1)

**The galled-tree condition's exact form (the literature's own words).**

- "let w be a node that has two paths out of it that meet at a recombination node x. Those two paths together define a 'recombination cycle' Q. Node w is called the 'coalescent node' of Q, and x is the recombination node of Q." (Gusfield, Bansal, Bafna, Song 2007)
- "A recombination cycle that is node-disjoint from any other recombination cycle has been defined as a 'gall'... If a recombination cycle is edge-disjoint from any other recombination cycle in the network, then the network can be modified so that the cycle is node-disjoint from any other cycle." (same source)
- "A phylogenetic network where no recombination cycles share an edge is called a galled tree. A cycle in a galled-tree is called a gall." (ReCombinatorics text)
- Second pool, same condition in the biconnected form: "A rooted phylogenetic network N is called a galled tree if every reticulation edge contained in a nontrivial 'biconnected component' of N leads to the same reticulation node r." (Huson, Scornavacca 2011) - each non-trivial biconnected component carries exactly one reticulation node (level-1).
- The object class: "built on a directed acyclic graph containing exactly one node (the root) with no incoming edges... A node x with two incoming edges is called a recombination node." (Gusfield et al. 2007) - the literature's network has EXACTLY ONE ROOT.
- The class bridge: "What we have defined here as a phylogenetic network with single-crossover recombination is the digraph part of the stochastic process called an 'ancestral recombination graph (ARG)' in the population genetics literature." (same source) - the machinery's CwR output class and the literature's networks share the digraph part; the galled-tree explanation class is well-defined on the machinery's output class once the reading is fixed.

**The embedding predicate's exact form (Run 1291's bank, reused verbatim).** e embeds at (P_0, T, N) only if k_peak(simplify(A)) <= G_hap and the simplified longest-path edge count <= T (clauses 3 and 4 banked: clause 3 vacuous on the CwR class; clause 4 trivially satisfiable for a single-root member, P_0 holding G_hap genomes). G_hap = the map's per-generation haploid genome count (= 2N under the banked diploid convention; the units line carried).

**The reading fork (GT-F1's first deliverable).** The record's CwR class does not constrain roots; the literature's network has exactly one. Two readings of "galled-tree explanation":

- **R1 (the per-cycle reading, the brief's phrasing):** every recombination cycle carries at most one recombinant. Vacuously satisfied when no cycles exist. Under R1 the machinery's multi-root recombination fan (Run 1291's witness: M+1 roots, no coalescence, no cycles) is COMPLIANT and violates the predicate outright (k_peak = M+1, path = M). Under R1 the galled constraint buys nothing on the count face.
- **R2 (the literature's reading):** single-root network, no two recombination cycles share an edge. Under R2 the fan is OUT of the class (M+1 roots is not a network in this sense; forced to a single root, its breakaway branches coalesce at latest at the root, and the M cycles' trunk-side paths all share the backbone's edges: one blob, M recombinants, not galled - the orchestrator's "the fan is NOT galled" face CONFIRMED under R2, from the definitions).
- The verdict below is reading-robust: violating members are witnessed under BOTH readings; the safe class differs by reading and is named per reading.

### GB-1 THE K_PEAK FACE: a derived conditional theorem, and a witness past it

**The derived bound (record grade: derived from the read definitions, checkable line by line, not a published theorem; no source read states it).** For a single-root galled-tree explanation with sample size n (n haploid genomes sampled, n <= G_hap necessarily):

**k_peak(A) <= 2n, and the bound is tight.**

Argument (line by line):

1. Single root => every recombination node x lies in at least one recombination cycle (x's two parents' ancestral paths meet at their lowest common ancestor; at latest at the root).
2. Galled => the cycles are pairwise edge-disjoint; a recombination with two distinct meeting points would generate two cycles sharing the lower cycle's edges, so each recombination has a UNIQUE coalescent node w(x): each cycle is a simple diamond (x, w(x)).
3. Delete, for every recombination node, one canonical side of its cycle (its recombinant-side path, from x's recombinant parent up to w(x)). In the galled class this path is well-defined and carries no other recombination node (a recombination node inside it would generate a cycle sharing its edges). The remainder N' has every node with in-degree <= 1 and no recombination nodes: a forest of trees whose leaves are the n sampled genomes (every sample survives: each recombination node keeps its other parental side). A tree with l leaves carries at most l lineages at every depth, so N' carries at most n lineages at every depth (m <= n).
4. At any interval between consecutive events: k = m + O, where O = the number of open recombinations (their recombinant-side paths not yet re-coalesced). Each open recombination's OTHER cycle side (its trunk-side path, kept in N') covers the interval's depth along exactly one N'-lineage; two open recombinations with trunk-side paths along the same lineage share that lineage's edges, violating the galled condition; so the hosts are distinct and O <= m.
5. k = m + O <= 2m <= 2n. Tightness: the crown witness below reaches k = 2n.

Side-entry robustness (the refusable test (i)): a coalescence where an outside lineage merges into a recombinant-side path (a "side entry") turns N' from a tree into a forest with extra roots; the count argument survives unchanged (a forest's lineages at a depth are bounded by its total leaves, which is still n; the side component's leaves are sampled genomes). Reported, not assumed.

**The corollary (the safe regime on the count face).** The count clause k_peak <= G_hap holds for EVERY galled arrangement iff 2n <= G_hap, i.e. iff n <= N (G_hap = 2N under the banked convention). So:

- **n <= N: the count clause is galled-implied, all arrangements.** This is the derived shape the pre-registration's GB-1 was hunting; its driver is the sample size, not the arrangement.
- **n > N: the count clause is arrangement-dependent**, and the arrangement can saturate the cap:

**GT-FAIL-1 (the crown witness; count face; single-root, R2-compliant).** Sample n = N+1 haploid genomes (legal: n <= 2N). Each sample lineage carries one gall at a common depth band: recombination node x_i at depth d splitting lineage i into its trunk-side parent and a recombinant branch that climbs one edge and re-coalesces at w_i at depth d+1. The n cycles are pairwise edge-disjoint (disjoint lineages), each carries exactly one recombinant, the network has one root (the n lineages coalesce upward, binary mergers), every span overlaps on [d, d+1). At that band each of the n lineages is split in two: **k_peak = 2n = 2N+2 > 2N = G_hap. The count clause fails inside the galled class.** Simplify-clean (each recombinant branch carries its own sample's genuinely distinct material; the banked simplify license reused verbatim). The counts are computed, not asserted (GT-F2).

**The pre-registration's shape, honestly amended:** GB-1's "k_peak <= 2 + simultaneous galls" is confirmed as an inequality shape and refined: at most one gall is active per lineage at any interval (else shared edges), so k_peak <= n + (simultaneous galls) with simultaneous galls <= n; the cap 2n is driven by the SAMPLE SIZE, and the arrangement is free to saturate it - which the crown witness does. The arrangement is not bounded by the galled condition; the bound comes from the census's own sample.

**Context row from the literature (the event-count bound, a different quantity):** "The number of recombinations is never more than m/2" (ReCombinatorics text, galled-tree results section; m = sites: each gall holds a non-trivial incompatibility component of at least two sites, galls are node-disjoint). This bounds the NUMBER of recombination events, never the simultaneous lineage count and never the depth; m is independent of G_hap and T. Read as: the galled class bounds recombination COUNT on the topology axis; the predicate's two clauses live on the time-count axis; no transfer.

### GB-2 THE PATH FACE: no implication at any regime

The galled condition constrains cycle sharing only. Depth appears nowhere in the read definitions. **GT-FAIL-2 (the chain witness; path face; single-root, R2-compliant, works at every sample size).** A single lineage carrying M sequential galls: recombination node x_i at depth d_i, recombinant branch climbing one edge, re-coalescing at w_i at d_i+1; x_{i+1} above w_i, so the trunk-side path segments [x_i, w_i] are pairwise disjoint: the M cycles are pairwise edge-disjoint, each with one recombinant, one root. k_peak = 2 throughout (the count clause PASSES). The longest root-to-leaf path's edge count is Theta(M): each gall contributes its recombination node and its one-edge recombinant detour. Choose M > T: **the simplified longest-path edge count exceeds T while the count clause holds.** The two clauses are INDEPENDENT inside the galled class (the crown passes path and fails count; the chain passes count and fails path). Simplify-clean (distinct breakpoint per gall: the recombinant branches carry disjoint intervals, which simplify preserves; the banked license reused). GT-F2 honored: the structure is written out and the counts computed.

The delta against Run 1291, named: Run 1291's FC-4 witness (the fan) is OUTSIDE the literature's galled class (R2); this loop's chain witness is INSIDE it. The failure class therefore extends into the galled-tree exact cases, which is this room's reason to exist.

### GB-3 THE ARRANGEMENT FACE: the boundary's shape

- The galled condition's work on the count face is exactly one constraint: at most one open gall per lineage at any interval. Everything else in the cap (2n) comes from the sample size and the tree structure, which the galled class inherits from being a single-root network.
- Arrangements that embed (within the galled class): every galled arrangement on n <= N samples whose simplified path edge count is <= T. Arrangements that violate: gall-crowns on n > N (count face), gall-chains deeper than T (path face), and under R1 anything fan-like (vacuous compliance, unbounded k_peak).
- So the boundary is NOT a clean implication (branch (c)'s honest face) and is NOT clean absence either (branch (b)'s witnesses): it is a compound, named exactly below.

## THE ADJUDICATION

**Branch (b) fires, reading-robust, with branch (c)'s honest face as the boundary's shape.** Galled-tree explanations exist that violate the predicate: witnessed under R1 (the fan, vacuously compliant) and under R2 (the crown and the chain, fully non-vacuous, single-root, edge-disjoint cycles). "Galled => embeddable" is FALSE as a class statement under both readings. And the boundary is not a clean implication on either reading: on the count face there is a real derived conditional (galled => k_peak <= 2n, hence <= G_hap on n <= N, all arrangements); on the path face there is no implication at any regime.

**The safe class, named exactly (the deliverable's first half).** Within the single-root galled class: { galled, n <= N, simplified path edge count <= T }. On this class the predicate passes: count by the 2n derivation (all arrangements), path by membership, clause 3 vacuous (CwR), clause 4 trivial (one root, P_0 holds G_hap genomes). Under R1 the safe class shrinks further (single-root must be demanded; the vacuous multi-root members are unbounded). The galled condition's purchase: on the safe regime it converts the count check into a sample-size test; it never touches the path check.

**What still exceeds, named exactly (the deliverable's second half).** GT-FAIL-1: gall-crowns on n > N samples (k_peak = 2n > G_hap; count face; arrangement-saturated). GT-FAIL-2: gall-chains with M > T sequential galls (simplified path > T with k_peak = 2; path face; every regime). Under R1: any multi-root fan-like member (vacuous compliance, unbounded k_peak).

**The poly exact case buys no embeddability (the axis finding).** "When there is a galled-tree for M, there is a reduced galled-tree for M, and it can be found in polynomial time" (Gusfield et al. 2007); "A galled-tree (if one exists) produced by the algorithm minimizes the number of recombinations used over all possible phylogenetic-networks" and "the NP-hard problem of finding a MinARG has a polynomial-time solution" in that case (ReCombinatorics text); "This approach finds a recombination network that is a galled tree, if any exists, in polynomial time" (Huson, Scornavacca 2011). All poly statements live on the TOPOLOGY axis (minimum recombination reconstruction, the four-gamete test's exclusion, the perfect-phylogeny theorem). The embeddability predicate lives on the TIME-COUNT axis. The poly solvability of the galled class prices nothing about the predicate; the loop's two witnesses are poly-checkable failures inside the poly-solvable class.

**Sub-bill 1's narrowed shape: dies as a total route (unchanged); the conditional's live face narrows again.**

```
A_composed(S) = explanation (the machinery) then conversion (Run 1290's steps)
success = machinery-success AND embeddability AND the measure reading
machinery-success: unknown (Run 1289, carried)
embeddability on the galled subclass (this loop's addition):
  count clause: galled => k_peak <= 2n (record-grade derived, tight);
    holds for ALL galled arrangements iff n <= N;
    arrangement-dependent for n > N (crown witness: 2n > G_hap)
  path clause: never implied (chain witness: path = Theta(M) > T,
    k_peak = 2 throughout)
  reading fork: R1 (per-cycle): the fan is vacuously compliant and
    violates outright; R2 (single-root literature class): the fan is
    out and the two new witnesses fire
  => the route's live face narrows to
     {galled, single-root, n <= N, simplified path <= T}
the measure reading: open (sub-bill 3, carried)
```

Direction note, filed under the bill's own arithmetic: the route's live face shrinking again STRENGTHENS H_constrained's hardness face (the second measured leg after Run 1291's). The route's conditional revival, if it comes, lives exactly on the safe class: machinery outputs that are galled, single-root, on n <= N samples, and shallow. Whether the machinery's posterior ever emits such outputs is the booked ensemble-mass face, not this loop's question.

**Next move (one well-formed question for the next loop, per Run 1291's booking):** the ensemble-mass face: does the map's range carry non-negligible sample mass admitting galled-tree explanations, and at which sample-size regime (n <= N, where the count clause is safe for all arrangements, vs n > N, where it is arrangement-dependent), and does the machinery's posterior put mass on galled (typically non-minimal, over-reticulated) explanations? The regime split and the over-reticulation row (banked in Run 1291's regime leg) are this loop's additions to that room's setup. One question per loop.

## No-claim discipline (paramount)

No P=NP and no P!=NP claim appears anywhere in this bank. The findings are about a class boundary (derived from read definitions), a bound's existence (record-grade derived, marked as not-published, tight, and never stated in any source read), two witnesses (constructed, counts computed), and a route's shape (dies as total, conditional narrowed). The poly exact case is banked prior literature reused with venue and year, never a new claim. The regime pricing uses priced language (safe iff, arrangement-dependent, witnessed), never an established-fact claim beyond the quotes and the derivations. Nothing averaged: per-face rows, per-reading rows, per-regime rows. No absence claim: the safe class is positively named; what is unknown is named as unknown. The 2n bound's argument is checkable line by line against the quoted definitions; it is a reading of the record, not a theorem claim.

## The figure census (all fifteen, applied or silent)

| figure | line (verbatim) | application here |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | per-face rows (count/path), per-reading rows (R1/R2), per-regime rows (n <= N / n > N): no averaged row exists |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | the literature's poly reconstruction is frame-internal to the topology axis; the embeddability predicate is the external check the poly result cannot certify |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | the anchor: the map's fixed (P_0, T, N), the one-generation edge law, the quoted definitions; none moved |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the galled-tree sources share one definitional root pool (Gusfield's; the survey restates it): counted once for the definition; the separate pool: the record's CwR class and Run 1291's banked sources |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | the count-face derivation works; the break is the path clause and the n > N regime; no polish (simplify, galled restriction) closes them |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | no verdict banks on assumed embeddability or assumed safety; the bound's argument and the witnesses are named line by line |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | the class-boundary method (read the constraint's exact form, derive against the predicate's exact form, witness the violation, name the safe class) is reapplicable to the next room |
| Fig 4 | :28-29 "The transform between scales loses information, and that is the point. ... something carried up and brought back down will not match what was sent." | this loop IS a round trip: the topology-axis class carried down onto the time-count axis; R_T is the gap the topology-only definition cannot hold |
| Fig 4 | :31-32 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold." | the gap is the finding: the literature's class carries no time parameter, which is exactly what the embeddability question needs |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | the composed route's success is a product; the embeddability factor stays 0 on the witnessed subclasses; the galled restriction does not restore the product |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the audit's bargain: the 2n derivation plus two witnesses plus the reading fork cost less than either an unearned implication or an unpriced non-implication |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over. Nothing leaves the library. What falls is the reach." | the pre-registered candidate shape "galled => the predicate" is refused as a class statement; the route's standing to be composed over as total falls again; nothing deleted |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | the 2n derivation and both witnesses compose from the record's own atoms (Run 1291's predicate and counting argument) plus the quoted definitions; the only import is the definitions, carried in the literature's own words |
| Fig 6 | :29-30 "inward: is our representation adequate to hold it? ... outward: does another frame already hold it?" | inward: the embeddable class holds the galled class only on the named safe subclass; outward: the galled-tree literature already holds the constraint's exact form (imported, debited: one definitional root pool, the survey a restatement) |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | the composed route's reach falls again (the safe face narrows to {galled, single-root, n <= N, path <= T}); nothing deleted |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the room: a class-boundary pass between two structures' exact forms, not another totality check; it matches Run 1291's booked residual exactly |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | not used for absence: the violations are positively witnessed; the safe class is positively named; no absence claim anywhere |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | the machinery's mass on the violating galled subclasses is unreachable-at-this-budget (unmeasured); the remedy is the booked ensemble-mass room, not a new atom |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | the question split: count face vs path face vs reading fork; three well-formed sub-questions, each closed or priced |
| Fig 9 | :54-59 "A bundled problem is usually a union of overlapping conditions ... the residue is finally describable." | "is every galled-tree explanation embeddable" was a union; unbundled, the residue is categorically different: a regime-conditional theorem shape on one face, never-implied on the other, and a reading fork on the class itself |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | inverted as banked: the conversion reconstructs a legal preimage only on the embeddable subclass; the galled boundary is where its reconstructing power ends, now computed exactly on the galled subclass |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | every quote carries venue and year; the ground: the read definitions, the line-by-line derivation, and the two computed witnesses |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | embedding is priced as constraint-and-arrangement: the topology constraint plus the temporal arrangement together decide it; the constraint alone does not |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the literature's derivation problem (minimum recombination on sites) is a substituted habitat for the embedding question; the poly result proves wiring on the topology axis, never capability on the time axis |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... A recipe that names only its ingredients has recorded half of itself." | the galled explanation's bond: cycle edge-disjointness (a topology bond); the preimage's bond: generation-indexed one-generation hops (a time bond); the re-bond is unavailable on the witnessed subclasses at the map's fixed N and T |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits: the definitions and the bound's argument; actions: what would settle the machinery's mass on the violating subclasses (a run at the map's parameters): held apart |
| Fig 13 | :127-129 "Nothing about a composed term tells you, from looking at it, which route produced it ... It is recoverable from the lineage." | the galled tree is a partial lineage record; the 2n bound is a counting law for that record's cycle structure; the DTWF preimage is the full lineage the partial record's time-arrangement may not fit |
| Fig 13 | :134-135 "Unreachable is a verdict here, not a silence" | the per-member predicate verdict stays poly-computable on the galled class (Run 1291's sweeps, reused); what the check cannot say: which embeddable sparse explanation to emit instead (the NP-hard face, banked) |
| Operators | :73-74 "Negation is the refusal of a claim." | the refusal: "galled => embeddable" is negated as a class statement; the safe subclass is the surviving term; nothing removed from the record |
| Symbols | :56-59 "How much residual remains once phi explains what it can. ... May be greater than zero." | the leftover: the ensemble-mass face (per regime n <= N / n > N); the machinery's mass on the violating subclasses; the measure reading; the bill proper: nonzero, priced |

## Unknowns, named

- Whether the machinery's posterior ever emits galled-tree explanations at the map's parameters, and with what mass per regime: unstated in anything read; the ensemble-mass face is the booked next room.
- Whether the map's sampling regime includes samples with n > N (the crown witness's regime): a parameter of the map's protocol, carried, not priced here.
- The unconditional witnesses live on no-SNP data (no mutations placed), which is generally OUT of the map's range (Run 1291's scope line, reused verbatim); on the map's range the violating subclasses' non-emptiness is regime-priced (the over-reticulation row), open as a theorem.
- The 2n bound is record-grade derived from the read definitions; it is not a published theorem and no source read states or contradicts it; a formal write-up would be a new artifact, not banked here.
- The read scope of Gusfield et al. 2007: the definition-bearing sections verbatim; the later multiple-crossover decomposition sections read as text and not load-bearing. The ReCombinatorics PDF: text-extracted and the galled-tree sections read; the lower-bound sections skim-priced.
- The map's own parameter values (fixed P_0, T, N, the haploid/diploid convention): carried as the map's constants; the classes' firing depends on them; the check computes per instance.
- The poly grades are readings of the constructions' structure, marked as readings (the record's standing grade note, carried).

## Sources

- Gusfield D, Bansal V, Bafna V, Song YS (2007), "A Decomposition Theory for Phylogenetic Networks and Incompatible Characters", J Comput Biol 14(10):1247-1272 (PMC2581772)
- Gusfield D, ReCombinatorics text (CSandBIO.pdf), UC Davis (csiflabs.cs.ucdavis.edu/~gusfield/CSandBIO.pdf), downloaded and text-extracted this loop
- Huson DH, Scornavacca C (2011), "A Survey of Combinatorial Methods for Phylogenetic Networks", Genome Biol Evol 3:23-35 (PMC3017387)
- Search-snippet-priced (corroborating-secondhand): Gusfield 2007 lower-bound paper (ScienceDirect S0166218X06003702 snippet); PubMed 29028179 snippet
- Reused verbatim from the prior banks' reads: Kelleher et al. 2018 (PLoS Comput Biol 14(11):e1006581); Wong et al. 2024 (Genetics 228(1):iyae100); prior-run definitions: watson_embeddability.md (Run 1291), watson_conversionface.md (Run 1290), watson_argthread.md (Run 1289), watson_hcandidate.md (Run 1288)
