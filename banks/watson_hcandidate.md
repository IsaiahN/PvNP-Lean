# The H-Candidate Audit (the population-history map, banked 2026-12-12)

Loop question (one, well-formed): does the population-scale map H (population history -> sample genomes), whose inversion is ARG inference, satisfy the OWF definition's clauses C1/C2/C3 clause by clause; does it evade the right-inverse construction that refused f_n; and what remains unproven?

Mode: **specified** (candidate-grade audit; nothing here is settled by the ground; the hardness faces are unproven; no P=NP or P!=NP claim anywhere).

Provenance: this is the named next room of the meiosis-OWF audit (watson_meiosis_owf.md, Run 1287's refusal lesson: LOSS IS NOT HARDNESS, THE SPARSITY OF THE PREIMAGE SPACE'S CONSTRUCTIBILITY IS). The next room differs from the last (a different map, population-scale) and matches the surfaced residual (where is the hardness) (Fig 7 :36).

Direction check (C2, filed before the audit): the pre-registration below was drafted BEFORE the audit, with the constant-history face named FIRST among the dangers, so the sought-for shape (a surviving formal-OWF candidate) is refusable by the same test as anything else.

## SEARCHED (first)

The record was searched before the world: the ARG-inference complexity rows (minimum-recombination NP-hard; Li-Stephens intractability; the ARG methods' empirical burden) are ALREADY banked in watson_meiosis_owf.md at its V3 face, and are reused here verbatim. Grep for the H-specific faces (population-history right inverse, constant-history preimage, forward Wright-Fisher complexity, ARG recoverability): not in the closure; the world read was owed and taken. No figure line in the corpus governs population-scale inversion; the figures govern the audit's shape, the world prices the complexity faces.

## THE PRE-REGISTRATION (before the audit)

### The formal statement (as drafted, unrestricted form)

```
H_N : History x R_N -> Genomes
  History = (initial population P_0, environment schedule E, generation count T)
  r_N in R_N : the per-generation randomness (parent choices, crossover
               breakpoints, mutation draws)
  Wright-Fisher form: each generation draws parents from the previous
               generation, applies recombination and point mutation per the
               fixed rates; the output is the final generation's genomes (the
               sample).
  Forward cost: poly per generation (sampling + mutation + recombination);
               poly(N,T,n) total for genome length n. C1 by construction.
  Family: {H_N} over (population size N, generations T, genome length n);
               the SAME operator at every scale.
  Ensemble: the coalescent prior (CwR; the SMC as the practical
               approximation) over histories and randomness. This is the
               average-case measure.
  INVERSION TASK (the definition's C2, any-preimage): given the sample
               genomes, find ANY (History', r') with H(History', r') = sample.
```

### The named dangers, in order (H-F2 respected: the constant-history face FIRST)

1. THE CONSTANT-HISTORY FACE (named first): the sample's genomes as the founding population, the population frozen for T generations. If the domain admits it, a poly-time preimage computable from the sample alone exists.
2. THE MUTATION-BRIDGE FACE (named second): even with the initial population fixed, point-mutation draws are part of the chosen input; any target genome is reachable from any parent genome by mutating the differing sites, so the final generation can be built from arbitrary parents by chosen crossover + mutation draws.
3. THE TRUE-HISTORY TASK FACE: restricting the task to recovering the TRUE history leaves the OWF definition's any-preimage quantifier (the same escape f_n refused).

### Falsifiers

- **H-F1:** the candidate's hardness claimed from the worst-case NP-hardness. The worst-case cousin (minimum recombination) is PRICED, never the average-case statement.
- **H-F2:** the right-inverse evasion claimed without the trivial-history face. The constant-history preimage is named FIRST.
- **H-F3:** the variants averaged. Per-face rows throughout.

### Branch table (bound in advance)

(a) H evades the right inverse under a NAMED exclusion premise: the exclusion is a PREMISE, priced as one; the candidate banks as CONDITIONAL, its hardness face the open bill. (b) H admits a poly-time right inverse (the constant-history face or another dense-preimage face): the candidate REFUSED like f_n, the face named. (c) the audit stalls on the preimage space's structure: the honest face priced.

## THE AUDIT, CLAUSE BY CLAUSE

### [C1] the forward clause: MET BY CONSTRUCTION

One Wright-Fisher generation is finite combinatorial work: parent sampling, crossover, point mutation, poly(N) per generation, poly(N,T,n) total. The world corroborates at the implementation grade: forward simulators run whole chromosomes at population scale (SLiM, PLoS Genetics 2014: "simulating the functional regions in a typical human chromosome ... over 10^5 generations in a population of size N = 10^4 ... takes ~4 days on a single core", i.e. poly with large constants), and the discrete-time Wright-Fisher likelihood itself runs in time linear in the population size with provably bounded error (Terhorst et al., DTWF scaling, PMC10245735: "an algorithm that approximates the DTWF model with provably bounded error and runs in time linear in the size of the population"). C1 holds; it was never the break (same as f_n).

### [C2-H] the hardness clause: FAILS BY CONSTRUCTION on the unrestricted form; TWO right inverses found

**Construction 1, the constant-history face (named first per H-F2):**

```
g_H(S) = (P_0' = S as the founding population, E' frozen dynamics, r' = the
          corresponding deterministic draws)
H(g_H(S)) = S for EVERY sample S. Cost: poly(|S|).
```

If the domain admits free initial populations, g_H is a total, poly-time-computable right inverse computable from the output alone. This is f_n's death exactly: a dense preimage space (the frozen history is one of arbitrarily many) with a CONSTRUCTIBLE preimage. Not an empirical difficulty; a construction inside the definition's own atoms (Fig 6 :21).

**Construction 2, the mutation-bridge face (it survives the initial-population fix):**

Fix the initial population (P_0 a constant of the map, not an input) and let the adversary choose only the randomness r'. Run generations 1..T-1 with any draws; call the resulting population Q. At the final generation, assign each child the target genome: choose parents arbitrarily from Q, choose the crossover draws to source one parent throughout, and choose the mutation draws to convert that parent's genome into the child's target at every differing site. Under the standard per-site point-mutation model with the draws as input, the child is exactly the target. Then H(r') = the sample. Cost: poly over the total genome size. This construction is a right inverse EVEN WITH the initial population fixed, and it also satisfies the pre-registered exclusion premise (T generations of dynamics; minimum divergence founder-to-final is arrangeable). The pre-registration's exclusion (T generations of change / minimum divergence) does NOT exclude this face.

**Why the constructions are the verdict, and what would change it:**

- The definition's C2 is any-preimage. Both constructions produce legal preimages from the sample alone in poly time. Under the unrestricted form, no reweighting of the coalescent ensemble restores one-wayness while the task stays any-preimage (the constructions are total).
- The escape routes, and why each leaves the definition or changes the clause:
  1. Restrict the task to the TRUE history. Not an OWF clause (the same refusal f_n priced).
  2. Require the preimage to lie in the coalescent support (the distributional-inversion clause). This is a clause CHANGE, not the standard definition: the any-preimage quantifier is what the constructions exploit. Priced as a premise and named as a clause move, never hidden.
  3. Legality-band the mutation draws (the map defined only on randomness whose mutation count is within the typical band). A promise-shaped restriction of the domain: a legitimate formal object and a weaker, different clause. Priced as a premise.
  4. Compress the output (a signature of the sample). A different forward map; a different loop if pursued.

**The preimage space's structure (evidence, priced separately, never a verdict either way):**

- The map is genuinely lossy: "the time of a recombination event on a lineage cannot be inferred from data" (Brandt et al., Genome Biol Evol 2024 / Nature Reviews Genetics 2024 review). Non-identifiability of recombination times; the loss is real.
- The preimage space is multi-valued at the topology grade: two inference methods (KwARG and ARGweaver) return ARGs with 7 and 37 reticulations for the same Drosophila data (Lewanski, Grundler, Armstrong, Genetics 2024 / bioRxiv 2023, via the ILP level-minimization paper's application section, arXiv:2608.28659).
- Recoverability is probabilistic, not guaranteed: the probability the true topology can be recovered from data is computed under simplifying assumptions and is strictly below 1 in the modelled regimes (arXiv:2110.04848).
- Run 1287's lesson applied: this density is NOT the refusal (f_n died of a constructible preimage, not of density) and it is NOT the hardness (a dense preimage space with no efficient finder is exactly what an OWF wants). The density rows price the loss face (Fig 4 :28-29); the two constructions price the refusal.

**The worst-case cousin, priced (H-F1 respected):**

- Minimum-recombination ARG construction is NP-hard (Wang, Zhang and Zhang, J Theor Biol 2001; NP- and APX-hard corrected, Bordewich, Charlesworth and Semple 2007); the SPR distance between leaf-labelled trees is NP-hard (Hein et al. 1996; Allen and Steel 2001; Bordewich and Semple 2005), and the representations paper names the open face: "it is unclear what the complexity is when there is a degree of internal node sharing between trees" (Lewanski et al., Genetics 2024) - i.e. the complexity of the ARG-SHAPED task is open even combinatorially.
- The exact Li-Stephens likelihood is intractable and approximated by the HMM (Li and Stephens 2003); the average-case FORWARD face is even known SUBLINEAR in the panel size (Rosen and Paten, Algorithms Mol Biol 2019: observed O(k^0.35) on 1000 Genomes) - the likelihood computation is a different quantity from the inversion; priced per-variant, never averaged.
- All of these are worst-case or empirical-burden rows. NONE is an average-case hardness statement for the inversion under the coalescent prior. That bill is unwritten anywhere found (same verdict as the meiosis audit's V3 face; the absence is a SEARCHED result, not a proof of absence, Fig 8 :39).

### [C3] the family clause: SATISFIED

The Wright-Fisher operator is the same operation at every (N, T, n); {H_N} meets the fixed-operation requirement. Like f_n's C3, satisfied and never the break.

### The distribution face

The ensemble is named: the coalescent-with-recombination prior over histories and randomness; the SMC is the practical approximation and its distribution differs from the true CwR (Wiuf and Hein 1999; the 2026 Frontiers review: "the distribution of ancestries produced in this way only approximates the 'true' distribution"). Any average-case bill must name the measure exactly: CwR and SMC yield different bills. The measure is the bill's shape parameter, not an afterthought.

### The fitness face

Untouched: the environment's check is separate from the forward map; the corridor's find/check shape stands. This audit prices the map only.

## Falsifier outcomes

- **H-F1: RESPECTED.** The worst-case rows are priced as cousins; no hardness claim is built on them.
- **H-F2: FIRED AND CONFIRMED.** The constant-history face was the pre-registered first danger and it fired on the unrestricted form; the audit's NEW finding is the mutation-bridge face, which is worse than the pre-registered danger: it survives the pre-registered exclusion premise. Named, priced, not buried (A8).
- **H-F3: RESPECTED.** Per-face rows throughout; nothing averaged.

## THE ADJUDICATION

**Branch (b) fires on H as pre-registered: the unrestricted candidate is REFUSED AT C2**, by the same mechanism that refused f_n: a poly-time-computable right inverse (two constructions found, the constant-history face and the mutation-bridge face, both total and computable from the sample alone). The next room differed from the last and it arrived at the same wall; that is a banked result, not a mirror (the wall is the definition's any-preimage quantifier meeting a map whose randomness is part of the input).

**Branch (a) fires on the constrained form: H_constrained banks as a CONDITIONAL candidate**, under a strengthened exclusion premise the audit found necessary:

```
H_constrained: the initial population fixed at stationarity; the rates fixed;
  the input = the randomness r' alone; the inversion task under the
  distributional-inversion clause (the preimage must lie in the coalescent
  support) or under a legality band on the mutation draws.
  C1: by construction (unchanged). C3: by construction (unchanged).
  C2: OPEN. The two constructions are excluded by the premise, and no
  positive hardness statement exists; the right-inverse evasion is NOT
  established, it is bought by the premise and priced as one.
```

The premise is priced: it changes the clause (distributional or promised), it is stronger than the pre-registration's named exclusion, and it is the candidate-defining move. The candidate is a CANDIDATE; the hardness face is unproven.

**The bill's shape (the priced remainder):**

> "For samples S drawn from the coalescent-with-recombination ensemble under the fixed forward map H_constrained (initial population at stationarity, rates fixed, the measure named CwR, not SMC), no poly-time algorithm A with A(S) = (r', History') satisfying H_constrained(History', r') = S succeeds with non-negligible probability."

Sub-bills, priced separately:
1. The right-inverse face under the exclusion premise: is there a THIRD poly-time preimage construction that evades the strengthened premise? Open.
2. The bill proper: the average-case statement above. Unwritten anywhere found.
3. The measure's exact definition: CwR vs SMC changes the bill's statement; the measure must be fixed before the bill is provable or breakable.

**Next move (one well-formed question for the next loop):** Under H_constrained's strengthened premise, does the known poly-time ARG-consistency machinery (threading per ARGweaver; the initial-ARG construction per ARGinfer) lift to a poly-time preimage of H_constrained - i.e. does a third construction exist that the strengthened premise also fails to exclude? A different room again: the right-inverse face of the constrained candidate, not another unrestricted variant.

## No-claim discipline (paramount)

No P=NP and no P!=NP claim appears anywhere in this bank. Every NP-hardness statement is the literature's worst-case result, reused verbatim with its citation, priced as a cousin. The refusals are by construction against the definition's clauses, not by lower bound. The candidate was and remains a candidate; the constrained form's hardness face is open; the clause moves are named, not smuggled.

## The figure census (all fifteen, applied or silent)

| figure | line (verbatim) | application here |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | faces and variants priced per-face; no averaged row exists |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | the preimage space's density is frame-internal evidence; the constructions are the external check |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | the OWF definition C1-C3 is the anchor; it did not move to accommodate the candidate; the clause moves are named as moves |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the ARG-inference sources share the population-genetics pool; corroborated from the separate complexity-theory rows |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | C1 and C3 verified (they work); C2 broken on the unrestricted form; no polish of the family clause rescues it |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | the audit stopped at the break; no reading banks on presumed one-wayness |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | the clause-by-clause audit method is reused from the meiosis loop as a reapplicable method |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | the loss face is measured honestly: recombination times unidentifiable, topologies multi-valued; the gap is reported, not hidden |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | the clause audit is a product; C2 at zero stops the mint on the unrestricted form |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the refusal's bargain: stating the refusal plus the located bill costs less than the false hardness claim |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over." | H's standing to be composed over as an unrestricted OWF candidate is removed; nothing deleted |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | both right-inverse constructions compose from the definition's own atoms (free inputs, free draws); no import needed to refuse |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | the reach falls for compositions presuming H one-way; nothing is deleted |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the room differed (population-scale map) and matched the residual; it arrived at the same wall, which is a finding, not a mirror |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | the absent average-case bill is a silence, not a tractability verdict; priced open |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | the bill is unreachable-at-this-budget, not underivable; the instruction is more search, not another atom |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | the one question was split into the faces (constant-history, mutation-bridge, distributional clause, measure) by pre-registration |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room." | the literature search is unsealed; absence reported as absence |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | applied inverted, exactly: the two constructions are reconstructers, so H's one-wayness claim cannot survive them |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | the ground here is the constructions plus the definition, both independently checkable |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | hardness is priced as map-and-adversary's-given: each construction names what the adversary holds (the sample; the free inputs) |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the abstract Wright-Fisher model is a substituted habitat for real populations; the verdicts are about the model, named |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... A recipe that names only its ingredients has recorded half of itself." | the randomness IS the bond of this candidate; the refusal turns on which quantities are inputs (the arrangement), not the ingredients |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits: the definition and constructions; actions: what would settle the bill (a proof or a third construction); held apart |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... the arrangements over those six do not run out." | substrate untouched; the refusal is an arrangement-level verdict over one candidate |
| Operators | :73-74 "Negation is the refusal of a claim." | the unrestricted-form verdict is a negation, not a subtraction: nothing removed, H's standing refused |
| Symbols | :56-59 "How much residual remains once phi explains what it can. ... May be greater than zero." | the leftover is nonzero and priced: the bill in three sub-parts |

## Unknowns, named

- Whether a universal poly-time any-preimage construction exists for the combinatorial ARG-explanation task (explain any binary matrix with SOME number of recombinations) was not settled by the sources read; the galled-tree case is poly and the minimum case is NP-hard, and the middle is the open face the representations paper names.
- Whether the distributional-inversion clause has a settled name and literature (the record's own clause-shape finding; not verified against the average-case literature here).
- The exact legality-band formalization (what counts as a legal mutation-draw vector) is the premise's open parameter.
- The third-construction question (the next move) is open.

## Sources

- Forward simulation: SLiM, PLoS Genetics 2014 (PMC3730910); DTWF scaling, PMC10245735 ("provably bounded error ... linear in the size of the population"); AnA-FiTS, BMC Bioinformatics 2013 (10.1186/1471-2105-14-216)
- Minimum recombination NP-hard: Wang, Zhang and Zhang, J Theor Biol 2001 (PMID 11339907); Bordewich, Charlesworth and Semple 2007; tamnd ARG-inference bounds page
- SPR distance NP-hard; open ARG-complexity face; multi-valued inference: Lewanski, Grundler, Armstrong, Genetics 2024 (PMC11373519 / PMC10635123); ILP level-minimization, arXiv:2608.28659
- ARG inference methods and burden: Rasmussen et al. 2014 (PLoS Genetics, e1004342); ARGinfer, PLoS Comp Biol 2022 (10.1371/journal.pcbi.1009960); SINGER, Nature Genetics 2025 (s41588-025-02317-9); Nature Reviews Genetics 2024 review (s41576-024-00772-4); Frontiers Bioinformatics 2026 review (10.3389/fbinf.2026.1878981)
- Recoverability / identifiability: arXiv:2110.04848 (recoverability of ARG topologies); Brandt et al., GBE 2024 (evae005)
- Li-Stephens: Li and Stephens 2003; average-case sublinear forward algorithm, Rosen and Paten, Algorithms Mol Biol 2019 (PMC6446408)
- SMC approximation: Wiuf and Hein 1999; McVean and Cardin 2005; Marjoram and Wall 2006
