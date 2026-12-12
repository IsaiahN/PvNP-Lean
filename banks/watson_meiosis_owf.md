# The Meiosis-OWF Candidate Audit (banked 2026-12-12)

Loop question (one, well-formed): does the candidate f(parents, meiosis randomness) = child satisfy the OWF definition's clauses C1/C2/C3 clause by clause, what exactly is the inversion problem and what is known about it, and what remains unproven?

Mode: **specified** (candidate-grade audit; nothing here is settled by the ground; the hardness faces are unproven; no P=NP or P!=NP claim anywhere).

Direction check (C2, filed before the audit): the pre-registration below was drafted BEFORE the audit, with the falsifiers and branch table bound in advance, so the sought-for shape (a surviving formal-OWF candidate) is refusable by the same test as anything else.

## SEARCHED (first)

Grep of the decode record for meiosis | phasing | coalescent | haplotype: zero matches. The answer is not in here and unfound; the world read was owed and taken. No figure line in the corpus governs haploid-genome inversion; the figures govern the audit's shape, the world prices the complexity faces.

## THE PRE-REGISTRATION (before the audit)

### The formal statement

```
f_n : {0,1}^n x {0,1}^n x R_n -> {0,1}^n
  P1, P2 : haploid genome strings, length n
  r in R_n : a legal meiosis mask = crossover breakpoint set B subset {1..n-1}
             (segments alternate source between P1 and P2 at each breakpoint)
             plus the mutation draws m: positions -> symbol changes
  c[i] = P_{s(i)}[i] mutated per m, where s(i) is the source segment at i per the mask
Forward cost: O(n) per child. C1 by construction.
Family: {f_n} over genome lengths n; the SAME operator (crossover, segregation,
        mutation) at every n. The fixed-operation requirement.
Ensemble: (P1,P2) drawn from the population's genome distribution, r from the
        meiosis distribution (breakpoint density per bp, obligate crossover).
        This ensemble is the average-case measure.
```

### The inversion variants, priced separately (never averaged)

- **V1 (full inversion):** given c alone, find any (P1', P2', r') with f_n(P1', P2', r') = c. THIS is the OWF task as the definition's C2 states it ("hard to invert on average" = hard to find a preimage).
- **V2 (parents given):** given c, P1, P2, find r' with f_n(P1, P2, r') = c.
- **V3 (population variant):** given a population snapshot, find the coalescent/ancestral-recombination-graph structure. (Not an inversion of f_n; priced for the remainder.)

### Falsifiers

- **MO-F1:** the candidate's hardness claimed from the biology's difficulty. The hardness face needs a complexity statement about the SPECIFIED task, never an empirical difficulty or a search-space size.
- **MO-F2:** the variants averaged. V1/V2/V3 priced per variant.
- **MO-F3:** the tractable variant hidden. Named and priced, never buried.

### Branch table (bound in advance)

(a) candidate survives at one or more variants: banked as the first formal-OWF candidate with the priced remainder. (b) the hardness shape does not hold: refused at C2 with the face named. (c) mixed: per variant.

## THE AUDIT, CLAUSE BY CLAUSE

### [C1] the forward clause: MET BY CONSTRUCTION

Crossover, segregation and point mutation are finite combinatorial operations over genome strings; one child costs O(n). The substrate swap (forward map = meiosis, development bypassed) discharges Run 1278's caveat 1 at the candidate grade, and the discharge stands: it is a reapplicable method, not a recording of one success (Fig 4 :23). Banked.

### [C2] the hardness clause: FAILS BY CONSTRUCTION at V1

The construction:

```
g : c |-> (c, c, r_any),  r_any any legal mask in R_n.
f_n(c, c, r_any) = c  for EVERY legal mask, because every copied segment is
identical whether sourced from P1 or from P2. Cost: O(n).
```

g is an efficiently computable right inverse: f_n ∘ g = id on outputs. A function with an efficiently computable right inverse cannot be one-way. This is not an empirical difficulty; it is a construction inside the definition's own atoms (Fig 6 :21), and it is robust to every restriction the candidate can afford while keeping the inversion task defined as "find any preimage":

- Obligate crossover (at least one breakpoint per chromosome): crossovers between identical segments are invisible in the output; the mask is irrelevant.
- P1 ≠ P2 enforced: take P2 = c except at one base lying inside a segment the mask sources from P1 (in the abstract combinatorial model, adjacent breakpoints yield zero-length switches). Still O(n).
- Mutation present: it does not touch the argument.

The pre-registration's V1 row priced this variant "EXPONENTIAL, plausible-unproven" from the size of the ancestor search space (population genome space squared times the randomness). MO-F1 fired on the pre-registration's own row: that figure counts the space of TRUE ancestors, but C2's inversion task asks only for ANY preimage, and a constructive one exists. The search-space size was a frame-internal quantity (Fig 1 :25-26); the right inverse is the external check that refused it.

The two escape routes, and why each leaves the definition:

1. **Restrict the task to recovering the TRUE (P1,P2,r).** Not an OWF clause. The definition's C2 is any-preimage. Moving the task moves off the definition the candidate claims to satisfy.
2. **Restrict the domain (parents iid from a diverse population, preimage required from that population).** The task becomes parentage assignment. The literature shows it is poly-time (a pairwise exclusion scan) and statistically easy with dense markers: accurate below 0.1 percent error at ~100 independent SNPs, most pairs excluded in under a minute (Whalen et al. 2018; Huisman 2017). Tractable, not hard.
3. **Compress the output (f_n emits a signature of c).** A different candidate: the forward map is no longer meiosis. Re-census in a later loop if pursued.

### [C2] V2 (parents given): TRACTABLE-WITH-INFORMATION, and not an OWF face in any case

Where P1 and P2 disagree, the mask is read off position by position; ambiguity exists only where they agree, and any consistent mask is recoverable by a switch-cost dynamic program. This is trio phasing, and the literature confirms the honest danger face exactly: with both parents genotyped, phasing is deterministic Mendelian logic, the gold standard, resolving most heterozygous sites outright (ISOGG; trioPhaser, BMC Bioinformatics 2021; Marchini et al., AJHG 2006, which extends Li-Stephens to trios). Grade: tractable-with-information. Note the clause shape: V2 is not an inversion problem in the OWF sense at all (any-preimage tasks never include the parents in the output constraint), so it cannot carry C2 either way.

### [C2] V3 (population variant): the only plausibly hard face, and it is a different map

The ARG-inference problem (given extant genomes, recover the ancestral recombination graph) is genuinely hard in the known sense:

- Finding a perfect phylogenetic network with the minimum number of recombination events is NP-hard (Wang et al., J. Theor. Biol. 2001), NP- and APX-hard in the corrected statement (Bordewich, Charlesworth and Semple, 2007).
- The exact Li-Stephens likelihood is intractable and is approximated (Li and Stephens 2003, via the HMM; Viterbi paths are poly-time, Lunter 2019).
- Genome-scale ARG inference is computationally prohibitive and the methods are heuristic: Rasmussen et al. 2014; ARGinfer (Mahmoudi et al., PLoS Comp Biol 2022); Moonshine (arXiv 2025); the 2026 Frontiers review names the heavy computational burden.

Three prices, kept separate:

1. These hardness results attach to a DIFFERENT forward map (population history -> sample genomes), not to f_n's single crossing. They corroborate where the corridor's hardness lives; they do not rescue f_n.
2. The NP-hardness is worst-case over adversary-chosen instance families. C2 requires average-case hardness over the input ensemble. No average-case statement exists anywhere in the literature found. Unproven.
3. Empirical computational burden is not a complexity statement (MO-F1 held). Priced as OPEN: empirically hard, complexity-statement absent.

### [C3] the family clause: SATISFIED

The meiosis operator is the same operation at every n; {f_n} over genome lengths n meets Run 1272's fixed-operation requirement. The clause holds and was never the break.

### The distribution face

The ensemble is named: (P1,P2) iid from the population's genome distribution, r from the meiosis distribution. The audit's refusal holds ON that ensemble: g(c) is in the domain for every c the ensemble can emit, so no reweighting of the ensemble restores one-wayness while the task stays any-preimage.

### The caveats ledger

- Discharged at the candidate grade and STAYING discharged: Run 1278's caveat 1 (development's poly-time computability unestablished). The substrate swap replaces the forward map with meiosis. C1 holds. Banked as a method (Fig 4 :23: a method that can be reapplied).
- FALSIFIED: the DNA OWF example's "inverse expensive" face at this substrate. The inverse is cheap: any preimage, O(n), by the right inverse.
- RESOLVED THE WRONG WAY: the "hardness face unproven" caveat. Not merely unproven: refuted by construction at the candidate grade. The reach falls for anything composed on f_n's one-wayness (Fig 6 :42-43); nothing is deleted.
- UNTOUCHED: the fitness face. The environment's check is separate from the forward map; the corridor's find/check shape stands and this refusal does not touch it.

## Falsifier outcomes

- **MO-F1: FIRED** on the pre-registration's own V1 row. The exponential search-space figure was hardness claimed from the biology's search space; the specified task admits a constructive preimage.
- **MO-F2: RESPECTED.** Per-variant rows throughout; nothing averaged.
- **MO-F3: FIRED AND CONFIRMED.** The tractable face was worse than the pre-registered danger: not V2's linkage-tractability but V1 itself trivially invertible. Named, priced, not buried (A8).

## THE ADJUDICATION

**Branch (b) fired: the candidate is REFUSED AT C2.**

Status: refused at C2, with (i) the C1 substrate-swap discharge banked as a reapplicable method, (ii) the V3 face surviving the audit as the only plausibly hard face and priced open, (iii) the refusal's ground being the construction plus the definition, both checkable by any reader (Fig 10 :65-66: provenance shows the ruling was reached legitimately; the construction shows it was right).

The priced remainder (the open bill): an average-case hardness statement for ARG inference under the coalescent prior: "for samples drawn from the coalescent-with-recombination ensemble, no poly-time algorithm recovers the ancestral recombination graph with probability epsilon." The literature holds the worst-case cousin (minimum recombination NP-hard) and the empirical burden, and holds NO average-case bill. That bill is unwritten anywhere found.

**Next move (one well-formed question for the next loop):** Does the population-scale map H: (population history) -> (sample genomes), whose inversion is ARG inference, satisfy C1 by construction, and does it evade the right-inverse construction that refused f_n? A different map, a different room (Fig 7 :36); the next room must differ from the last, and it does.

## No-claim discipline (paramount)

No P=NP and no P!=NP claim appears anywhere in this bank. Every NP-hardness statement is the literature's worst-case result, reused verbatim with its citation. The refusal is by construction against the definition's clauses, not by lower bound. The candidate was and remains a candidate; the V3 face is open.

## The figure census (all fifteen, applied or silent)

| figure | line (verbatim) | application here |
|---|---|---|
| Fig 1 | :22 "Aggregating across slots is how a live signal disappears into an average." | variants priced per-variant; no averaged row exists |
| Fig 1 | :25-26 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | the pre-registration's exponential search-space figure was frame-internal; the right inverse is the external check |
| Fig 2 | :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks." | the OWF definition C1-C3 is the anchor; it did not move to accommodate the candidate |
| Fig 2 | :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | the trio-phasing sources share one Mendelian pool; counted once, corroborated from the separate parentage pool |
| Fig 3 | :19 "Optimising a link that already works cannot rescue one that does not." | C1 verified (works); C2 broken; no polish of the family face rescues it |
| Fig 3 | :22-23 "A reading taken below the break is not a weak reading. It is a reading of nothing." | the audit stopped at the break; no reading banks on presumed one-wayness |
| Fig 4 | :23 "upward: a method that can be reapplied. Never the recording of a particular success." | the substrate-swap C1 discharge is a reapplicable method; banked as such |
| Fig 4 | :28-29 "So take the round trip and measure the gap." | the candidate-grade to formal-grade gap is measured: C1 discharged, C2 failed; no dead reckoning |
| Fig 5 | :41 "Any one of them at zero stops the mint entirely." | the clause audit is a product; C2 at zero stops the mint |
| Fig 5 | :43-44 "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before." | the refusal's bargain: stating the refusal plus the located remainder (the ARG bill) costs less than the false hardness claim |
| Fig 5 | :52-55 "refuted: a term we hold is wrong; a term is owed that says so ... What it removes is not a term but a term's standing to be composed over." | f_n's standing to be composed over as an OWF candidate is removed; nothing deleted |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | the right inverse composes from the definition's own atoms; no import needed to refuse |
| Fig 6 | :42-43 "What is recorded only grows. What is reachable is derived, and it can fall." | the reach falls: compositions presuming f_n one-way are no longer derivable |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | the next loop audits the ARG map, not another meiosis variant; it matches the surfaced residual (where is the hardness) |
| Fig 8 | :39 "So a search that finds nothing is never a proof of absence." | V3's absent lower bound is not a tractability verdict; priced open |
| Fig 8 | :40-43 "Underivable-in-principle and unreachable-at-this-budget are different facts" | V3's average-case hardness is unreachable-at-this-budget, not underivable |
| Fig 9 | :4-5 "Disagreements that do not shrink with effort ... are not one hard question but several well-formed ones. Split it rather than search." | the one question was split into three variants by pre-registration |
| Fig 9 | :44 "Only a sealed room can be searched to the end, and no frame is a sealed room." | the V3 literature search is unsealed; absence reported as absence |
| Fig 10 | :42 "A verifier that can reconstruct the claim cannot verify it." | applied inverted, exactly: the right inverse IS a reconstructer, so f_n's one-wayness claim cannot survive it |
| Fig 10 | :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that." | the ground here is the construction plus the definition, both independently checkable |
| Fig 11 | :39 "capability is a property of agent-and-habitat, never of the agent alone" | hardness priced as map-and-inverter's-given: each variant names what the inverter holds |
| Fig 11 | :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | the abstract meiosis model is a substituted habitat for real meiosis; the verdicts are about the model, named |
| Fig 12 | :46-47 "A bond is the typed relation between two operands ... A recipe that names only its ingredients has recorded half of itself." | the mask IS the bond of this candidate; the refusal turns on the mask distribution's structure, not the ingredients |
| Fig 12 | :125-126 "A composition costs in two currencies, and they do not add." | bits: the definition and construction; actions: what would settle the V3 bill (a proof or a break); held apart |
| Fig 13 | :116-118 "Six members, and no amount of arranging produces a seventh ... the arrangements over those six do not run out." | substrate untouched; the refusal is an arrangement-level verdict over one candidate |
| Operators | :73-74 "Negation is the refusal of a claim." | the verdict is a negation, not a subtraction: nothing removed from the roster, f_n's standing refused |
| Symbols | :56-59 "How much residual remains once phi explains what it can. ... May be greater than zero." | the leftover is nonzero and priced: the ARG average-case bill |

## Unknowns, named

- The exact model boundary of the abstract meiosis mask (whether zero-length switches are legal) does not affect the verdict: the (c,c) construction survives both readings.
- Whether the corridor's formal-hardness target can be carried by a compressed-output variant of the meiosis map was not audited here (different forward map, different loop).
- The V3 average-case bill's shape is named but not filled; no proof exists in this record or in the literature searched.

## Sources

- MEC haplotype assembly NP-hard: Gusfield 2001; Cilibrasi et al. 2005; Majidian et al. 2020 (PMC7292361); GenHap arXiv:1812.07689
- Minimum recombination NP-hard: Wang et al., J Theor Biol 2001 (PMID 11339907); Bordewich, Charlesworth, Semple 2007 (ScienceDirect S0166218X06003957)
- Trio phasing: ISOGG Phasing; trioPhaser, BMC Bioinformatics 2021 (10.1186/s12859-021-04470-4); Marchini et al., AJHG 2006
- Parentage assignment: Whalen et al. 2018 (PMC6392119); Huisman 2017 (PMC6849609); Flanagan and Jones 2019
- Li-Stephens: Li and Stephens 2003; Lunter 2019 (PMC6394399); LS-HMM overviews
- ARG inference: Rasmussen et al. 2014 (PMID 24831947); Mahmoudi et al. 2022 (PLoS Comp Biol); Moonshine arXiv:2511.21124; Frontiers Bioinformatics 2026 review
