# The OWF proof through the WATSON loop

Run 1400. The question: for a fixed efficiently computable function f, what is the SHAPE a proof of "every polynomial-time algorithm fails to invert f on a random input with non-negligible probability" must take, and what is the smallest missing piece?
Mode: general. No P vs NP claim is made or implied. The kernel is the arbiter.

The Tether half was run against the figure text (watson/FIGURES_TEXT.md, citing Fig N :line); the World half against opened sources only. Each half was read separately; nothing is averaged across domains.

---

## DOMAIN CENSUS

R: arity 3 (the function, the algorithm space, the proof). Symmetry: two readings of one evidence pool are one report, never interchangeable with a proof. Scale: one claim about a space.

- **the function**: actors f / input bits / the f-table (what pays)
- **the evidence**: instances and tests / measured counts / the board
- **the algorithm space**: all poly-time algorithms / time / no nameable anchor we can hold
- **the proof**: derivation steps / description bits / the kernel
- **the record**: the lineage

Order by dependency (Fig 3): function -> evidence -> algorithm space -> proof -> record.

---

## TETHER SEARCH (primary)

### The function
Fig 6 :21 "MINT composes inside the closure and can never add an atom." Fig 12 :95-96 "Two entries with an identical ingredient set are not variants of one thing. ... the difference is carried entirely by the bond."
RULING: the function is HELD as an atom (nameable, evaluable); hardness is NOT readable from its table - it is an arrangement-level property. HELD as object, OWED as property.

### The evidence
Fig 11 :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." Fig 1 :24-27 (coverage, compression, predicates minted, credibility - "A frame cannot score itself with a quantity it also produces.") Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change."
RULING: finite-instance evidence is HELD as evidence and UNREACHABLE as proof. [triangulated: three figures]

### The algorithm space
Fig 8 :32 "Closure is idempotent. ... no search, however long, adds an atom." Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing." Fig 14 :137-141 "a reader cheap to run and universal over the space ... the two reading-virtues cannot co-occur in one property ... the universal reader cannot read the protected target". Fig 6 :27 "some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
RULING: UNREACHABLE by the class shown; OWED otherwise. Nothing is held here. [triangulated: four figures]

### The proof
Fig 8 :34-37 (Godel/Tarski/Chaitin: "A frame cannot certify its own limit.") Fig 10 :42-43 "A verifier that can reconstruct the claim cannot verify it. Soundness requires the checker to be unable to produce what it is checking." Fig 14 :154-155 "negation joins nothing, and what a unary operator costs is open." Fig 5 :42-44 (the MDL bargain).
RULING: the kernel is HELD; the derivation is OWED, constrained four ways (an import; a negation whose price is open; a zero-knowledge checker; the MDL bargain).

### The record
Fig 13 :127-130 "That record is not documentation of the term. It is the term." Fig 10 :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right."
RULING: HELD as discipline, OWED as content.

---

## WORLD SEARCH (secondary, opened sources only)

Per field: the mechanism, and whether it corroborates or conflicts.

- **Genetics/ancestry** (Kingman, J. Appl. Prob. 1982; Rohde-Olson-Chang, Nature 2004; Lewanski et al., PLOS Genetics 2023): the MRCA statement is proved by a PROCESS argument on partitions, and the ancestor's IDENTITY is unrecoverable because recombination is many-to-one and lossy. Predicts: the proof is a theorem about a process on the space of algorithms; it will be about what the lossy map fails to preserve, never the recovered witness. Corroborates structural-over-the-space and no-survey.
- **Probability** (Erdos 1947 via the method's statement): measure the space instead of enumerating. But it is existential and deliberately non-constructive - it cannot speak about a FIXED f. Resembles only for the conclusion.
- **Ramsey** (Ramsey, PLMS 1930): a for-all over colorings settled by induction on parameters. But homogeneity IS regularity - it forces agreement, and agreement is the failure mode for hardness. Conflicts if used naively; a template, not a guide.
- **Compactness** (IEP article): the schema "algorithm i fails" has every finite subset satisfiable, so compactness yields a model - but a NONSTANDARD one, whose "algorithms" include nonstandard indices. The mechanism proves the universal statement about the wrong space. The most instructive negative.
- **Diagonalization / relativization** (BGS, SIAM J. Comput. 1975; Aaronson-Wigderson quoting it): the canonical for-all-over-machines proof - and exactly the barrier-blocked one.
- **Bounded arithmetic** (Razborov-Rudich, JCSS 1997): a true universal statement can be independent of the theories whose proofs we recognize.
- **Arithmetization** (Aaronson-Wigderson, ACM TOCT 2009): the one non-enumerative universal technique - and algebrization blocks it.
- **Complexity / meta-complexity** (Impagliazzo, SCT'95; HILL, SIAM J. Comput. 1999; GGM, J. ACM 1986; Levin, Combinatorica 1987; Liu-Pass, FOCS 2020; Hirahara, ECCC TR23-037 / STOC 2023): the five worlds partition the hypothesis space (proved by oracles - hence any proof must be non-relativizing). HILL/GGM restructure "any OWF" - they move one universal statement to another. Liu-Pass: OWF exists iff K^t is mildly hard-on-average - a statement ABOUT the space of programs, internal to the statement. Hirahara: a characterization by worst-case NP-hardness. This is the only mechanism in the search that is NOT obviously barrier-blocked.

Not opened, named plainly: Erdos 1947, Kingman's body, Rohde et al. full text, the Ramsey scan, BGS 1975, Levin 1987.

---

## TRIANGULATION

- **Structural over the space**: corroborated everywhere with a real mechanism (coalescent, Ramsey, compactness, diagonalization, arithmetization, five worlds). TRIANGULATED between the halves.
- **No survey of individual algorithms**: corroborated by genetics (lossy ancestry), probability (non-constructive), RR97 (a proof's property must be recognizable - a trace).
- **The known mechanisms are the blocked ones**: relativization, natural proofs, algebrization, bounded-arithmetic independence - three fields saying it three ways. The honest exception: meta-complexity is SILENT, not corroborating.
- **The conflict, not averaged**: Ramsey forces agreement; hardness forbids it. Kept as a conflict - it marks Ramsey as the wrong frame for the hardness direction.
- **The sign difference, not averaged**: the coalescent proves EXISTENCE (an ancestor exists); the OWF needs HARDNESS. The method transfers; the sign does not.

---

## THE LEGO LIST (recursively narrowed)

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | f as a fixed computable atom | HELD | Fig 6 :21 |
| L2 | the inversion predicate (a comparison) | HELD as vocabulary | Fig 12 (the operators) |
| L3 | hardness as an arrangement-property not readable from f | OWED | Fig 12 :95-96 |
| L4 | the universal negative over algorithms | OWED (a negation - its cost is open) | Fig 14 :154-155 |
| L5 | one argument cheap to run AND universal over the space | UNREACHABLE by the class shown; the complete statement OPEN | Fig 14 :137-141 |
| L6 | exhaustive search of the algorithm space | UNREACHABLE at budget; never a proof | Fig 8 :32; Fig 9 :44 |
| L7 | finite-instance / board evidence | HELD as evidence; UNREACHABLE as proof | Fig 11 :70; Fig 1 :24-27 |
| L8 | the import: a witness from a frame whose closure differs | OWED (the only mover) | Fig 6 :23; Fig 9 :19 |
| L9 | self-certification from inside | UNREACHABLE in principle | Fig 8 :34-37 |
| L10 | the checker (kernel), unable to produce what it checks | HELD as kernel; a constraint on the derivation | Fig 10 :42-43 |
| L11 | the MDL bargain | HELD as rule; OWED as instance | Fig 5 :42-44 |
| L12 | the relativization independence of the argument | OWED | Fig 8 (the analogue named) |
| L13 | underivable-in-principle vs unreachable-at-budget | OWED (undecided) | Fig 8 :40-43 |
| L14 | the lineage of the proof | HELD as discipline; OWED as content | Fig 13 :127-130 |

**One sentence:** a valid proof must be a universal negative over the algorithm space (L4), which cannot come from search (L6) or evidence (L7), cannot be certified from inside (L9), so it must be an imported witness (L8) checked by a verifier that cannot produce the hardness atom (L10), priced as a negation (L4), passing the MDL bargain (L11), and recorded as lineage (L14) - with L5 and L13 the load-bearing unfilled pieces.

---

## STEP 7: OUTWARD

- SEARCHED: in here and unfound? The figures were searched; the proof was not found. But Fig 8 :39 "a search that finds nothing is never a proof of absence" - not a verdict.
- INWARD: Fig 6 :29 warns inward "Fails by refining forever on an axis that cannot carry it".
- OUTWARD: **applies.** Fig 6 :23 "The bound moves only on contact with a frame whose closure differs." Fig 9 :19 (the witness is imported).

**The outward candidate the World half names**: meta-complexity - the frame whose closure already contains "hardness of the program space" as an internal statement (Liu-Pass: OWF iff K^t mildly hard-on-average; Hirahara: worst-case NP-hardness characterizations). It is the only field the search found that is silent rather than corroborating the barrier verdict, i.e. the only place the import could come from without being immediately blocked. That is a prediction, not a result: no one has closed it.

---

## VERDICT (from the figures)

The proof's shape is forced to: an imported, structural, negation-priced argument about the space of algorithms, checked by a non-producing verifier, with its lineage kept - and the two pieces that decide whether it can ever exist (L5's complete statement, L13's classification) are open.

- Cost if wrong: the effort of assembling a chain whose root import does not exist.
- Undoable: yes - every leg is priced and separable; nothing is banked as proved.
- Reversed by: an exhibited hard function (then L3/L4 fill by witness), or a completion of the complementarity statement (L5), or a classification showing the question is underivable-in-principle (L13) - each reverses the current reading.

---

## THE GAPS (kept as gaps)

1. The figures never name OWF, average-case hardness or polynomial time directly - the bridge from "poly-time algorithm" to Fig 14's "reader cheap to run and universal" is the reader's inference.
2. Underivable vs unreachable is not decided for this question.
3. The price of negation is explicitly open in the figures.
4. Relativization is named in the figures only as an analogue.
5. No hard function is exhibited anywhere.

## SOURCES

Figures: watson/FIGURES_TEXT.md (Fig N :line). World: Kingman (J. Appl. Prob. 1982), Rohde-Olson-Chang (Nature 431, 2004), Lewanski-Grundler-Bradburd (PLOS Genetics, 2023, arXiv:2310.12070), Erdos (Bull. AMS 53, 1947), Ramsey (PLMS s2-30, 1930), the IEP compactness article, Baker-Gill-Solovay (SIAM J. Comput. 1975), Razborov-Rudich (JCSS 1997), Aaronson-Wigderson (ACM TOCT 2009), Impagliazzo (SCT'95), HILL (SIAM J. Comput. 1999), GGM (J. ACM 1986), Levin (Combinatorica 1987), Liu-Pass (FOCS 2020), Hirahara (ECCC TR23-037 / STOC 2023).

---

# APPENDIX: the Ouroboros / Tether repo audit (Run 1401)

Ouroboros audited at all 9 branches (v2 is the documentation superset; 0 unique .md elsewhere), Tether at its 4 branches. **Neither repo contains a hardness proof or an OWF construction.** What transfers:

**The most promising item (Tether): `docs/01-FOUNDATIONS/07-PHILOSOPHY.md` §16.7 with Fig 10 :70** - the branching/non-invertibility requirement: *"one-to-many going forward and non-invertible going back. Variation supplies the first; loss supplies the second"*, *"A bijection has neither"*, plus the epistemic clause *"You cannot inspect a transform for non-invertibility from inside the system running it… But you can look for branches."*
Read honestly: branching WITNESSES non-injectivity from outside - it is necessary for one-wayness and NOT sufficient (a many-to-one map can be trivially invertible; hardness is about cost, not just loss). It is the right *external* witness shape though: the inverter cannot prove its own failure, but an outside observer can see the branching.

**The runner-up:** the reification asymmetry (PHILOSOPHY :1103-1106) - process→data is cheap, description→process needs the original machine. The most literally OWF-shaped mechanism in the corpus, stated as an analogy rather than a requirement.

**The counter-position (Ouroboros), kept as a conflict:** `two-streams.md:657-714` - P and NP as *"dynamic categories"*, P vs NP as a *"historical and evolutionary variable"*, and *"The 'solution' to P vs NP would therefore be an evolutionary event, not a mathematical proof."* This directly challenges the static-proof premise. It is a frame-level claim with no theorem behind it - but it is the strongest statement in either repo against the shape the figures force, and it should not be ignored.

**The framework's own admission (Tether, PHILOSOPHY :1004-1010, :816):** *"a theory whose strongest results all land in the region every field has conquered is a theory of the easy half"*; region ③ Generation *"Nearly empty."* Hardness/generation is precisely where the framework has not delivered.

**Cautions banked:** MDL-style arguments need the code specified and a margin (:1710-1718); Ouroboros's *"Impossibility Theorem"* and its O(log n) resonance claim are asserted, not proved - not imported; Ouroboros's prestige-vs-action non-convertibility is a structural motif (two currencies kept from collapsing), not a hardness argument.

**Lego addendum:** L15 - the branching witness (non-invertibility observable externally, hardness not) - HELD as a requirement shape, governed by Fig 10 :70 and Fig 12's two currencies.

---

# APPENDIX 2: the second world pass (Run 1402) - the "more perfect" example

Searched at the user's direction. Three findings, kept separate:

1. **Bell/CHSH is machine-checked.** An Isabelle/HOL formalization of the CHSH inequality and Tsirelson's upper bound exists (McKague-style, arXiv:2306.12535, 2023): the local-hidden-variable assumption gives `|CHSH| <= 2`; the quantum bound is `2 sqrt 2`, derived from `C^2 = 4 - [A,A'] (x) [B,B']` and `||C^2|| <= 8`. The template [class / algebraic invariant / violator / contact] has a CHECKED INSTANCE - which makes a Lean toy port of it a concrete next piece rather than an analogy.
2. **The population-math proofs are real.** Chang 1999 (Adv. Appl. Prob. 31, 1002-1026): the two-parent Wright-Fisher model; `T_n / lg n -> 1` in probability [the MRCA], and `U_n / ((1+zeta) lg n) -> 1` with `zeta = -1/lg(gamma) ~ 0.7698` [the IA point], proved in stages via a Poisson Galton-Watson approximation - a universal statement about ALL present-day individuals, proved by process. Rohde-Olson-Chang 2004 (Nature 431): in structured-population models the MRCA lived a few thousand years ago and every individual older than that is an ancestor of everyone. The strongest "for-all by process" instance in the search.
3. **MIP* = RE** (Ji-Natarajan-Vidick-Wright-Yuen, STOC 2020 / J. ACM 2021): CHSH as a self-test; the entangled value `1/2 + 1/(2 sqrt 2) > 3/4`; `MIP* = RE`; Tsirelson's problem answered negatively. The sign is REVERSED from an OWF: entanglement makes provers more powerful, not less.

The honest reading: the arrangement located the analogues [the user's point - the library was held, the search was the arrangement]; none is an OWF proof; the Bell port is the next checkable piece; Chang's theorem is the model of a universal-by-process proof; MIP* = RE is the strongest entanglement-is-power theorem, kept as the counter-sign.
