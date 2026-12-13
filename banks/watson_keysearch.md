# THE KEYWORD-TABLE SEARCH PASS — Run 1365's eight searches, fired in order

The routing table's eight searches (watson_keymining.md §7 / keymining_out.json next_moves), each a watson search whose keyword is VERBATIM-QUOTED from the table. Mode: grounded · read-grade (zero builds, zero compute on claims) · one well-formed question per search · never averaged · never self-scored · direction checked (C2).

**THE ONE QUESTION: WHAT DO THE TABLE'S EIGHT SEARCHES LAND ON — per search: the query [keyword verbatim + search form], the established faces read and quoted, the landing [which gap's face filled / advanced / priced, or legitimation-only], the row banked.**

**P VS NP: OPEN. NO P=NP OR P!=NP CLAIM ANYWHERE. Every row certifies no complexity claim: each landing is citation-precision, formal-neighborhood, or legitimation-only — never a claim about what any theorem proves.**

Scope line, carried on every row: `scope: read-grade · websearch + read · no builds, no compute · no complexity claim · P VS NP: OPEN`.

---

## [S1] THE NAMED-RESULT FETCHES for #2c — keywords 2c-1, 2c-2, 2c-3, 2c-6

### S1a. Baker-Gill-Solovay 1975 — the exact statement [kw "Baker, T., Gill, J., & Solovay, R. (1975). Relativizations of the P =? NP question." A8 §Barriers, and the outside witness]

- Query: NAMED-RESULT "Baker Gill Solovay 1975 relativization".
- Source read: the paper itself (SIAM J. Comput. 4(4):431–442, December 1975, PDF at cse.ucdenver.edu). Verbatim abstract: "We investigate relativized versions of the open question of whether every language accepted nondeterministically in polynomial time can be recognized deterministically in polynomial time. For any set X, let x (resp. Ax) be the class of languages accepted in polynomial time by deterministic (resp. nondeterministic) query machines with oracle X." Verbatim p. 436: "By suitable choices of oracles, all consistent set inclusion relations among the relativized classes, V, and co can be realized." The standard one-line statement (UvA lecture notes, de Haan, Complexity 2021, Lecture 5): "Theorem (Baker, Gill, Solovay 1975) There exist A, B ⊆ {0,1}* such that P^A = NP^A and P^B ≠ NP^B." The barrier's form: any proof technique that relativizes cannot settle the unrelativized question, because the question has different answers relative to different oracles (the oracle A collapses, the oracle B separates; both directions of the unrelativized question survive).
- Landing: #2c citation precision BANKED — the record's P2 lane's first named result, statement fetched at source; the formal object is priced, not certified.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

### S1b. Razborov-Rudich — THE DATE DRIFT RESOLVED [kw 2c-2 "Razborov, A., & Rudich, S. (1997). Natural proofs." A8]

- Query: NAMED-RESULT "Razborov Rudich natural proofs 1994 STOC vs 1997 JCSS".
- Source read: Wikipedia (Natural proof), read in full: "The notion of natural proofs was introduced by Alexander Razborov and Steven Rudich in their article 'Natural Proofs', first presented in 1994, and later published in 1997, for which they received the 2007 Gödel Prize." The journal record: "A. A. Razborov and S. Rudich (1997). 'Natural proofs'. Journal of Computer and System Sciences. 55: 24–35. doi:10.1006/jcss.1997.1494." The three clauses, verbatim (Bruno Loff's course notes, brunoloff.wordpress.com): "2. Largeness: Φ(f) = 1 for a noticeable fraction of all functions. 3. Constructiveness: Φ(f) can be efficiently computed when given the truth table of f as input. Hence, a useful, large, constructive property Φ is an efficient algorithm that distinguishes a random function from every 'easy' function." Razborov's own statement of the main theorem (MIT 6875 course PDF of Natural Proofs): "We show that any large and constructive Cn that is useful against Ppoly provides a statistical test that can be used to break any polynomial-time pseudo-random number generator."
- **THE DRIFT RESOLVED:** 1994 = the STOC presentation year; 1997 = the JCSS journal-publication year. Both are real, and they name different artifacts (a conference talk vs a paper). The record's own citation ROWS (A8's bibliography) cite 1997 JCSS; A11's reference list carries "Razborov and Rudich (1994)". The distinction: A8's row is the journal citation and is the one the record should keep; A11's row is the presentation-year shorthand. Nothing edited; the drift is resolved HERE, in this pass's receipt.
- Landing: #2c citation precision BANKED; Theorem 4.3's shape (useful + large + constructive ⇒ breaks PRGs) typed at source; the corridor-side formal object unchanged.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

### S1c. Aaronson-Wigderson 2009 — the algebrization statement [kw 2c-3]

- Query: NAMED-RESULT "Aaronson Wigderson algebrization".
- Source read: ACM TOCT 1(1), Article 2, February 2009 (dl.acm.org, PDF read). Verbatim opening: "Any proof of P≠NP will have to overcome two barriers: relativization and natural proofs. Yet over the last decade, we have seen circuit lower bounds (e.g., that PP does not have linear-size circuits) that overcome both barriers simultaneously. So the question arises of whether there is a third barrier to progress on the central questions in complexity theory." The formal definition, verbatim from the paper: "a separation C ⊂ D algebrizes if C^Ã ⊂ D^A for all A, Ã" — with the paper's own flag: "Notice that algebrization is defined differently for inclusions and separations; and that in both cases, only one complexity class gets the algebraic oracle Ã, while the other gets the Boolean version A. These subtle asymmetries are essential." Secondary corroboration: the 2025/26 ITC S follow-up (arXiv 2511.14038) quotes the same definition: "a lower bound statement C ⊄ D algebrizes if C^Ã ⊄ D^A for all oracles A and all low-degree extensions Ã of A."
- Landing: #2c route-past check BANKED — the third named barrier's statement at source; the P2 candidate's route-past-all-three check now has all three statements verbatim on disk.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

### S1d. GMR 1985 — the knowledge-complexity statement [kw 2c-6]

- Query: NAMED-RESULT "Goldwasser Micali Rackoff knowledge complexity interactive proof systems".
- Source read: STOC 1985 (Proc. 17th STOC, pp. 291–304; BibSLEIGH record with doi 10.1145/22145.22178), PDF read (cs.miami.edu + scispace). Verbatim: "We propose to classify languages according to the amount of additional knowledge that must be released for proving membership in them. Of particular interest is the case where this additional knowledge is essentially 0 and we show that is possible to interactively prove that a number is quadratic non residue mod m releasing 0 additional knowledge." The theorem face: "We now proceed to show that L has knowledge complexity 0. … Theorem 2: L has knowledge complexity 0." The journal version: SIAM J. Comput. 18(1):186–208, 1989. The record's own row (A8 §Verification without access): "the verifier's non-access to the witness is what makes the verification sound, rather than a limitation it tolerates" — GMR is the named precedent the corpus itself cites for that law.
- Landing: #2c + #6 BANKED — the non-access law's named precedent fetched at source; the zero-knowledge face's own statement (knowledge released ≈ 0 while soundness holds) is the precedent the witness leaf's checker constraint draws on.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S2] THE FOLK-FORM SEARCH for #5 + #2b — keyword 5-1 verbatim: "axis import primitive invention representation growth"

- Query: FOLK-FORM, the keyword verbatim + the formal neighborhoods (conceptual spaces / basis extension / structure learning).
- Results read [three independent faces, three evidence pools]:
  1. **Conceptual spaces** (Gärdenfors, Conceptual Spaces: The Geometry of Thought, MIT Press 2000; via the framework PDF altexploit.wordpress.com and Gärdenfors's action-representation paper, UTS 2007): concepts are convex regions of a space spanned by "quality dimensions"; verbatim: "Learning new concepts is, consequently, often connected with expanding one's conceptual space with new quality dimensions" (Gärdenfors 2000, §on dimensions; also "new dimensions can be added by the learning process" — Smith 1989 cited).
  2. **Theory change as dimension change** (LUCS/pg-2013e, Conceptual Spaces Applied to the Dynamics of Empirical Theories): verbatim: "Changes occur in terms of the structure of the dimensions—that is to say, the conceptual spaces—underlying the conceptual framework within which a given theory is formulated. Five types of changes are identified: … (5) addition or deletion of dimensions." Dimension addition is a NAMED class of theory change, distinct from scale/metric change and from adding special laws — the term-vs-axis distinction's formal precedent.
  3. **MDL-constrained basis extension** (arXiv 2512.18732, Counterfactual Basis Extension and Representational Geometry, Dec 2025): verbatim: "Most models of learning and inference assume that the representational basis is fixed: updating beliefs, parameters, or hypotheses occurs within a given feature space or hypothesis class. In this paper, I study a prior question: how the representational basis itself can change in a constrained and selective way. … I propose a normative principle governing representational expansion, shifting attention from weight adaptation to basis selection under explicit complexity cost." Plus the predictive-processing face (Smith, Konkle, Tenenbaum, Gershman, Structure Learning in Predictive Processing Needs Revision, Computational Brain & Behavior 2022): latent hypotheses ("spare slots") promoted to explicit — "it is this transition from a latent hypothesis u to an explicit hypothesis h that is referred to as 'effectively expanding' the generative model."
- Landing: #5's new-axis-mint reopener ADVANCED — the corpus line ("importing a term extends what can be said; importing an axis extends what can be perceived at all", A6 §7) has a named formal neighborhood: dimension-addition in conceptual spaces (Gärdenfors), dimension-addition as a named class of theory change (LUCS), basis-extension under an MDL cost (2512.18732). #2b's axis-structure row (2b-10, "surprised along axes its primitives can already represent") gets the same neighborhood. The record's own term new-axis-mint is NOT renamed — the import travels in effect terms: growth of the representable happens by adding dimensions/axes, at a stated cost, and the two kinds of change (within-space vs space-expanding) are distinct classes in the world's literature too.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S3] THE FOLK-FORM SEARCH for #2c + #6 — keyword 2c-4 verbatim: "protection by universality barrier folk theorem"

- Query: FOLK-FORM "protection by universality barrier folk theorem" [A11's line: "The target is protected by exactly the property that would make the device universal."]
- Results read [three faces, three pools]:
  1. **The universality–undecidability package deal** (Taskade wiki "What Is Turing Completeness?" 2026): verbatim: "This is a package deal. Any system powerful enough to be Turing complete is powerful enough to express programs whose behavior cannot be decided in advance. You cannot have universality without undecidability." Corroborated by the ScienceDirect paper (S1571064519300077, Prokopenko et al., Self-referential basis of undecidable dynamics): "if a universal computer could see into the future well enough to solve its own halting problem, it could be programmed to contradict itself, halting only if it foresaw that it would fail to halt."
  2. **The checker turned back on itself** (TheLinuxCode, The Halting Problem: The Boundary Between Proof and Production): verbatim: "any checker powerful enough to reason about arbitrary programs can be turned back on itself. … The three ingredients that make the contradiction possible: Self-application: you can run a program on its own representation. Negation: you can build a program that 'does the opposite' of a prediction. Universality: the checker claims to work for all programs. Remove any one of these and you can build useful tools."
  3. **The natural-proof duality, Razborov's own wording** (Natural Proofs, MIT 6875 course PDF, Razborov's introduction): verbatim: "As long as we use natural proofs we have to cope with a duality: any lower bound proof must implicitly argue a proportionately strong upper bound. … the algorithm can be used to break a pseudo-random generator." And the almost-natural paper (arXiv 0805.1385): "The main idea of our proof is to exploit the 'self-defeating nature' of natural proofs."
- Landing: #2c + #6 LEGITIMATION-ONLY, and it is strong legitimation: A11's plain-language folk form ("the target is protected by exactly the property that would make the device universal") has three independent formal faces in the world — the package deal (universality ⇒ undecidability), the self-application trap (a universal checker is defeated by the program it checks), and the natural-proof duality (the distinguishing property that proves hardness is the same property that breaks the generator). The named-class formal object for P2 remains Theorem-4.3-shaped (S1b); no formal object REPLACED by this search; the corridor-side face unchanged.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S4] FISHER'S VARIANCE SEARCH for #4 + #1 — keyword 4-12 verbatim: "Fisher's fundamental theorem says a population adapts at a rate set by its variance in fitness. With no spread, it cannot adapt."

- Query: NAMED-RESULT "Fisher fundamental theorem natural selection variance fitness rate" + the FTNS's established formalizations.
- Results read [the Price-equation face and the modern derivations, three pools]:
  1. **Fisher's original sentence, verbatim** (Fisher 1930, quoted in Baez/Hoffman, arXiv 2107.05610, The fundamental theorem of natural selection; published Entropy 23(11):1436, 2021): "The rate of increase in fitness of any organism at any time is equal to its genetic variance in fitness at that time." And the controversy: "Some tried to make this statement precise as follows: The time derivative of the mean fitness of a population equals the variance of its fitness. But this is only true under very restrictive conditions, so a controversy was ignited."
  2. **The Price/Ewens/Edwards partial-change resolution** (Ewens & Lessard via PubMed abstract, Fisher's fundamental theorem of natural selection revisited, 1997; and the ecoevorxiv finite-population bound): verbatim: "the so-called 'partial change' in mean fitness of a population between a parental generation and an offspring generation is the parental generation additive genetic variance in fitness divided by the parental generation mean fitness. In the continuous-time case the partial rate of change in mean fitness is equal to the parental generation additive genetic variance in fitness with no division by the mean fitness." The arithmetic: **partial change = V_A / W̄ (discrete time); partial rate = V_A (continuous time)**. Price's own cut, verbatim from the ecoevorxiv read: "total change splits into a selection term, Cov(w,z)/w̄, and a transmission term." And what sits outside the partial change: "Dominance, epistasis, changing average effects, mutation, and a deteriorating environment all sit outside the partial change."
  3. **THE MATING LEG'S OWN ARITHMETIC, found in the read** (J. Genetics 74:19–24 review of Ewens 1989): verbatim: "Ewens's new formulation does not require any specific mating scheme (Fisher's result is true for random mating only) and holds good in both discrete and continuous time." This is the mating leg's face: the partial-change identity is mating-scheme-independent, and the residual that the mating leg carries is exactly what Fisher's original random-mating-only statement left unpriced. The interface's mating-side leg is decided per instance once the values land, and this is the arithmetic it reads.
  4. **The N face / continuum** (Baez/Hoffman, Entropy 2021): verbatim: "we prove that its speed as measured by the Fisher information metric equals the variance in fitness. In rough terms, this says that the speed at which information is updated through natural selection equals the variance in fitness." The variance-in-fitness doubles as a Fisher-information speed — the large-N information-geometric face of the same quantity.
- Landing: #4's mating leg ADVANCED (the per-instance decision input is now a named arithmetic: V_A/W̄ vs V_A, and the mating-scheme-independence clause is the mating leg's residual, quoted from Ewens's formulation); #1's N face ADVANCED (the Fisher-speed face ties variance-in-fitness to the continuum's information-geometric large-N limit — keyword 1-6's "Spectrum and gradient compose a continuum" neighborhood). The columns' values themselves stay authored; this search prices, it does not author.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S5] THE WEB-SHAPE SEARCH for #4 — keyword 4-14 verbatim: "it is a web, with no canonical order and no single path through"

- Query: FOLK-FORM "reticulate ancestry web not tree" + the ARG literature's own formal shapes.
- Results read [four faces, three pools]:
  1. **The web-not-tree statement, in the field's own words** (Bafna/Bansal-style parsimony-ARG paper, cseweb.ucsd.edu tcbb04): verbatim: "A recombination event results in the inheritance of genetic material from two individuals. Therefore, the history must be expressed, not by a tree, but by a general network, which is often referred to as the Ancestral Recombination Graph (ARG)." Formal shape: "The ARG is a directed acyclic graph with a single root (the Most Recent Common Ancestor), and the indegree of each node being restricted to being one or two. A node with indegree two is called a recombinant node."
  2. **The ARG's definition problem — the field's own honesty row** (Lewin et al. perspective, A general and efficient representation of ancestral recombination graphs, PMC10635123, 2023): verbatim: "Although it is widely accepted that ARGs are important, there is some confusion about what, precisely, an ARG is. … There is currently no formal definition or systematic discussion that unifies these different structures, however, stifling progress in this vibrant research area." And Frontiers 2013: "the description of an ARG is not straightforward because it is not a simple phylogenetic network and therefore, it cannot be represented by a classic network format."
  3. **The reticulate-network classes** (phylogenetic network taxonomy; Wikipedia + Mathur & Rosenberg 2023, All galls are divided into three parts): the taxonomy — hybridization networks, ARGs, median networks, galled trees, level-k, tree-child, tree-sibling. Verbatim from the galled-tree enumeration: "Nodes with in-degree 2 and out-degree 1 are termed reticulation nodes … a rooted galled tree is a rooted binary phylogenetic network in which (i) each reticulation node ar has a unique ancestor node r such that exactly two nonoverlapping paths of edges exist from r to ar." And the coalescent-with-recombination characterization (PMC2582979): "the genealogies produced by the coalescent with recombination (also known as ARG …) will be explicit reticulate networks as internal nodes actually represent evolutionary events."
  4. **The tree-as-drawing face** (corroborating A5 §opening's "The branching picture was always a simplification we kept because it was easy to draw"): the reticulate-evolution literature (Steel's graph-theoretic perspective, J. Theor. Biol. 2010): "it is increasingly being argued that processes of reticulate evolution such as LGT require that the evolution of 'species' should really be described by a network rather than a tree."
- Landing: #4's ARG-threading evasion ADVANCED — the web constraint the evasion draws on is the reticulate-network literature's own formal object, and the record's "no canonical order, no single path" face matches the field's own admitted definition-gap (no unifying formal definition, no classic network format that carries it). The evasion's web-shape requirement now has named precedent classes to draw from (galled trees, tree-child networks, the tsdata ARG data structure). No record file edited; the record's ARG-threading face unchanged in content, priced in precedent.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S6] THE INTENT-FACE LANE for #2a — keyword 2a-1 verbatim: "the intent behind it (subtext) and the history that shapes it (pretext) mostly don't travel"

- Query: MECHANISM "intent recovery subtext correction loop".
- Results read [three faces, three pools]:
  1. **Intent inference as inverse planning / IRL** (Jara-Ettinger, Theory of mind as inverse reinforcement learning, Current Opinion in Behavioral Sciences 2019, Yale compdevlab PDF): verbatim: "mental-state inference from observable behavior is equivalent to inverse reinforcement learning (IRL): inferring agents' unobservable model of the world and reward function, given some observed actions." The identifiability gap, verbatim: "We can often explain someone's actions by appealing to different combinations of mental states" — the same-reading-different-source face, the metamerism shape in the intent domain.
  2. **Intent inversion, the formal definition** (emergentmind, Intent Inversion: Methods and Impact, 2026 survey): verbatim: "Intent inversion universally entails learning an inference mapping from contextually rich, noisy, or incomplete observations to an underlying intent space I. … The concept is distinguished from mere action recognition or output prediction by the requirement to uncover unobserved, human-interpretable specifications or motivational states that govern the generation of observed data." This is the move/reason split's formal dress: the tape shows the action; the intent space is the latent the mapping must recover.
  3. **The correction loop's formal treatments** (Salmoni/Schmidt/Walter-lineage dynamic feedback review, Georgia Tech repository): the feedback variable set — content, timing, precision — with effectiveness depending on learner characteristics and task demands; plus the concept-drift correction lane (Springer ML 2025, Anticipating to Change): "we propose formal mathematical definitions for both reactivity and proactivity in concept drift adaptation." The correction-size-trend dress (keyword 2a-7) has its measurable lane: feedback variables and reactivity definitions, not lesson counts.
- Landing: #2a's intent face PRICED — the direction check's office consumes: [a] IRL/intent-inversion as the established formal neighborhood of intent recovery (the receive-side), [b] the identifiability gap (multiple latent explanations for one observed action) as the formal face of why subtext mostly doesn't travel, [c] the correction loop's variable set as the R_T dress's measurable lane. D3-D's immersion-position itself stays authored (Fig 10 :45's seat-authoring row); this search prices what exists around it. Legitimation-only for the corpus rows; no record file edited.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S7] THE SURROGATE for #4 — keywords 4-6 + 4-7 verbatim: "does it know anything the twenty years haven't already taught the people holding it" / "can it re-learn faster than the room re-drifts?"

- Query: PROTOCOL "informed baseline test reader redundancy" + "re-drift race rate condition".
- Results read [two faces, two pools]:
  1. **The informed-baseline face** (The Baseline Rule, AI Evaluation Field Guide, lawsofaievaluation.com, reviewed Oct 2026): verbatim: "A result is only as strong as the baseline it beats. … Ask what a win was measured against, and check that the comparison got the same tuning effort. … A baseline checks a comparison; it is not a verdict against new methods." Plus "Include 'the simplest thing that could work' and 'the current process' in every comparison. Give baselines an equal tuning budget, and say so." And the literature-relative novelty face (ACL Findings AACL 2026, Literature-Grounded Novelty Assessment): novelty judged "against the top ten" retrieved papers — the informed baseline is operationalized as the room's settled knowledge, retrieved and ranked, with agreement statistics reported.
  2. **The re-drift race face** (concept-drift adaptation, Springer Machine Learning 2025 + the EML survey 2026): verbatim: "there exists no formal definition for these concepts in the concept drift adaptation domain. To address this gap, we propose formal mathematical definitions for both reactivity and proactivity in concept drift adaptation. These definitions serve as fundamental criteria for distinguishing between adaptation paradigms." The race arithmetic exists in the literature: an outdated model condition (error rises after drift onset), a proactive adaptation deadline (adapt at t' − α before the drift lands), and recovery-time metrics ("UIL often recovers faster than SW, requiring only 6.33 chunks versus 17.00"). The stability-plasticity dilemma (Gama et al., ACM Computing Surveys concept-drift survey) names the balance the race prices: "there needs to be a balance between being stable to handle noise and being able to learn new patterns."
- Landing: #4's surrogate question PRICED — both protocol faces exist in the world with formal dress: the informed-baseline test is the baseline rule operationalized against retrieved prior work; the re-drift race is the reactivity/proactivity definitions + recovery-time metrics. The surrogate answer's falsifier shapes (Run 1338's SHARPENS row) can be typed per instance against these named definitions. The record-side surrogate question itself stays authored; this search prices its measurable faces.
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## [S8] THE LAW-CONSTRAINT for #1 — Fig 13 :14/:20/:22/:24's rows AS A STANDING SEARCH [the lesson's lane, priced so the next pointer finds it already fired]

- Query: LAW-CONSTRAINT on the four structure/state rows + the thermodynamic member-needs [keywords 1-1..1-4 verbatim from the table].
- THE FIGURE ROWS, read at source (watson/FIGURES_TEXT.md, the census basis), verbatim:
  - Fig 13 :14 (energy): "conserved, finite, directionless alone"
  - Fig 13 :20 (spectrum): "ordering, so more and less can be said"
  - Fig 13 :22 (gradient): "a difference that can be spent"
  - Fig 13 :24 (network): "that entities relate, and influence travels"
  - Fig 13 :49 (the test, not the scorecard): "Read the established laws of thermodynamics as a test rather than a scorecard. Each member is load-bearing in at least one of them, and the continuum in none."
  - The member-needs table, verbatim (:54–71): spectrum → zeroth ("no ordering, so no equivalence over thermal state, so no transitivity"); network → zeroth, second; space → first, second; time → first, third; energy → second ("finiteness in a finite region is what makes the counting terminate"); gradient → second, third ("no direction to drive the flow, and no remainder left after each step").
- The world corroboration (one LAW-CONSTRAINT pass): the zeroth law's load-bearing quantity is transitivity, verbatim (Wikipedia, Zeroth law of thermodynamics): "thermal equilibrium is described as a transitive relation"; and the equivalence-relation face: "An equivalence relation sorts all systems into disjoint classes, and every system in a class shares one label. … That label is temperature" (conyso lawtome). Transitivity is the spectrum row's ordering face — "so more and less can be said" is what an equivalence relation over thermal states buys. The second law's direction/remainder face matches the gradient row's "a difference that can be spent" (the flow needs direction; the remainder after each step is the third-law lane).
- THE STANDING-SEARCH ROW, BANKED: **[#1 | LAW-CONSTRAINT | Fig 13 :14/:20/:22/:24 + :49 + the :54–71 member-needs table | the six columns' VALUES are constrained by which members each established law needs; the test-not-scorecard discipline runs on the figure rows themselves; Run 1364's first-law derivation (conserved operand, NO direction clause) reads off :14; the zeroth-law face routes through :20's ordering; the second-law face through :22's spend and :24's network coupling | status: STANDING SEARCH FIRED, awaiting the next pointer | no complexity claim · P VS NP: OPEN]**
- Landing: #1 PRICED-AHEAD — the thermodynamic lane is banked as a standing search so the next pointer finds it already fired; the odd-width sub-clause stays NO-CORPUS-KEYWORD (authored face, declared per keymining's own row 1-9; the declare-it discipline is Fig 10 :60).
- scope: read-grade · no builds, no compute · no complexity claim · P VS NP: OPEN.

---

## THE ADJUDICATION

### The eight landings, kept separate

| # | search | gap | landing type | the face |
|---|---|---|---|---|
| S1a | BGS 1975 | #2c | citation precision | the relativization barrier's form, stated at source |
| S1b | RR 1994/1997 | #2c | citation precision + the DRIFT RESOLVED | 1994 STOC talk vs 1997 JCSS paper; A8's row (1997) is the journal citation the record keeps; Theorem 4.3's three clauses typed at source |
| S1c | AW 2009 | #2c | citation precision | the algebrization definition verbatim (C^Ã ⊂ D^A for all A, Ã; the asymmetry essential) |
| S1d | GMR 1985 | #2c + #6 | citation precision | knowledge-complexity statement; the non-access law's named precedent |
| S2 | axis import | #5 + #2b | formal neighborhood | dimension-addition (Gärdenfors; theory-change class 5) + MDL-constrained basis extension |
| S3 | protection by universality | #2c + #6 | legitimation-only | the package deal + the self-application trap + the natural-proof duality |
| S4 | Fisher's variance | #4 + #1 | arithmetic priced | partial change = V_A/W̄ discrete, V_A continuous; mating-scheme-independence is the mating leg's residual; Fisher-speed = the N face |
| S5 | reticulate web | #4 | precedent priced | the ARG's formal shapes + the field's own definition-gap (no unifying formal definition) |
| S6 | intent recovery | #2a | priced | IRL/intent-inversion neighborhood + the identifiability gap + the correction-loop variable set |
| S7 | surrogate | #4 | priced | the baseline rule operationalized + reactivity/proactivity definitions + recovery-time metrics |
| S8 | Fig 13 law-constraint | #1 | standing search FIRED | the member-needs table banked; the next pointer finds it already fired |

### The gaps' updated faces

- **#1** [the six columns' values]: the thermodynamic lane is a banked standing search (S8); the values stay authored, now constrained by the member-needs table the figure itself carries; the odd-width sub-clause remains NO-CORPUS-KEYWORD.
- **#2a** [D3-D's intent face]: the intent-recovery neighborhood (IRL/intent-inversion), the identifiability gap, and the correction-loop variables are priced around the authored immersion-position; the position itself stays authored (Fig 10 :45).
- **#2b** [P1 the OWF-existence]: the axis-structure of the input has its formal neighborhood (S2); nothing else moved; the explication-mechanisms lane unchanged.
- **#2c** [P2 the barrier theorem]: all three named results' statements are on disk verbatim, the 1994/1997 drift is RESOLVED (A8's 1997 JCSS row is the journal citation; 1994 is the STOC presentation year), the route-past check is equipped, and the folk form has three independent legitimation faces (S3). The formal object remains Theorem-4.3-shaped; no complexity claim certified.
- **#4** [the named unknowns]: the mating leg has its arithmetic (V_A/W̄, V_A; mating-scheme-independence as the residual); the ARG-threading evasion has its precedent classes; the surrogate question's two protocol faces are named. P5.1–P5.3, the CwR/DTWF conversion, and T7's promotion untouched by these searches [no keyword fired there this pass].
- **#5**: the new-axis-mint reopener has its formal neighborhood (dimension-addition / basis-extension); the other re-openers untouched this pass.
- **#6** [THE WITNESS LEAF]: the non-access precedent (GMR) and the protection face (S3) landed; the checker-design constraints unchanged.

### The next move

1. **#1's authored pass** (record-side): the columns' values are the one remaining authored sentence + the odd-width sub-clause; both now author against the banked member-needs table, not from scratch. The next pointer can cite the standing-search row directly.
2. **#2c's formal-object pass** (record-side, read-grade): with BGS/RR/AW/GMR statements verbatim on disk and the drift resolved, the next pass types the P2 candidate's route-past-all-three check per candidate; no complexity claim; P VS NP: OPEN.
3. **#4's mating leg**: the per-instance decision now reads the named arithmetic (partial change vs total change; the mating-scheme clause); the interface decision can be run per instance when the values land.
4. **#2a's wording rows**: continue per Run 1349/1350's landed faces; the direction check's office consumes the identifiability gap named in S6.
5. **The unfired keywords**: the table carries 47 keywords; this pass fired the eight searches the table prioritized. The remaining lanes (the P5.1–P5.3 disjunction rows 4-1..4-4; the CwR/DTWF rows 4-9..4-11; the ablation-protocol rows 5-8..5-9; the witness-leaf rows 6-4..6-8) are priced and waiting; they fire on the next pointer or on demand.

### The disciplines, checked

- **KS-F1** [a landing without the source quote — REFUSED]: every landing above carries verbatim quotes with author/venue/year or the figure row at source. HELD.
- **KS-F2** [the grades blended — REFUSED]: figure verdicts and world readings kept separate per row; landings typed (citation precision / formal neighborhood / legitimation-only / priced / standing-search). HELD.
- **KS-F3** [a search skipped — REFUSED]: all eight fired, in the table's order, each banked. HELD.
- **The no-claim check**: clean. No P=NP or P!=NP claim anywhere; every row certifies no complexity claim. **P VS NP: OPEN.**
- **Nothing edited**: no existing file edited; TETHER_VPVNP_TRANSFER_RECORD.md NOT written (the main session stamps).
- **Searched closures named**: the eight searches are the closure this pass searched; the unfired keyword lanes are named above as what this pass did not search.
