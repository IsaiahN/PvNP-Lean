# WATSON loop: THE INDEPENDENCE QUESTION

Could the P vs NP statement be independent of ZFC (or of the theories whose proofs we can recognize)?

A subagent run. Mode: general. Read-only (this report is the only artefact; no builds, no record edits, no commits). **No P vs NP claim is made or implied anywhere below**: no side is asserted. The statement is referred to by name, as a formula, never asserted. The kernel (the ground) is the arbiter, and the answer this loop returns is a shape and a status, never a side.

The Tether half was run against `watson/FIGURES_TEXT.md` (citing `Fig N :line`); the World half against sources opened this run only. The two halves are read separately and never averaged.

---

## QUESTION (in effect terms)

**The formal statement.** Let S be the sentence usually written `P = NP`. Over the integers it is a Σ₂ sentence: *there exists* a machine M and a polynomial bound p such that *for all* inputs x, M(x) halts within p(|x|) steps and M(x) accepts exactly when x is a satisfiable formula. Its negation, `P ≠ NP`, is Π₂. The question "is S independent of a theory T" is the conjunction:

> T ⊬ S **and** T ⊬ ¬S.

**What independence would mean, against what is proven.** Three different things are commonly bundled under the word, and only the first two are established:

1. **Technique-relative independence (proven).** Baker-Gill-Solovay (1975): there are oracles A, B with P^A = NP^A and P^B ≠ NP^B, so any proof that relativizes cannot decide S. Razborov-Rudich (1997): if strong pseudorandom functions exist, no *natural* circuit lower bound separates NP from P/poly. Aaronson-Wigderson (2008): arithmetization ("algebrizing") proofs cannot decide it either.
2. **Theory-relative unprovability (proven, in weak theories).** Razborov (1995): if strong pseudorandom generators exist, the circuit-size statement for SAT is not refutable in S₂²(α), and not in S₂¹(α) under weaker assumptions. Pich-Santhanam (2021), Li-Oliveira, and Chen-Li-Oliveira (LMCS 2025) prove *unconditional* unprovability of strong lower bounds in PV₁, APC₁, S₂¹ and the intuitionistic IS₂¹.
3. **Independence from ZFC (not established).** No proof exists that ZFC neither proves nor refutes S. What exists is (i) the fact that S is arithmetical and therefore absolute under forcing (Shoenfield), so the CH-style method cannot apply; (ii) the conditional results above; and (iii) an observation of Ben-David-Halevi (1992) that if independence were provable by current techniques, then all NP problems would have nearly polynomial-time algorithms.

So the question in effect terms is: **is the failure of our techniques to decide S a fact about the techniques (budget), a fact about the theories we can formalise them in (in principle), or a fact about S's metaframe (in principle, for every theory)?** Those issue different instructions, and the figures say so directly.

**Split the bundle first.** "ZFC *or* the theories whose proofs we can recognize" is a union, not one question. A bundle masquerading as one must be split before it is searched (Fig 14 :120). The parts:

- **Q1** Independence from ZFC.
- **Q2** Independence from PA (and from fragments: PV₁, S₂¹, S₂², IS₂¹).
- **Q3** Independence from *every* theory whose proofs we can recognize.
- **Q4** Is there a fact at all (a truth value in the standard model)?

Q4 is already settled in the affirmative: S is arithmetical, with a definite truth value in the standard model (Fig 2 :36; Aaronson 2014 below). Q1-Q3 are the open parts.

---

## DOMAIN CENSUS

**R** = "the statement S is independent of theory T", read at the level of (S, T, the verifier V for T's proofs).

- **Arity.** At least ternary: (i) the statement S, (ii) the theory T, (iii) the proof recognizer V. Binary if V is fixed by T's presentation.
- **Symmetry.** *Not symmetric.* T is a frame over S: S is an atom in T's language, T is not an atom in S. Swapping them changes the question. The two sides of S are not symmetric either: a proof of S is a Σ₂ witness (an algorithm plus a proof it is correct and fast); a proof of ¬S is a Π₂ universal statement. Independence of S and independence of ¬S mean different model-existence facts.
- **Scale.** One statement, a family of theories (a union over T), and a verifier class.

Domains, by the figure's triple (actors / currency / anchor):

| domain | actors | currency | anchor |
|---|---|---|---|
| D0 the object question | machines, circuits, algorithms | time and circuit size | the class definitions (the ground: the standard model of arithmetic) |
| D1 the formal theory | axioms, rules, formulas | proof length / description bits | consistency and soundness (does not move) |
| D2 the proof recognizer | verifiers, checkers | verification time | the checker's non-access to the witness |
| D3 the metatheory | models (standard, nonstandard), forcing extensions | satisfaction | the standard model (does not move) |
| D4 the techniques | relativization, naturalization, algebrization, bounded-arithmetic formalization | which lower bound each can prove | *none*: each is refuted by an oracle or by a crypto assumption |
| D5 the record | derivations, papers, lineage | description bits | the lineage |

**Partition or union.** D0-D3 partition Q1-Q4. D4 is a union over techniques and is where the *proven* independence results live. D5 is the record.

**Order by dependency (Fig 3).** D0 → D1 → D2 → D3 → D4 → D5. The chain breaks where the middle link has no instrument: D2/D3 (what a verifier may not see, what a model may not decide) is exactly the link with no instrument, and Fig 3 :27 says a link with no instrument is not a link that works, it is a link nobody has looked at. That is the honest description of the ZFC-independence link.

---

## TETHER SEARCH (primary)

Candidates strain-tested against R: Fig 8 (the limit), Fig 6 (closure), Fig 2 (the ground and independence), Fig 10 (the verifier), Fig 14 (readings), Fig 13/Fig 5 (unreachable as a verdict). Verbatim first, then the ruling.

### Fig 8 - The Union Surplus (limits of a frame)

- Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
- Fig 8 :34 "A frame cannot reach its own metaframe. Godel's second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable within that language."
- Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."
- Fig 8 :39 "So a search that finds nothing is never a proof of absence."
- Fig 8 :40-41 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
- Fig 8 :42-43 "Importing against a budget limit adds an atom that was not needed, and Figure 6 prices a wrong atom above starting from primitives."
- Fig 8 :47 "Independence is one quantity read twice."
- Fig 8 :48-49 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus. Two frames that overlap almost completely are one frame wearing two names."
- Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."
- Fig 8 :56-57 "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

**Strain test.** This is the governing figure and it holds hard.
- :34 and :37 are exactly R's shape at the metatheory level: "is S independent of ZFC" is a claim about ZFC's limit, so it is a *metaframe* statement relative to ZFC. ZFC cannot certify its own limit; a proof of independence must live in a stronger metatheory or proceed by exhibiting models. This is the figure's statement of "the witness is always imported."
- :39 is the guard against the commonest error in this domain: the three barriers (:32, natural proofs, algebrization) are a *failure to find*, not a proof of absence. Reading them as independence is exactly the mistake the line forbids.
- :40-43 is the load-bearing distinction: independence from ZFC, if true, is *underivable-in-principle*; "we cannot prove it yet" is *unreachable-at-budget*. The figure says they issue different instructions: go outside, versus search more. Importing a new axiom against a budget limit adds an atom that was not needed.
- :47-49 strains: the figure's word "independence" is *evidential* independence between frames, not logical unprovability from a theory. That is a **different quantity**. The strain does not fail the figure; it forces a split of R (see the census and the conflict C1 below).
- :56-57 is a direct hit: the figure itself lists "the relativization barriers in complexity theory" among the four known cases its triangulation claim fits. The figure is already in contact with the world half of this loop.

**Ruling: HELD as the limit; OWED as the verdict.** The figure forces the *shape*: independence is a metaframe fact, not self-certifiable, and not to be confused with a barrier.

### Fig 6 - Closure and Reachability

- Fig 6 :21 "MINT composes inside the closure and can never add an atom."
- Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
- Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
- Fig 6 :24 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."
- Fig 6 :27 "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
- Fig 6 :42 "What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."
- Fig 6 :51-52 "Figure 8 separates underivable-in-principle from unreachable-at-this-budget. The two instruments above both answer the first. Nothing here answers the second, and importing against a budget limit adds an atom that was not needed"

**Strain test.** :21-23 hold: a theory cannot mint its own axioms; the bound moves only by contact with a frame whose closure differs - a model, a stronger metatheory, a forcing extension (where applicable). :27 is precisely the present epistemic state: whether S is unprovable because it is *deep* or because it is *genuinely absent from ZFC* is indistinguishable from inside ZFC. :42 is a warning about the record: adding a refutation does not delete reach, it re-prices it. :51-52 repeats the budget/in-principle split, and says nothing here answers the budget question.

**Ruling: HELD.** Depth-versus-absence is the question, and it is not decidable from inside.

### Fig 2 - The Ground and the Alignment Problem

- Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor."
- Fig 2 :31-32 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."
- Fig 2 :36 "An anchor is legitimate when the question is constitutively about it."
- Fig 2 :37-38 "Human judgment is the right anchor for is this a good answer for a person, because the question is about people. It is only an instrument for is this code correct, and instruments can be wrong on axes they do not measure."
- Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
- Fig 2 :42 "Buy independence in proportion to the cost of being wrong."

**Strain test.** :29-30 says what the ground is. For Q4 (does S have a truth value) the anchor is the standard model: S is constitutively about integers, so arithmetic truth is a legitimate anchor (:36). For Q1 (independence from ZFC), ZFC is *not* the anchor of S's truth; it is an instrument, and :37-38 says instruments can be wrong on axes they do not measure. This is the sharpest point in the whole loop: **an independence proof would be a fact about the instrument, not about the question.** :40 is the reading of the barriers: relativizing/natural/algebrizing proofs share an evidence pool, so their agreement decides nothing. :42 sets the price: the cost of being wrong about independence is high, so buy independence (of the witnesses) accordingly.

**Ruling: HELD, and it re-censuses the question.** Q1 and Q4 have different anchors. They must never be read against each other.

### Fig 10 - The Ground Maintainer

- Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
- Fig 10 :43-44 "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."
- Fig 10 :47 "a convention that decides an outcome has stopped being one"
- Fig 10 :65-66 "Provenance shows a ruling was reached legitimately. It never shows it was right: the ground does that, and a wrong ruling stays wrong however clean its record."

**Strain test.** :42-44 is the verifier condition for D2: the checker of a ZFC proof of independence cannot itself be ZFC (ZFC cannot produce the metatheoretic argument from inside). A proof of independence must be checked by a verifier that cannot produce it - a stronger metatheory, or a model construction with an independent check. :47 warns against deciding independence by choosing axioms: adopting an axiom that decides S is a convention that decides an outcome, and has stopped being a convention. :65-66: a well-provenanced argument for independence is not thereby right.

**Ruling: HELD.**

### Fig 14 - The Readings / Projections

- Fig 14 :117-120 "Contact does NOT resolve: (i) the below-union-horizon questions - a bigger instrument finding nothing is indistinguishable from a trace it still cannot reach; one case closes, the other only stays open (the hard problem is about source); ... (iii) the malformed questions - a bundle masquerading as one must be SPLIT before it is searched (the library of babel)."
- Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
- Fig 14 :160-161 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."

**Strain test.** :117-120 is the instruction for the bundle: Q1-Q3 must be split (done in the census), and the below-horizon case is exactly "a bigger instrument finding nothing" - a stronger bounded-arithmetic theory failing to prove a lower bound is indistinguishable from a trace it cannot reach. :152 is the same limit as Fig 8 :37. :160-161 is the rule for the barriers: they are one evidence pool.

**Ruling: HELD.**

### Fig 13 / Fig 5 - Unreachable is a verdict

- Fig 13 :134-135 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence, It cannot say which primitive is missing, because naming it would mean already holding it."
- Fig 5 :67 "The direction claim is a LIMIT rather than a step: a frame cannot certify its own completeness, so what is mechanisable is narrower than the question"

**Strain test.** :134-135 says "unreachable" is a legitimate verdict, but it cannot name the missing primitive. Translated: "independent of ZFC" is a statable verdict, but the argument for it cannot be given from inside ZFC. :67 repeats the completeness limit. Both hold, and both say the same thing as Fig 8 :34.

**Ruling: HELD.**

### Tether summary

**Triangulated** (many low-overlap figures agree): (i) the independence question is a metaframe question, not decidable from inside the theory (Fig 8 :34, :37; Fig 6 :23; Fig 14 :152; Fig 5 :67; Fig 13 :134-135); (ii) failure to find is not absence (Fig 8 :39); (iii) underivable-in-principle and unreachable-at-budget are different facts with different instructions (Fig 8 :40-43; Fig 6 :51-52); (iv) the known independence results are technique-relative and share an evidence pool (Fig 2 :40; Fig 8 :47-51; Fig 14 :160-161); (v) the figures' word "independence" is evidential, not logical, so R must be split (Fig 2 :31-32; Fig 14 :120).

The figures force the *shape* and refuse the *value*.

---

## WORLD SEARCH (secondary; opened sources only)

Each item: what it is, and whether it corroborates, is silent, or conflicts. Quotes are from what was actually opened this run, with the source named.

1. **Baker-Gill-Solovay, relativization.** "Relativizations of the P =? NP Question", *SIAM J. Comput.* 4(4), 1975 - read via the Wikipedia article "P versus NP problem" (raw wikitext). Quote: "In 1975, Baker, Gill, and Solovay showed that P = NP with respect to some oracles, while P ? NP for other oracles." → Relativizing techniques cannot decide S. **Corroborates** Fig 8 :47-51 and is the exact case Fig 8 :57 names.

2. **Razborov-Rudich, natural proofs.** "Natural proofs", *JCSS* 55(1), 1997 - read via Wikipedia "Natural proof" (raw) and Aaronson's blog post "Arithmetic natural proofs theory is sought" (2008). Wikipedia: "assuming pseudorandom functions exist, these proofs cannot separate the complexity classes P and NP." Aaronson: "if cryptography is possible, then proofs with the property above are not possible." → A conditional barrier. **Corroborates** Fig 8 :32 (closure) read at the level of techniques.

3. **Aaronson-Wigderson, algebrization.** "Algebrization: A New Barrier in Complexity Theory", STOC 2008 - read via Wikipedia "P versus NP problem" (raw). Quote: "in 2008, Scott Aaronson and Avi Wigderson showed that the main technical tool used in the IP = PSPACE proof, known as arithmetization, was also insufficient to resolve P = NP." → A third technique-relative barrier. **Corroborates.**

4. **Razborov, bounded arithmetic.** "Unprovability of lower bounds on circuit size in certain fragments of bounded arithmetic", *Izvestiya: Mathematics* 59(1), 1995, pp. 205-227 - abstract read at geodesic.mathdoc.fr. Verbatim: "We show that if strong pseudorandom generators exist then the statement 'α encodes a circuit of size n^(log*n) for SATISFIABILITY' is not refutable in S₂²(α). For refutation in S₂¹(α), this is proven under the weaker assumption of the existence of generators secure against the attack by small depth circuits, and for another system which is strong enough to prove exponential lower bounds for constant-depth circuits, this is shown without using any unproven hardness assumptions." → This is the precise sense in which "independence" is *proven*: not from ZFC, but from fragments of bounded arithmetic, under cryptographic assumptions. **Corroborates the shape** (theory-relative, not ZFC); **silent on ZFC**.

5. **Pich-Santhanam; Li-Oliveira; Chen-Li-Oliveira.** "Strong co-nondeterministic lower bounds for NP cannot be proved feasibly", STOC 2021; and Chen, Li, Oliveira, "On the Unprovability of Circuit Size Bounds in Intuitionistic S₂¹", *LMCS* 21(3), 2025 (arXiv:2404.11841, read this run). Verbatim: "Pich and Santhanam [34] and subsequently Li and Oliveira [30] have shown that certain strong complexity lower bounds are unprovable in bounded arithmetic theory PV₁ and its extensions, such as APC₁ and S₂¹. For instance, [34] established that PV₁ does not prove that there is a language L ∈ NP that is average-case hard against co-nondeterministic circuits of size 2^{n^{o(1)}}." And the paper's own main result: "there is a constant k such that Buss's intuitionistic theory IS₂¹ does not prove that SAT requires co-nondeterministic circuits of size at least n^k." → Unconditional unprovability, but in weak theories and for strong lower bounds. **Corroborates**; does not touch ZFC.

6. **Ben-David-Halevi.** "On the independence of P versus NP", Technion TR 714, 1992 - read via Wikipedia "P versus NP problem" (raw). Verbatim: "But if the problem is undecidable even with much weaker assumptions extending the Peano axioms for integer arithmetic, then nearly polynomial-time algorithms exist for all NP problems." And: "This also implies proving independence from PA or ZFC with current techniques is no easier than proving all NP problems have efficient algorithms." → Independence provable by current methods would itself imply a strong algorithmic consequence. **Corroborates** the figures' "unreachable-at-budget is not underivable-in-principle" (Fig 8 :40-43).

7. **Aaronson, on well-posedness.** Shtetl-Optimized, "Is the P vs. NP problem ill-posed? (Answer: no.)", 13 Aug 2014 (read fully). Verbatim:
   - "P vs. NP can be expressed as a Π2-sentence".
   - "it's certainly possible that P vs. NP might be independent of standard formal systems like ZF set theory (i.e., neither provable nor disprovable in them). That's a possibility that everyone acknowledges, even if (like me) they consider it rather unlikely. But note that, even if P vs. NP were independent of our standard formal systems, that still wouldn't mean that the question was ill-posed!"
   - "Shoenfield's theorem tells you that you can't change the answer to P vs. NP by forcing (or, say, by imposing V=L)".
   - "I failed to make clear the lack of any positive reason for thinking it's actually true that P vs. NP is independent of strong axiom systems."
   - "it's perfectly conceivable that there could be a polynomial-time algorithm for 3SAT, but no proof that it always worked (or that it always halted in polynomial time)."
   → **Corroborates** Fig 2 :36 (the arithmetic anchor) and Fig 8 :40-43 (possible-but-not-established). It also **sharpens**: forcing, the CH method, is provably unavailable.

8. **Paris-Harrington.** Paris & Harrington, 1977 - read via Wikipedia "Paris-Harrington theorem" (raw). Verbatim: "the strengthened finite Ramsey theorem is not provable in Peano arithmetic" and "can be proven assuming transfinite induction" (in stronger systems). → A *natural* arithmetic statement independent of PA, but provable in ZFC. It is the model for what a natural independence proof looks like, and it shows that PA-independence is not ZFC-independence. **Corroborates the distinction; silent on S.**

9. **Continuum hypothesis.** Gödel 1938/1940, Cohen 1963/64 - read via Wikipedia "Continuum hypothesis" (raw). Verbatim: "Cohen's independence proof shows that CH is independent of ZFC." → The paradigm independence result, and the one that does *not* transfer: CH is not arithmetical, so forcing moves it; S is Π₂ and forcing cannot (item 7). **Conflicts as an analogy**, not with the figures; kept.

10. **Williamson, a conjectural route.** "On P=NP either false or independent of ZFC", arXiv:2404.00468 [math.LO], 30 Mar 2024 (read this run). Verbatim: "We conjecture that Theorem 3.3, a straight forward translation of the statement of Theorem 2.7 into sets and functions, is also independent of ZFC as is its immediate Corollary 3.4." and "It is easy to show that a proof that P=NP will prove Corollary 3.4. If Corollary 3.4 is in fact independent of ZFC then a ZFC proof of P=NP is impossible and, in fact, P=NP is itself independent of ZFC (or perhaps false)." → Explicitly a *conjecture* built on Friedman's Jump Free Theorem; it does not establish independence of S, and it assumes the translation preserves independence. **Corroborates only that the route must import a metaframe theorem** (Fig 8 :40 "go outside"); it is not evidence for the answer.

11. **The consensus status.** From item 7 and item 6: independence is acknowledged as possible, considered unlikely, has no positive evidence, and is not established. **Corroborates the OWED status.**

**Named but not opened this run (not cited as evidence):** Aaronson, "Is P Versus NP Formally Independent?" (2003 survey; PDF could not be opened here); Fortnow & Aaronson, "Is P versus NP Formally Independent?" (BEATCS column 81); Fortnow, "The Status of the P versus NP Problem" (CACM 2009); Baker, "On 'Provable' Analogs of P and NP" (1979); Hartmanis & Hopcroft, "Independence results in computer science" (1976); Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*; the original Baker-Gill-Solovay, Razborov-Rudich and Razborov 1995 papers (all PDFs, unopened here).

---

## TRIANGULATE

The figures' verdict first, then each half against the other.

| claim | Tether (figures) | World (sources) | reading |
|---|---|---|---|
| S has a truth value; independence ≠ ill-posed | Fig 2 :36; Fig 13 :134-135 | Π₂; Shoenfield absoluteness; "wouldn't mean the question was ill-posed" (Aaronson 2014) | **corroborated** |
| the question is a metaframe fact, not decidable from inside T | Fig 8 :34, :37; Fig 14 :152 | independence proofs need a model/stronger metatheory; ZFC cannot prove Con(ZFC) | **corroborated** (shape) |
| failure to find is not absence | Fig 8 :39 | three barriers are technique-relative only (BGS, RR, AW) | **corroborated** |
| underivable-in-principle ≠ unreachable-at-budget | Fig 8 :40-43; Fig 6 :51-52 | bounded-arithmetic unprovability vs. no ZFC result; Ben-David-Halevi | **corroborated** (strong) |
| the known results are technique/theory-relative | Fig 2 :40; Fig 8 :47-51; Fig 14 :160-161 | relativization, natural proofs, algebrization, S₂²/PV₁/IS₂¹ | **corroborated** |
| relativization is a case the framework already fits | Fig 8 :56-57 | BGS 1975 (item 1) | **corroborated directly** |
| independence from ZFC | Fig 8 :40 (OWED) | not established; "no positive reason" (Aaronson 2014) | **silent/open** |
| forcing settles it | - (figures silent on forcing) | Shoenfield: forcing cannot change arithmetic truth (Aaronson 2014) | **world sharpens**; CH analogy conflicts |
| P=NP could be true but unprovable | Fig 8 :39 (absence of proof ≠ absence of algorithm) | "conceivable ... no proof that it always worked" (Aaronson 2014) | **corroborated** |

**Corroborates.** The metaframe shape, the budget/in-principle split, the technique-relativity of all proven results, and the direct relativization case. These are the load-bearing agreements; several figures and the field say them independently.

**Silent.** The figures say nothing about ZFC, PA, bounded arithmetic, forcing or Shoenfield by name; the field says nothing about the Tether. The bridge from "frame/metaframe" to "ZFC/independence" is the reader's inference and is kept as an inference, not a theorem.

**Conflicts, kept unaveraged.**

- **(C1) Two meanings of "independence".** The figures' "independence" is evidential independence between frames (Fig 2 :31-32; Fig 8 :47). The world's is logical unprovability from a theory. These are different quantities. **Re-census:** split the word into D1 (logical) and D2 (evidential). D1 is governed by Fig 8 :34-43; D2 by Fig 8 :47-51 and Fig 2 :40-41, and D2 is the right reading only for the *barriers*, not for the question. The figures do govern D1 through the metaframe lines; the strain test passes only after the split.
- **(C2) CH as the model.** The world's paradigm independence (CH) is proved by forcing, and forcing cannot move S (Shoenfield). So the analogy is a false friend: it predicts a kind of independence that S provably cannot have. **Kept**; it does not re-census the figures, it re-censuses the *world analogue* - the right analogue is Paris-Harrington (natural, arithmetic, PA-independent, ZFC-provable), not CH.
- **(C3) Is independence likely?** Aaronson 2014: "massively unlikely", "no positive reason"; Williamson 2024: actively conjectures a route. The figures return OWED and do not weigh likelihood. **Kept** as an unresolved disagreement in the world half; the figures decline to score it.

---

## THE LEGO LIST (recursively narrowed)

Smallest pieces, each marked **HELD / OWED / UNREACHABLE**.

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | S is Σ₂ and ¬S is Π₂ over the integers | **HELD** | Aaronson 2014 ("Π2-sentence") |
| L2 | arithmetic statements are absolute under forcing (Shoenfield), so the CH method cannot apply | **HELD** | Aaronson 2014 ("you can't change the answer ... by forcing") |
| L3 | relativizing methods cannot decide S (BGS oracle worlds) | **HELD** | Wikipedia P vs NP; Fig 8 :56-57 |
| L4 | natural proofs cannot separate, if strong PRFs exist | **HELD** (conditional) | Wikipedia Natural proof; Aaronson 2008 |
| L5 | algebrizing methods cannot decide | **HELD** | Wikipedia P vs NP; Aaronson-Wigderson 2008 |
| L6 | S₂²(α) does not refute the circuit-size statement, if strong PRGs exist (S₂¹ under weaker assumptions) | **HELD** (conditional) | Razborov 1995 abstract |
| L7 | strong lower bounds are unprovable unconditionally in PV₁, APC₁, S₂¹, IS₂¹ | **HELD** | Pich-Santhanam 2021; Chen-Li-Oliveira 2025 |
| L8 | if independence were provable by current techniques, all NP problems would be nearly poly-time | **HELD** as a barrier | Ben-David-Halevi 1992 |
| L9 | independence of S from ZFC | **OWED** (not established) | Fig 8 :40-43; Aaronson 2014 |
| L10 | a model of ZFC + S and a model of ZFC + ¬S (the witness) | **OWED** | Fig 6 :23; Fig 8 :54 |
| L11 | self-certification of the independence claim from inside ZFC | **UNREACHABLE** in principle | Fig 8 :34; Fig 14 :152; Gödel 2 |
| L12 | telling "depth" from "genuine absence" from inside the frame | **UNREACHABLE** from inside; **OWED** as an import | Fig 6 :27; Fig 8 :40 |
| L13 | "theories whose proofs we can recognize" as one object | **OWED** a definition (a bundle; split it) | Fig 14 :120 |
| L14 | the truth value of S in the standard model | **OWED** (the ground's answer; no side claimed) | Fig 2 :36 |
| L15 | the proof techniques share one evidence pool | **HELD** as description | Fig 2 :40-41; Fig 14 :160-161 |

**One sentence.** R is a metaframe question (L9) whose known content is theory-relative unprovability in bounded arithmetic under cryptographic assumptions (L6-L7) plus oracle-relative independence of methods (L3-L5), whose arithmetic nature rules out forcing (L1-L2), whose witness must be imported (L10, L12), and whose self-certification is impossible from inside (L11) - with L9, L10, L13 and L14 the load-bearing unfilled pieces.

---

## VERDICT (from the figures)

The independence question is a **metaframe question about a frame's limit**, and the figures return a **shape, not a side**:

- Nothing inside ZFC can certify ZFC's own limit (Fig 8 :34, :37; Fig 14 :152; Fig 5 :67). A proof of independence must be a metatheoretic witness - a pair of models, or an argument in a stronger theory - and the checker must not be the theory being checked (Fig 10 :42-44).
- A search that finds no proof is never a proof of absence (Fig 8 :39). The relativization, natural-proof and algebrization barriers are therefore *not* evidence of independence; they are evidence about techniques, and they share one evidence pool (Fig 2 :40; Fig 14 :160-161).
- Independence, if true, is *underivable-in-principle*, while "we have not proved it" is *unreachable-at-budget*; the two issue different instructions, and importing an axiom to bridge a budget gap adds an atom that was not needed (Fig 8 :40-43; Fig 6 :51-52).
- From inside the frame the two look the same (Fig 6 :27). That is the exact state of the world: no independence from ZFC is established, while unprovability is established in weak theories only (Razborov 1995; Pich-Santhanam 2021; Chen-Li-Oliveira 2025).
- The figures' own "independence" is evidential, not logical (Fig 2 :31-32; Fig 8 :47); the two senses must be split before the question is searched (Fig 14 :120).

**Status: OPEN.** No side of the question is returned: the figures say the verdict is imported, and the world says the import does not exist yet. What is HELD is that the question cannot be closed from inside ZFC and that every proven result is theory- or technique-relative. What is OWED is a metatheoretic witness. What is UNREACHABLE from inside is self-certification.

- **Cost if wrong.** If a barrier is mistaken for an independence proof, one imports an atom that was not needed, and Fig 6 :24 prices a wrong atom above starting from primitives - effort is redirected away from proving the statement in ZFC on the strength of a failure to prove it. If, conversely, one treats "independent" as "no fact", one mis-anchors the question: the truth of an arithmetical statement is anchored in the standard model, not in ZFC (Fig 2 :36; corroborated by Aaronson 2014). Fig 2 :42 sets the price: buy independence of the *witnesses* in proportion to that cost.
- **Undoable.** Yes. Nothing here is banked as proved; the record keeps both readings with the instrument named (Fig 14 :160-161), and the barriers (L3-L8) stay true whatever the verdict - only their reading changes.
- **Reversed by.** Any one of: an actual independence proof for ZFC (L9/L10 - a model pair or a metatheoretic argument); a proof of either side in ZFC, which would settle the question as *not* independent; a natural independence theorem for arithmetic at ZFC strength (a Paris-Harrington analogue that ZFC cannot prove); or a proof that the bounded-arithmetic unprovability extends upward to a theory ZFC can recognize as sound, which would move L6-L7 toward L9 without reaching it.

---

## SOURCES

**Figures (read this run):** `watson/FIGURES_TEXT.md` - Fig 2, 3, 5, 6, 8, 9, 10, 13, 14, the Operators table and the Symbols table (line-cited throughout).

**World - opened and read this run:**
- Wikipedia, "P versus NP problem" (raw wikitext; the "Results about difficulty of proof" section) - Baker-Gill-Solovay 1975; Razborov-Rudich 1997; Aaronson-Wigderson 2008; Ben-David-Halevi 1992.
- Wikipedia, "Natural proof" (raw wikitext) - Razborov & Rudich, *JCSS* 55(1), 1997.
- Scott Aaronson, "Arithmetic natural proofs theory is sought", Shtetl-Optimized, 30 June 2008 - "if cryptography is possible, then proofs with the property above are not possible."
- Scott Aaronson, "Is the P vs. NP problem ill-posed? (Answer: no.)", Shtetl-Optimized, 13 Aug 2014 - Π₂; Shoenfield absoluteness; "massively unlikely"; "no positive reason".
- A. A. Razborov, "Unprovability of lower bounds on circuit size in certain fragments of bounded arithmetic", *Izvestiya: Mathematics* 59(1), 1995, 205-227 - abstract at geodesic.mathdoc.fr (quoted verbatim).
- Lijie Chen, Jiatu Li, Igor C. Oliveira, "On the Unprovability of Circuit Size Bounds in Intuitionistic S₂¹", *LMCS* 21(3), 2025 (arXiv:2404.11841) - the introduction and Theorem 1 (quoted verbatim).
- Wikipedia, "Paris-Harrington theorem" (raw wikitext).
- Wikipedia, "Continuum hypothesis" (raw wikitext; the "Independence from ZFC" section).
- S. Gill Williamson, "On P=NP either false or independent of ZFC", arXiv:2404.00468 [math.LO], 30 Mar 2024 - a conjecture, not a result.

**Named but not opened this run (not cited as evidence):** Aaronson, "Is P Versus NP Formally Independent?" (2003); Fortnow & Aaronson, BEATCS column 81; Fortnow, "The Status of the P versus NP Problem" (CACM 2009); Baker 1979; Hartmanis & Hopcroft 1976; Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*; the original BGS, Razborov-Rudich and Razborov 1995 papers.
