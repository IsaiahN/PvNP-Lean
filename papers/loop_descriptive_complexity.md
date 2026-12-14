# WATSON loop: Descriptive Complexity is P vs NP, read as a question about logics over finite structures

A subagent run. Mode: general. Read-only. No P vs NP claim is made or implied anywhere below; the kernel (the ground) is the arbiter, and the answer this loop returns is a shape and a status, never a side.

The Tether half was run against `watson/FIGURES_TEXT.md` (citing `Fig N :line`); the World half against sources opened this run only. The two halves are read separately and never averaged.

---

## QUESTION (in effect terms)

**The formal statement.** Over finite structures:

- **Fagin's theorem (Fagin 1974).** NP is exactly the class of properties of finite structures definable in existential second-order logic, ∃SO (an existential block of relation quantifiers followed by a first-order formula).
- **Immerman-Vardi theorem (Immerman 1982, Vardi 1982).** On *ordered* finite structures, P is exactly the class definable in first-order logic with least fixed point, FO(LFP).

So on ordered structures, where both sides are available, the question

> does P equal NP?

is literally

> does FO(LFP) express exactly what ∃SO expresses?

i.e. **do these two logics have the same closure over finite structures?** This is the descriptive-complexity formulation: not "is there a fast algorithm for SAT", but "can the fixed-point instrument read every property the existential-second-order instrument can read."

**The parity caveat, stated so the question is not mis-stated.** Without an order, LFP is strictly weaker than P: every LFP formula is equivalent to one in the finite-variable infinitary logic L^ω_∞ω (Kolaitis-Vardi), and the parity of the universe is not so expressible. So the clean equivalence is the *ordered* one. Order is not incidental to this question; it is the axis the question is built on.

**What the Tether's vocabulary reading says about it.** In the figures' vocabulary a "logic" is a **frame**: a bounded system with a library Γ, a set of atoms, and a closure. ∃SO and FO(LFP) are two frames over one habitat (finite structures / the web). The question is then a well-formed question in the figures' own terms: *are these two frames one frame wearing two names, or two frames whose closures differ?* That is exactly the question Fig 8 poses, and Fig 14 names the mechanism (two projections of one web). The rest of this loop runs that reading.

---

## DOMAIN CENSUS

**R** = "the property-class defined by ∃SO versus the property-class defined by FO(LFP) over finite structures."

- **Arity.** R is at least ternary: it relates (i) a *logic* (an instrument), (ii) a *habitat* (finite structures), (iii) a *resource class* (P, NP). Read as a query it has two inputs and one output (does this structure satisfy a property).
- **Symmetry.** *Not symmetric.* The two logics are not interchangeable: one is second-order (it may quantify relations), the other is first-order plus a fixed-point induction. They are two different instruments, not two names for one. Whether they happen to coincide is the question, not an assumption.
- **Scale.** One question, quantified over all finite structures of all sizes.

Domains, by the figure's triple (actors / currency / anchor):

| domain | actors | currency | anchor |
|---|---|---|---|
| the object language (logic) | formulas, operators (¬, fixed point, relation quantifiers) | expressiveness — which sentences exist | the semantics on finite structures (does not move) |
| the habitat | finite structures, graphs, isomorphism classes | universe size n | isomorphism-invariance |
| the order | a linear order / successor | ranking (more/less) | a built-in predicate, or none |
| the resource class | machines / algorithms | time | the class as a machine-model definition |
| the record | derivations, proofs | description bits | the lineage |

Ordered by dependency (Fig 3): **logic → habitat → order → resource → record.** The order link is where the chain is measured, and the figures say a reading taken below a break is "a reading of nothing" (Fig 3 :22-23) — so the order link is exactly the one to instrument before reading the resource link.

---

## TETHER SEARCH (primary)

Three candidate figures are strain-tested against R: Fig 6 (closure), Fig 8 (surplus), Fig 14 (reading). Verbatim first, then the ruling.

### Fig 6 — Closure and Reachability

- Fig 6 :21 "MINT composes inside the closure and can never add an atom."
- Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
- Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
- Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
- Fig 6 :27 "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."
- Fig 6 :28-30 "Which makes reachability two questions, not one. The instruments are opposed. inward: is our representation adequate to hold it? ... outward: does another frame already hold it? The description travels. ... Cast it in effect terms."

**Strain test.** Applied to R:
- :21 holds hard. FO(LFP) cannot mint a second-order quantifier from inside; LFP is closed under its own operator set. That is *why* the Immerman-Vardi theorem needs ORDER handed to it rather than built: a linear order is an atom, and mint cannot add an atom (Fig 6 :21-22). ∃SO, by contrast, *can* reach an order from inside, because it may existentially quantify a relation and check in FO that it is a linear order. **This is a real, checkable closure difference between the two frames relative to the unordered habitat.**
- :23 holds and is the load-bearing line: a proof that the closures coincide, or that they differ, can only come from *contact with a frame whose closure differs* — i.e. it is a meta-theorem, not a formula in either logic. This is the Tether statement of "a witness is always imported."
- :27 holds exactly: whether a query (e.g. a CFI-type query) is *absent* from FPC because of depth or because of genuine absence is the open question finite model theory actually faces. The figure says from inside the two look the same. Corroborated below.
- :28-30: the inward track is "sharpen in our own terms" (more fixed-point logics, more counting); the outward track is "cast in effect terms" (what does a property *do*). The figure says run them as two tracks and never read one against the other. This is the instruction for how to attack R.

**Ruling: HELD.** Fig 6 says R is a closure-comparison between two frames, that the order is an atom one frame can mint and the other cannot, and that any verdict must arrive by import.

### Fig 8 — The Union Surplus

- Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
- Fig 8 :34 "A frame cannot reach its own metaframe. Godel's second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable within that language."
- Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."
- Fig 8 :40-43 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
- Fig 8 :45-46 "Two frames together reach what neither reaches alone. Composition crosses the boundary between them, and that surplus is where imports live."
- Fig 8 :49 "Two frames that overlap almost completely are one frame wearing two names."
- Fig 8 :50-51 "But shared atoms are not the signature. Two frames can hold the same atom by convergence, reaching it separately, which is corroboration at maximum independence. Convergent derivation and adopted import look identical in the contents. Only the record of where each came from separates them, and the surplus lives only where the closures differ."
- Fig 8 :56-57 "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

**Strain test.**
- :32 holds (definitional).
- :34, :37 hold *as limits*, not as a derivation of R. The question "is every ∃SO property LFP?" is metaframe-level relative to LFP; LFP cannot certify its own limit. But the figure is explicit (:40) that this proves only underivability of the metaframe, not that a particular atom is far away. So it constrains the *form* of an answer (must be imported), not its value. **Strain survives as a limit; the figure is SILENT on the particular.**
- :45-46 is the exact shape of R: is there a surplus between the two frames? The figure does not say whether this pair has one. It says surplus exists *only where closures differ* (:51). So R is precisely "does the surplus between FO(LFP) and ∃SO exist?"
- :49-51 is the sharpest hit. If the closures coincide, the two logics are "one frame wearing two names" (:49). If they differ, the difference lives in the surplus (:51). And :51 says *contents cannot tell you*: a property derivable in both looks identical whichever route produced it; only the lineage separates convergent derivation from adopted import. Translated: a property that happens to be both LFP- and ∃SO-definable is not evidence of equality; only a proof of non-expressibility (a lineage gap) is evidence of difference.
- :56-57 is a direct hit: the figure itself lists "the relativization barriers in complexity theory" among the four known cases its triangulation claim fits. The figure is already in contact with the world half of this loop.

**Ruling: HELD as shape; OWED as verdict.** The surplus question is exactly R; the figure says how a surplus would be shown (a lineage gap, an import) and that a shared atom is not a signature of equality.

### Fig 14 — The Readings / Projections

- Fig 14 :70-77 "THE PATH - the function-arrangement's projection: a function on the nodes, one successor, carrying a well-founded ranking. The budget spends along the ranking. forced gradient; no branching; the potential contracts toward the sink. the discarded branching re-enters as the un-ranked remainder."
- Fig 14 :79-86 "THE TREE - the relation-arrangement's projection: a relation on the nodes, many successors, acceptance existential over the branches. The verifier is canonical; the search is not. relational branching; existential over the branches; the verifier smooth, poly."
- Fig 14 :87-88 "The difference lives in the reading, not in the nodes: the two projections are the same web, and the complementarity is the instruments' independence."
- Fig 14 :59-60 "And the discarded readings do not vanish: the detail a crossing discards reappears above it as noise."
- Fig 14 :137-141 "a reader cheap to run and universal over the space | a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property | constructivity and largeness are complementary; the universal reader cannot read the protected target."
- Fig 14 :145-147 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
- Fig 14 :150-151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
- Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported."
- Fig 14 :154-155 "the class inherits the cost-open status of the only banked structure-acting operator: negation joins nothing, and what a unary operator costs is open."
- Fig 14 :160-161 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. ... The ground is the only closer, and it is corrected against separately."

**Strain test.** This figure carries the most.
- :70-88 is a direct structural mapping: **P/LFP is the path projection** (one successor, well-founded ranking, budget spends along the ranking, forced gradient, verifier canonical) and **NP/∃SO is the tree projection** (relation, many successors, acceptance existential over branches, the verifier canonical, the *search* not). :87 says the difference lives in the reading, not the nodes, and the complementarity is the instruments' independence. **This is HELD and it is exactly R's shape**: same web (finite structures), two instruments, are they independent or one?
- :59-60 explains the parity fact in the figures' own terms: the discarded branching (or ordering) does not vanish, it re-enters as un-rankable residue. That is the "parity is not LFP-expressible" phenomenon read as a reading that discards a detail which returns as noise.
- :137-141 is the barrier in Tether form. "a reader cheap to run and universal over the space" = a polynomial-time procedure deciding every NP property = the object whose existence is R. "the two reading-virtues cannot co-occur in one property" = a partial complementarity theorem. "the universal reader cannot read the protected target" = the natural-proofs / relativization shape. **Strain: this says the *naive* universal reader cannot exist; it does not say no logic at all can capture P** (Gurevich's conjecture is stronger and unproven). So it rules out one class, not the question.
- :145-147 is the verdict-shape: "The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence." So equality = collapse, separation = completion, and *both are open*.
- :152 is the no-self-certification line, same as Fig 8 :37 but sharper: neither outcome is readable from inside one instrument.
- :154-155: the universal-negative / diagonal operator is negation, whose cost is open. R's proof, whichever side, is a universal statement priced as a negation. OWED.
- :160-161: where the two logics agree, that agreement is one evidence pool, not a witness. Only the ground (a proof or a separating property) closes it. This is the warning against reading coincidences as equality.

**Ruling: HELD as the mechanism (path vs tree; collapse vs completion), OWED as the verdict.**

### Tether summary

R is a **complementarity question**: LFP (path) versus ∃SO (tree), two instruments over one web. The figures give: (i) they differ at least relative to the unordered habitat (order is an atom one can mint, the other cannot); (ii) shared definability is not a signature of equality (Fig 8 :51; Fig 14 :160-161); (iii) any verdict is an imported witness, not readable from inside either logic (Fig 6 :23; Fig 14 :152); (iv) the complete statement is open and has two possible endings, collapse or completion (Fig 14 :145-147). The figures force the *shape* and refuse the *value*.

---

## WORLD SEARCH (secondary; opened sources only)

Each item: what it is, and whether it corroborates, is silent, or conflicts.

1. **Fagin's theorem.** NP = ∃SO. Read in the Wikipedia "Descriptive complexity theory" entry and the RWTH LICS notes ("Logical Characterisations of Complexity Classes"). Key detail, from the Wikipedia entry: "Unlike most other characterisations of complexity classes, Fagin's theorem and its generalisation do not presuppose a total ordering on the structures. This is because existential second-order logic is itself sufficiently expressive to refer to the possible total orders on a structure using second-order variables." → *This is the order asymmetry the Tether reading predicted.* **Corroborates.**

2. **Immerman-Vardi.** P = LFP on ordered structures (RWTH LICS notes: "A property of ordered finite structures is decidable in polynomial time P if and only if it is definable in least fixed-point logic LFP"). → **Corroborates** the path projection, and the order-dependence.

3. **The role of ORDER.** The Simons Institute lecture "Finite and Algorithmic Model Theory IV: Descriptive Complexity": "The order cannot be built up inductively. It is an open question whether a canonical string representation of a structure can be constructed in polynomial-time. If it can, there is a logic for P (and also graph isomorphism is in [P])." The Lingenic "Fixed-Point Logic" note: without a linear order "LFP ⊊ P on unordered structures" (parity), citing Kolaitis-Vardi. → Order is the atom LFP cannot mint (Fig 6 :21); constructing it canonically is itself open. **Corroborates**, and sharpens: the "order link" is exactly where the chain is measured.

4. **FO ⊊ LFP.** Simons lecture: "The expressive power of FP properly extends that of first-order logic." (Reachability/transitive closure is FO-inexpressible, LFP-definable.) → A real separation in hand, inside the path projection. **Corroborates** that these are distinct instruments (Fig 14 :87-88).

5. **Abiteboul-Vianu.** Lingenic note and the Benicio blog: LFP = PFP exactly when P = PSPACE; separating the logics would separate the classes. → Fixed-point level mirrors a resource question. **Corroborates** the pattern "a logic question is a class question."

6. **CFI 1992.** The Cai-Fürer-Immerman query: the standard benchmark. From Pakusa-Schalthöfer-Selman (CSL 2016): "The CFI query ... separates fixed-point logic with counting from Ptime and has since remained the main benchmark for the expressibility of logics within Ptime." From Rossman's paper: "can express a query originally constructed by Cai, Fürer and Immerman to separate fixed-point logic with counting (IFP+C) from P." → **A witnessed surplus**: a poly-time property (CFI parity) that the natural counting fixed-point logic cannot express. This is Fig 8 :51 in the world: the surplus lives where the closures differ, and here it is exhibited. **Corroborates.**

7. **The quest for a logic for P and Gurevich's conjecture.** Grohe, "The Quest for a Logic Capturing PTIME": "The question of whether there is a logic that captures PTIME is still wide open ... Gurevich conjectured that there is no logic capturing PTIME." The ar5iv paper 1001.2572 ("Fixed-Point Definability and Polynomial Time on Chordal Graphs and Line Graphs") repeats it and notes the conjecture "implies that P is different from NP." Blass-Gurevich-Shelah, "Choiceless Polynomial Time": "Is there a computation model whose machines do not distinguish between isomorphic structures and compute exactly PTime properties? ... one of us conjectured a negative answer." Note Grohe adds "I am not sure if I share this conjecture." → **Two positions in the field itself**, not resolved. This is Fig 14 :145-147 read from the world: collapse (a logic exists) vs completion (none exists), both open. **Corroborates the open status; the disagreement is a conflict to keep.**

8. **What the logic view buys.** Benicio blog: "computational complexity is not about machines - it is about definability ... they shift the conceptual ground from mechanism to meaning." Immerman's own page: P as "first-order logic extended by the ability to define new relations by induction." → the machine-free, isomorphism-invariant framing, and it makes the *barriers* visible as logic facts (order, counting, CFI) rather than machine accidents. **Corroborates** the frame-level reading.

9. **Relativization / barriers.** Gurevich's conjectures have been relativized (ar5iv 2002.03725, "Relativization of Gurevich's Conjectures"). Fig 8 :57 names "the relativization barriers in complexity theory" as a case it fits. → **Corroborates** the no-self-certification reading from both halves.

Not opened this run, named plainly (not cited as evidence): Fagin 1974; Immerman 1982; Vardi 1982; Cai-Fürer-Immerman 1992 (the paper); Kolaitis-Vardi; Abiteboul-Vianu 1989; Gurevich 1988 (the original essay); Blass-Gurevich-Kozen 1985; Gurevich-Shelah 1986.

---

## TRIANGULATE

The figures' verdict, then each half against the other.

| claim | Tether (figures) | World (sources) | reading |
|---|---|---|---|
| two instruments, one web, not symmetric | Fig 14 :87-88 | FO ⊊ LFP; ∃SO vs LFP differ on order | **corroborated** |
| order is an atom LFP cannot mint | Fig 6 :21-22 | ∃SO reaches order; LFP needs it built in; canonical order open | **corroborated** (strong) |
| shared definability ≠ equality | Fig 8 :49-51; Fig 14 :160-161 | agreement of logics on a class is not a capture theorem | **corroborated** |
| a surplus, where closures differ, is exhibitable | Fig 8 :45-46, :51 | CFI: FPC ⊊ P, a poly-time property outside the natural logic | **corroborated** (a witnessed surplus) |
| depth vs genuine absence indistinguishable from inside | Fig 6 :27 | CFI over general graphs still open; CPT with order yes, without open | **corroborated** |
| the verdict is imported; not self-certified | Fig 6 :23; Fig 8 :37; Fig 14 :152 | relativization; Gurevich conjecture unproven; barriers | **corroborated** |
| complete statement open; collapse or completion | Fig 14 :145-147 | "wide open"; two camps (Gurevich negative vs Grohe unsure) | **corroborated as open; the two camps are a kept conflict** |

**Corroborates.** Order-as-unmintable-atom, the instrument independence, the witnessed surplus (CFI), and no-self-certification. These are the four load-bearing agreements; three figures and the field say them independently.

**Silent.** The figures say nothing about a specific logic (LFP, ∃SO named nowhere); the field says nothing about the Tether. The bridge from "path/tree projection" to "LFP/∃SO" is the reader's inference and is kept as an inference, not a theorem.

**Conflicts, kept unaveraged.**
- **(C1) Static proof vs dynamic category.** Ouroboros (as audited in `owf_watson_loop.md`, appendix): P and NP are "dynamic categories", P vs NP a "historical and evolutionary variable", and "The 'solution' to P vs NP would therefore be an evolutionary event, not a mathematical proof." This directly challenges the premise that R has a static answer. The figures, by contrast, treat it as a complementarity statement with a collapse/completion shape (Fig 14 :145-147) - a static form. **Kept as a conflict.** Re-census: the anchor of R is the ground, and the ground for a mathematical question is a proof; an "evolutionary event" would be a change of the habitat, which Fig 11 :66 says is a *substitution*, not a resolution. So the Ouroboros reading is a claim about the habitat changing, not about the closure closing. It does not re-census R's anchor; it names a different question.
- **(C2) Is a logic for P reachable?** Gurevich: no. Grohe: unsure. The figures: open, with the *naive* universal reader excluded (Fig 14 :137-141) but not the whole class. **Kept.** Re-census: the disagreement is exactly which side of the duality is reachable, which is the thing the figures say is open. No census change; the conflict is the census.

---

## THE LEGO LIST (recursively narrowed)

Smallest pieces, each marked **HELD / OWED / UNREACHABLE**.

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | finite structures / graphs as the habitat (isomorphism-invariant) | **HELD** | Fig 14 :63-66; World (Gurevich's definition) |
| L2 | NP = ∃SO (the tree projection) | **HELD** (a proved theorem, banked) | Fig 14 :79-86; Fagin |
| L3 | P = LFP on ordered structures (the path projection) | **HELD** (proved) | Fig 14 :70-77; Immerman-Vardi |
| L4 | ORDER is an atom LFP cannot mint, ∃SO can | **HELD** as fact; **OWED** as why | Fig 6 :21-22; Simons, Wikipedia |
| L5 | LFP ⊊ P on unordered structures (parity) | **HELD** (a separation in hand) | Fig 14 :59-60; Kolaitis-Vardi via Lingenic |
| L6 | FO ⊊ LFP | **HELD** | Simons lecture |
| L7 | FPC ⊊ P (the CFI surplus is witnessed) | **HELD** as separation | Fig 8 :51; Pakusa et al. CSL 2016; Rossman |
| L8 | does ∃SO = LFP? (does the surplus exist?) | **OPEN** (the question) | Fig 8 :45-51; Fig 14 :145-147 |
| L9 | a logic capturing P over all finite structures | **UNREACHABLE by the class shown** (the naive universal reader); not proven absent | Fig 14 :137-141; Gurevich conjecture |
| L10 | self-certification of the answer from inside either logic | **UNREACHABLE in principle** | Fig 8 :37; Fig 14 :152 |
| L11 | the imported witness (a meta-theorem, a new frame) | **OWED** (the only mover) | Fig 6 :23; Fig 9 :19 |
| L12 | the price of negation (the universal negative) | **OWED**, cost open | Fig 14 :154-155; Fig 12 :136-137 |
| L13 | underivable-in-principle vs unreachable-at-budget for R | **OWED** (undecided) | Fig 8 :40-43 |
| L14 | the lineage / record of the proof | **HELD** as discipline; **OWED** as content | Fig 13 :127-130 |

**One sentence.** R is a complementarity question (L8) between a path instrument (L3) and a tree instrument (L2) over one habitat (L1), whose one known structural asymmetry is ORDER (L4), whose separations so far are witnessed surpluses (L5-L7), and whose verdict must be an imported, negation-priced witness (L11-L12) checked by a verifier that cannot produce it (L10) - with L8, L9 and L13 the load-bearing unfilled pieces.

---

## VERDICT (from the figures)

The descriptive-complexity question is a **complementarity question**: are the path reading (LFP) and the tree reading (∃SO) of the same finite web one instrument or two? The figures return a **shape, not a side**:

- The two are genuinely different instruments (order is an atom one can mint and the other cannot; FO ⊊ LFP; FPC ⊊ P by CFI) - so they are not trivially "one frame wearing two names."
- But that is not a verdict: shared atoms and observed separations are "one evidence pool," not a witness (Fig 14 :160-161; Fig 8 :51). The surplus is only proven where a property is exhibited outside a logic.
- The complete statement is **open**, with exactly two possible endings: a **collapse** (a composition holding both readings in one pass at preserved cost - a logic capturing P) or a **completion** (proven non-existence). See Fig 14 :145-147.
- Neither ending is readable from inside one instrument; the witness is always imported (Fig 14 :152; Fig 6 :23).

**Status: OPEN.** The figures agree with the field's "wide open." No side is returned.

- **Cost if wrong.** The effort of assembling a chain whose root import does not exist - and, for the world half, the cost of pursuing a logic for P if Gurevich's negative conjecture is right, or of abandoning it if it is wrong.
- **Undoable.** Yes. Every leg is priced and separable; nothing here is banked as proved. The separations (L5-L7) stay true whatever the verdict; only the reading of them changes.
- **Reversed by.** Any one of: an exhibited property in the surplus (fills L8 by witness, ending the duality on the separation side); a proof that LFP and ∃SO coincide (ending it on the collapse side); a canonical-order construction in polynomial time (L4, which the field marks as itself open and would supply a logic for P); or a classification showing R is underivable-in-principle (L13), which would complete the no-self-certification reading rather than answer R.

---

## SOURCES

**Figures (read this run):** `watson/FIGURES_TEXT.md` - Fig 3, 5, 6, 8, 9, 11, 12, 13, 14, the Operators table and the Symbols table (line-cited throughout).

**World - opened and read this run:**
- Wikipedia, "Descriptive complexity theory" (Fagin's theorem, ∃SO needs no order; the overview of characterisations).
- RWTH LICS notes, "Logical Characterisations of Complexity Classes" (Fagin 1974; Immerman 1982, Vardi 1982; LFP captures P on ordered structures).
- Simons Institute lecture notes, "Finite and Algorithmic Model Theory IV: Descriptive Complexity" (FP ⊋ FO; order not constructible inductively; the open question on canonical order; CFI separates FPC from P).
- Martin Grohe, "The Quest for a Logic Capturing PTIME" (RWTH LICS PDF) (Gurevich's question; the conjecture; "I am not sure if I share this conjecture").
- arXiv 1001.2572, "Fixed-Point Definability and Polynomial Time on Chordal Graphs and Line Graphs" (ar5iv/html) (Gurevich's definition of a logic; the conjecture implies a separation).
- Pakusa, Schalthöfer, Selman, "Definability of Cai-Fürer-Immerman Problems in Choiceless Polynomial Time", CSL 2016 (LIPIcs vol. 62) (CFI separates FPC from Ptime; the main benchmark).
- Benjamin Rossman, "Choiceless Polynomial Time, Counting and the Cai-Fürer-Immerman Graphs" (Cambridge PDF) (CPT expresses the CFI query; IFP+C does not).
- Blass, Gurevich, Shelah, "Choiceless Polynomial Time" (Microsoft Research PDF) (the question; the negative conjecture).
- arXiv 2002.03725, "Relativization of Gurevich's Conjectures" (ar5iv/html) (relativized forms).
- Lingenic Knowledge Base, "Fixed-Point Logic" (secondary; LFP ⊆ L^ω_∞ω via Kolaitis-Vardi; LFP ⊊ P unordered by parity; LFP = IFP Gurevich-Shelah 1986; Abiteboul-Vianu; Blass-Gurevich-Kozen 0-1 law).
- Leonardo Benicio, "Descriptive Complexity: Fagin's Theorem, Logic, and an Alternative to Turing Machines" (blog, 2019) (secondary; order-dependence; Abiteboul-Vianu).

**Named but not opened this run (not cited as evidence):** Fagin 1974; Immerman 1982; Vardi 1982; Cai-Fürer-Immerman 1992; Kolaitis-Vardi; Abiteboul-Vianu 1989; Gurevich 1988; Blass-Gurevich-Kozen 1985; Gurevich-Shelah 1986.
