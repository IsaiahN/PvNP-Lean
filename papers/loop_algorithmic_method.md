# The algorithmic method through the WATSON loop

The question: **the algorithmic method** - Williams' route from faster SAT algorithms to circuit lower bounds (the NEXP ⊄ ACC⁰ proof and its descendants) - as an approach to P vs NP. Read-only run: no builds, no record edits, no commits. No P=NP or P≠NP claim is made or implied anywhere. The figures are the arbiter; the world only corroborates.

The Tether half was run against the figure text (`watson/FIGURES_TEXT.md`, citing `Fig N :line`); the World half against opened sources only, marked where what was read is an abstract or an excerpt rather than a full text. Nothing is averaged across the two halves.

---

## QUESTION

In effect terms: the algorithmic method proves, unconditionally, that a language in a *large uniform class* (NEXP, EXP^NP, NE, S₂E) is not computed by a family of circuits from a restricted class C - by exhibiting a satisfiability algorithm for C that beats brute force, then diagonalising against the assumption that C holds the big class. It evades

- **relativization**, because a SAT algorithm for C is a *uniform* algorithm, and the proof uses the circuit representation of an exponential-time computation (oracle access does not give you the algorithm);
- **natural proofs**, because the argument is not a "large constructive property" of functions: it is a meta-algorithm (a SAT solver) applied to the truth table, plus a diagonalisation - it does not exhibit a property that distinguishes a hard function from a random one.

What it has reached: NEXP ⊄ ACC⁰, NEXP ⊄ ACC⁰∘THR, NE/1 ∩ coNE/1 ⊄ ACC⁰, EXP^NP ⊄ ACC⁰[2^{n^{o(1)}}], and more since. What P vs NP needs is *NP ⊄ P/poly* (equivalently, a hard language in NP, since NP ⊆ P/poly would put every NP language in polynomial-size circuits). The method's current output is a lower bound for NEXP-type classes, and NP ⊄ P/poly is strictly stronger than NEXP ⊄ P/poly (the latter follows from the former). The gap is exactly the transfer from the diagonalised big class down to NP, plus a barely-nontrivial SAT algorithm for general circuits.

---

## DOMAIN CENSUS

**R** (the algorithmic method as a relation): arity 3 - a circuit class **C**, a SAT algorithm **A** for C, and a lower-bound statement **L** about a uniform class. Symmetry: A and L are *dual readings of one fact* (the algorithm is a filter over the same formulas the lower bound refuses), not interchangeable - one is a budget, the other a verdict. Scale: one circuit class at a time; the method scales by climbing classes, not by size.

Domains (actors / currency / anchor):

- **the circuit class C**: the gates (AND/OR/NOT/MODₘ/THR) / depth and size / a circuit family computing a language.
- **the SAT algorithm A**: the algorithm / time (actions) / the satisfiability of a formula - checkable, so it can be wrong.
- **the lower-bound statement L**: a language L ∈ NEXP / proof bits (description) / the diagonal contradiction with the nondeterministic time hierarchy.
- **the bridge** (the assumption NEXP ⊆ C): the reduction from a 2^n-time machine to a circuit / equivalence-checking / the easy-witness theorem.
- **the record**: lineage of circuit classes and of the algorithms that bought them.

Order by dependency (Fig 3): C → A → bridge → L → transfer → record.

---

## TETHER (primary, verbatim)

### The circuit class C - the reach
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 6 :21 "MINT composes inside the closure and can never add an atom."
Fig 6 :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
**RULING:** C is HELD as a parameter. Each new circuit class (ACC⁰ → ACC⁰∘THR → …) is an **import** of an atom, not a composition. The method's climb is an import sequence. [triangulated: two figures]

### The SAT algorithm A - the instrument
Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
Fig 6 :33-35 "Nobody specified a telescope from an account of Mars. A wandering point in the sky was already a reading, and every sharper instrument was built on the residual the last one produced. The question is not whether a sensor could exist. It is whether anything, at any resolution, is already returning something that fails to resolve. Where nothing is, there is no edge to extend from, and the search for a proto-instrument is a search for one that is already there."
**RULING:** For ACC⁰ the worse instrument exists - brute force at 2^n, plus the algebraic structure (Razborov-Smolensky) that gives the residual to improve on. HELD. For **general circuits / P/poly**, brute force returns the answer and *nothing fails to resolve*: there is no residual edge. The general CircuitSAT speedup is therefore **OWED (the named mint)** and, under the current instrument reading, **UNREACHABLE** - Fig 6 :35's "where nothing is, there is no edge to extend from" applies. This is a reading of the instrument, not a proof of impossibility: Fig 6 :37 "It tells a question that nothing could ever answer apart from one that is merely hard. It is not a rule about theory."

### The verdict L - filter vs witness
Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Fig 9 :17 "φ found: one composition that pays, proved inside"
Fig 9 :18 "φ* out of reach: nothing inside can prove that"
Fig 9 :19 "the witness is always imported"
Fig 9 :20 "→ \"it is not in here\" cannot be proved from inside"
**RULING:** The SAT algorithm is a **filter** (budget side). The method does *not* let it hand the verdict: the verdict is the time-hierarchy contradiction, and the algorithm is used only to check the equivalence of the guessed circuit inside that contradiction. Legal. But the witness for a lower bound is **imported** - here the import is the SAT algorithm from the algorithms frame. HELD for C = ACC⁰; OWED for C = P/poly. [triangulated: three figures]

### The closure / budget
Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40-42 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
**RULING:** Faster SAT algorithms are *search inside the closure*; they never add a circuit-class atom (Fig 8 :32). Whether the general CircuitSAT speedup is **underivable-in-principle** or **unreachable-at-budget** is **OWED (undecided)** - the same open classification the figures leave open elsewhere. And a failed search for it is never a proof of its absence (Fig 8 :39).

### The transfer - where the chain stops
Fig 3 :16-17 "reached, so its state can be read" / "not reached, so not assessable"
Fig 3 :18 "Where a given chain stops is a reading, never a property of the chain."
Fig 3 :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing."
**RULING:** The chain reaches link 3 (the objective: a lower bound) for NEXP vs C. It does **not** reach link 4 (a route to NP ⊄ P/poly). The transfer is **OWED**; a reading taken below the break is not assessable, not weak.

### The instrument's horizon
Fig 14 :117-118 "Contact does NOT resolve: (i) the below-union-horizon questions - a bigger instrument finding nothing is indistinguishable from a trace it still cannot reach; one case closes, the other only stays open (the hard problem is about source)"
Fig 14 :123 "(a) below the union horizon: time present but unmeasurable - a bigger instrument finding nothing is indistinguishable from a trace it cannot reach"
**RULING:** This is the sharpest figure line for the P vs NP limit. A *bigger* SAT algorithm returning nothing for general circuits cannot be told apart from a trace it cannot reach. The method's failure mode and its success mode are indistinguishable from inside. UNREACHABLE under the current reading; the classification is OWED.

### Progress per handoff
Fig 7 :26 "progress per handoff: R = h² × S"
Fig 7 :37-39 "Progress per handoff has two factors. Zero either and the chain runs in place: the bracket's fidelity across the handoff / the ground's pressure on the room"
**RULING:** h² = the fidelity of the SAT algorithm across the handoff (does its answer track satisfiability); S = the ground's pressure (the hierarchy contradiction). For ACC⁰ both are nonzero. For general circuits h² is the missing factor - the chain runs in place. [triangulated: Fig 7, Fig 9]

### The two currencies
Fig 12 :125-127 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds."
Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it."
**RULING:** The SAT algorithm is priced in **actions** (time); the lower bound is priced in **bits** (description). The method is precisely an exchange between the two. The exchange rate - how much circuit-class reach one action of SAT speedup buys - is **OWED**. [single-source on the rate]

### Infinite effort, finite reach
Fig 13 :113-114 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and their bonds already span."
Fig 13 :118 "still not arrive: infinite effort inside a finite reach."
Fig 13 :134-135 "Unreachable is a verdict here, not a silence, It cannot say which primitive is missing, because naming it would mean already holding it."
**RULING:** More SAT speedups are more arrangements; the reach is the circuit class. The method can report that the P vs NP step is out of reach, but cannot name the missing primitive - naming it would be holding it.

---

## WORLD (secondary, opened sources only)

- **Williams, "Nonuniform ACC Circuit Lower Bounds", JACM 2014 (CCC 2011)** (abstract read): "NEXP, the class of languages accepted in nondeterministic exponential time, does not have nonuniform ACC circuits of polynomial size." Also "E^NP, the class of languages recognized in 2^{O(n)} time with an NP oracle, doesn't have nonuniform ACC circuits of 2^{n^o(1)} size." → Predicts: ACC⁰ is HELD. Corroborates.
- **Williams, "Thinking Algorithmically About Impossibility", CSL 2015** (text read via search excerpt): Theorem 2.1: "Suppose for all polynomials p, satisfiability of circuits with n inputs and p(n) size is decidable in O(2^n/n^10) time. Then NEXP ⊄ P/poly. That is, there are functions computable in nondeterministic exponential time that do not have polynomial-size circuits." And the three unconditional results: "NEXP does not have so-called ACC0 circuits of polynomial size [28], NE/1 ∩ coNE/1 (a potentially weaker class) does not have ACC0 circuits of polynomial size [25], and NEXP does not have ACC0 circuits of polynomial size, augmented with a layer of neurons (linear threshold gates) that connect directly to the inputs [27]." → Predicts: the P/poly step is exactly the general CircuitSAT mint; the class climb is import. Corroborates.
- **Santhanam, "Ironic Complicity: Satisfiability Algorithms and Circuit Lower Bounds", ECCC TR12-084 (2012)** (abstract read): "Williams' proof that NEXP ⊄ ACC0 ... proceeds via a new algorithm for ACC0-SAT beating brute-force search. His result exploits a formal connection from non-trivial SAT algorithms to circuit lower bounds." → Corroborates the mechanism (action price → bit price).
- **Chen, Hirahara, Ren, "Symmetric Exponential Time Requires Near-Maximum Circuit Size", STOC 2024 / JACM (arXiv:2309.12912)** (abstract read): "there is a language in S₂E/1 ... with circuit complexity at least 2^n/n." And: "Our proofs relativize." → A near-maximum circuit lower bound, but **relativizing** - so it is *not* the algorithmic method and says nothing about P/poly. It is a surplus from another frame (range avoidance), not a corroboration or conflict for this method. Marked SILENT for the method, and a candidate IMPORT (Fig 8 :45-46 "Two frames together reach what neither reaches alone").
- **Santhanam, "An Algorithmic Approach to Uniform Lower Bounds", ECCC TR23-028 (2023)** (abstract read): "non-trivial algorithmic solutions to certain tasks from this family imply frontier uniform lower bounds such as ``NP is not in uniform ACC^0'' ... the most general versions of our sampling tasks have implications for central open problems such as NP vs P and PSPACE vs P." And: "we give evidence that a version of our approach for uniform circuits is necessary in order to separate NP from P or PSPACE from P." → The transfer piece is OWED but being worked, and only in the **uniform** setting. Corroborates the OWED reading; silent on non-uniform P/poly.
- **Arteche, Khaniki, Pich, Santhanam, "From Proof Complexity to Circuit Complexity via Interactive Protocols", ICALP 2024** (excerpt read): "if one unconditionally establishes the implication ``if S is not polynomially bounded, then NP ⊄ P/poly'' for a concrete proof system S, then the breakthrough separation NP ⊄ SIZE[n^k], for every fixed k (and NEXP ⊄ P/poly) follows!" → The transfer cannot be had for free: it would already yield NEXP ⊄ P/poly. Corroborates the barrier reading.
- **Williams, "Self-Improvement for Circuit-Analysis Problems", STOC 2024** (abstract read): "We prove a 'self-improving' (or 'bootstrapping') theorem for Circuit-SAT ... solving one of these problems faster for 'large' circuit sizes implies a significant speed-up for 'smaller' circuit sizes." → The instrument's improvement mechanism is real and bootstraps; it does not remove the need for an initial nontrivial algorithm.

Not opened, named plainly: the full texts of Williams 2014, Williams 2015, Santhanam 2012/2023, Chen-Hirahara-Ren 2024, Arteche et al. 2024 - only their abstracts/excerpts were read. No source was quoted that was not reached.

---

## TRIANGULATE

- **The method reaches lower bounds for classes with efficient SAT algorithms, not for P/poly.** Figures: Fig 6 :32-35 (instrument edge), Fig 8 :32 (search adds no atom), Fig 9 :17-20 (verdict vs import). World: Williams 2014/2015. → **Triangulated between the halves.**
- **The general CircuitSAT speedup is the load-bearing mint.** Figures: Fig 6 :35 (no edge), Fig 14 :117 (below the horizon). World: Theorem 2.1 of CSL 2015 is *exactly* this hypothesis for NEXP ⊄ P/poly. → **Triangulated.**
- **The transfer from NEXP to NP is OWED.** Figures: Fig 3 :17-18, :22-23 (not reached, not assessable). World: Santhanam 2023 does it only uniformly and conditionally; Arteche et al. 2024 show a non-uniform version would already give NEXP ⊄ P/poly. → **Single-source in the figures (Fig 3), corroborated by the world.** This is the weakest-supported link and the one P vs NP turns on.
- **Underivable vs unreachable for general CircuitSAT: undecided.** Fig 8 :40-43 says the two issue different instructions; nothing here decides which. World: silent - no one has an algorithm or an impossibility. → **Kept as a gap.**
- **The relativizing S₂E lower bound.** Does not conflict with the method (different instrument, different class, relativizes). It is a Fig 8 surplus: its closure differs, and it describes a residual shape (near-maximum circuit complexity) that the algorithmic frame cannot reach. → **Surplus, not conflict; a candidate import, not a verdict.**
- **A strain, recorded not resolved:** Fig 9 :60 forbids a filter handing a verdict. The method is legal only because the filter sits inside a hierarchy contradiction. If at any future step the SAT algorithm itself were the witness, the verdict would be illegitimate. No current step does this.

---

## THE LEGO LIST (recursively narrowed)

| # | Piece | State | Governed by |
|---|---|---|---|
| L1 | the circuit class C (the reach) | HELD as parameter; each class is an IMPORT | Fig 6 :22, :26 |
| L2 | a nontrivial SAT algorithm for C | HELD for ACC⁰, ACC⁰∘THR, …; **OWED (the mint)** for general circuits / P/poly | Fig 6 :32-35 |
| L3 | the indirect-diagonalisation schema (assume NEXP ⊆ C → contradiction) | HELD | Fig 7 :26; Fig 8 :34-37 |
| L4 | NEXP ⊄ C for a fixed C | HELD (several C) | Fig 9 :17 |
| L5 | NEXP ⊄ P/poly | OWED; its cost is L2 for general circuits | Fig 6 :35; Fig 8 :40-43 |
| L6 | the hard language moved from NEXP down to NP | OWED; **UNREACHABLE under the current reading** (the chain stops at link 3) | Fig 3 :17-18, :22-23 |
| L7 | NP ⊄ P/poly (what P vs NP needs) | OWED; not reached | Fig 3 :17; Fig 9 :18 |
| L8 | non-relativisation / non-naturalness of the argument | HELD (uses a uniform SAT algorithm, not a function property) | Fig 8 :56-57 |
| L9 | the Pich-Santhanam-style barrier on the transfer | a CONSTRAINT (would already give NEXP ⊄ P/poly) | Fig 6 :24 |
| L10 | the near-maximum S₂E lower bound (relativizing, range avoidance) | HELD as fact in another frame; an IMPORT candidate, not the method | Fig 8 :45-46 |
| L11 | underivable-in-principle vs unreachable-at-budget for general CircuitSAT | OWED (undecided) | Fig 8 :40-43; Fig 14 :117 |
| L12 | the exchange rate between SAT actions and lower-bound bits | OWED | Fig 12 :125-130 |
| L13 | the lineage of circuit classes and their algorithms | HELD as discipline | Fig 13 :113-118 |
| L14 | below-union-horizon indistinguishability of failure and success | UNREACHABLE under the current reading (a limit, not a step) | Fig 14 :117-118, :123 |

**One sentence:** the algorithmic method is a legal, non-relativising exchange of an action price (SAT speedup) for a bit price (a circuit lower bound) that has bought NEXP-type lower bounds by importing circuit-class atoms (L1) and improving an instrument that already returned something (L2); to reach P vs NP it must still mint a barely-nontrivial SAT algorithm for general circuits (L2), which would give NEXP ⊄ P/poly (L5) but not NP ⊄ P/poly, and must then move the hard language to NP (L6) - a link the chain does not reach (L7), guarded by a barrier (L9), with its failure indistinguishable from its success from inside (L14). L2, L6, L11 and L12 are the load-bearing unfilled pieces.

---

## VERDICT (from the figures)

The algorithmic method is HELD as a real approach up to NEXP-type circuit lower bounds, and the P vs NP step is OWED - the named mint is a barely-nontrivial SAT algorithm for general circuits, and the transfer to NP - and UNREACHABLE under the current instrument reading, because general CircuitSAT has no instrument edge already failing to resolve (Fig 6 :35) and a bigger instrument finding nothing cannot be distinguished from a trace it cannot reach (Fig 14 :117). The figures do not say P vs NP is unanswerable: Fig 6 :37 "It tells a question that nothing could ever answer apart from one that is merely hard. It is not a rule about theory." They say this *instrument* cannot carry it without a new import.

- **Cost if wrong:** the effort of climbing a chain whose root import (general CircuitSAT) may not exist; Fig 6 :24 "A wrong atom costs more than starting from primitives." Fig 7 :37-39: if h² = 0 the chain runs in place.
- **Undoable:** yes. Every leg is priced and separable, and nothing here is banked as proved. The method's results are theorems; the approach's extension is not.
- **Reversed by:** an exhibited O(2^n/n^{ω(1)}) algorithm for general CircuitSAT (L2 fills, L5 follows); a transfer/magnification from NEXP lower bounds to NP lower bounds (L6 fills); or a proof that general CircuitSAT is underivable-in-principle (L11 closes, and Fig 8 :41 says "go outside"). Each reverses the current reading; none is in hand.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line).

World (read: abstracts or excerpts only, as marked above):
- R. Williams, "Nonuniform ACC Circuit Lower Bounds", JACM 2014 (CCC 2011), https://dl.acm.org/doi/10.1145/2559903
- R. Williams, "Thinking Algorithmically About Impossibility", CSL 2015, https://drops.dagstuhl.de/storage/00lipics/lipics-vol041-csl2015/LIPIcs.CSL.2015.14/LIPIcs.CSL.2015.14.pdf
- R. Santhanam, "Ironic Complicity: Satisfiability Algorithms and Circuit Lower Bounds", ECCC TR12-084, 2012, https://eccc.weizmann.ac.il/report/2012/084
- L. Chen, S. Hirahara, H. Ren, "Symmetric Exponential Time Requires Near-Maximum Circuit Size", STOC 2024 / JACM, arXiv:2309.12912, https://arxiv.org/abs/2309.12912
- R. Santhanam, "An Algorithmic Approach to Uniform Lower Bounds", ECCC TR23-028, 2023, https://eccc.weizmann.ac.il/report/2023/028
- N. Arteche, E. Khaniki, J. Pich, R. Santhanam, "From Proof Complexity to Circuit Complexity via Interactive Protocols", ICALP 2024, https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2024.12
- R. Williams, "Self-Improvement for Circuit-Analysis Problems", STOC 2024, https://dl.acm.org/doi/10.1145/3618260.3649723
