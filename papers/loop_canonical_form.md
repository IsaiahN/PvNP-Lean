# The canonical-form room

The next room after `loop_green_separators.md`. That loop closed the green's separator map except one room: the **quotient / canonical form**, open "in the same sense iO is." This room takes that one room and runs a WATSON-Tether loop on it: is an efficient canonical form for equivalence classes available, and does it suffice for iO? Read-only: no builds, no record edits, no commits. No P = NP or P ≠ NP claim is made or implied anywhere, and no lower bound against any circuit class is attempted.

The figures are the arbiter (`watson/FIGURES_TEXT.md`, cited `Fig N :line`); the world only corroborates, and only sources actually opened this loop are quoted. Each field is kept separate; nothing is averaged across fields.

---

## QUESTION

Given a class of objects with an equivalence `≡` (circuits under functional equivalence; graphs under isomorphism), a **canonical form** is a map `γ` with

- `γ(C) ≡ C` (it returns a member of the class), and
- `C ≡ C′ ⇒ γ(C) = γ(C′)` (it is constant on the class, so equal forms iff equivalent).

The room asks three things, in order:

1. **Does an efficient canonical form exist?** The form always exists in unbounded time (the truth table, or the lexicographically first equivalent circuit). The question is whether a polynomial-time one does.
2. **Is the canonical-form question the same as the equivalence question?** For graphs: is canonization polynomial-time equivalent to isomorphism? For circuits: is a canonical form polynomial-time equivalent to an equivalence test?
3. **Does an efficient canonical form suffice for iO?** iO is the efficiency question for obfuscation: obfuscations of equivalent same-size circuits are indistinguishable. The prior room recorded the shape: sufficient condition, an efficiently computable canonical representation; necessary condition, an efficient equivalence check. This room decides whether "canonical form" is a *sufficient* door into iO, a merely *necessary* condition, or neither.

In effect terms: the reading is the function of the circuit; the fibre is the class of circuits computing it; the canonical form is a **witness** that names one member of the fibre; the equivalence test is a **filter** that says whether two members are in the same fibre. Fig 9 :60 is the rule for the room.

---

## DOMAIN CENSUS

**R, the reading.** Arity: the equivalence relation is binary at the pair level (`C ≡ C′`), but a canonical form is unary (`C ↦ γ(C)`) and a class is a set of unbounded arity. Symmetry: `≡` is symmetric (the identity bond: two names, one referent). Scale: circuit size `n`; the class is astronomically large (every circuit computing the same function, at every size), so the fibre is infinite and a canonical form must compress it to one representative.

**Domains (actors / currency / anchor):**

- **the class (the fibre)** - actors: all circuits computing one function / currency: the function / anchor: semantic identity (the truth table).
- **the canonical form `γ`** - actors: an algorithm / currency: one representative circuit / anchor: `γ(C) = γ(C′) ⇔ C ≡ C′`.
- **the equivalence test** - actors: a decider / currency: one bit / anchor: the function.
- **the obfuscator `O`** - actors: a PPT algorithm / currency: a program / anchor: functionality plus indistinguishability.
- **the adversary** - actors: a distinguisher / currency: advantage / anchor: a pair of equivalent same-size circuits.
- **the budget** - actors: time and output size / currency: polynomial / anchor: the efficiency clause.

Dependency order: circuit → function (class) → canonical form (if it exists) → equivalence test (implied by the form) → efficient canonical form (sufficient for best-possible) → iO. The separator is downstream of the reading: it exists only where the reading already returns something that fails to resolve (Fig 6 :32-35).

**The anchor.** The anchor is the function, not the circuit. A canonical form is an anchor only if it does not move when the notation moves: two equivalent circuits must get the same form. The equivalence test is a filter on the class; the canonical form is a witness for it.

---

## TETHER (primary, verbatim)

Read from `watson/FIGURES_TEXT.md`. Each quote is given with its figure line, then what it says here. Strain-tested per quote: none is stretched across a different quantity.

### Same substance, different arrangement; the notation cannot tell them apart

Fig 12 :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
Fig 12 :14 "the ingredients are recorded and the arrangement is not"
Fig 12 :15 "nothing downstream can tell them apart,"
Fig 12 :24 "and nothing consults the bond to find that out"
Fig 12 :25 "so a search enumerates every spelling"
Fig 12 :26 "and counts each one as a candidate"
Fig 12 :94 "The arrangement is the substance."
Fig 12 :95-96 "Two entries with an identical ingredient set are not variants of one thing. They are different things whose notation cannot tell them apart, and the difference is carried entirely by the bond. Two entries can share every ingredient and be inverses of one another."
Fig 12 :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

→ Here: the circuit syntax is the "ingredient set"; the function is the "substance." Two circuits with the same function are exactly "different things whose notation cannot tell them apart." A canonical form is the operation that consults the bond (the function) and returns one spelling for the substance. Fig 12 :24 is also the warning: the search over spellings does not consult the bond by itself - a search without an equivalence check "enumerates every spelling and counts each one as a candidate" (:25-26), which never terminates because the class is infinite.

### The bond is symmetric here, and symmetry decides what counts as one term

Fig 12 :65-69 "≡ identity two names, one referent yes substitute one for the other. Is anything lost? No."
Fig 12 :23 "this bond is symmetric, so the four are one term"

→ Here: functional equivalence is the symmetric identity bond. Canonicalization is the quotient by a symmetric bond: many spellings, one term. This is the figure's own statement of the quotient room.

### The arrangement is priced, not free

Fig 12 :42 "(k+1)·log₂(|atoms|+1)  +  (k−1)·log₂(|bonds|)"
Fig 12 :43 "one bond type costs nothing; seven cost 2.8 bits each"
Fig 12 :44 "→ the arrangement is priced or it is free"
Fig 12 :99 "A bond costs what it could have been, and nothing more."
Fig 12 :102 "Which is the same bargain as the term itself, one level in: Rissanen’s minimum description length applied to the relation rather than to the operands."
Fig 5 :26 "and then: does the new term cost less to state than the confusion it removes?"
Fig 5 :43-45 "The acceptance test is a bargain, not a threshold. A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. ... This is minimum description length, Rissanen 1978 ..."

→ Here: the canonical form is a *priced* arrangement, not a free one. The price is the choice it records among spellings. This is why "a canonical form exists" is trivial and "an efficient canonical form exists" is not: the existence form is free only because it is allowed to be exponentially large (the truth table); the efficient form must pay the bond.

### What is settled is usable, but settled is not sufficient

Fig 5 :70-72 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one. Whether a settled term can be composed over is a fact about how it composes, not about what it paid. So a system can hold terms it purchased and cannot use, and a library that grows is not a reach that grows."

→ Here: a canonical form that exists (the truth table is "settled") is not thereby usable at polynomial cost. Existence and efficiency are two conditions, and the room is about the second.

### The search is not canonical; the check is

Fig 14 :64-67 "THE WEB one discrete node space; one budget; one canonical check. No order, no single path through it: a web. No canonical order. No single path. The readings project it; none of them is it. (the mapping is a web, not a tree)"
Fig 14 :83 "The verifier is canonical; the search is not."
Fig 14 :85 "relational branching; existential over the branches; the verifier smooth, poly."
Fig 9 :29 "matching is a one-pass check, not a search"
Fig 9 :42 "→ narrowing gets you close, the ground decides"
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

→ Here: this is the sharpest line for the room. The *check* - given a candidate form, verify it is equivalent and compare - is canonical and cheap. The *search* for the form is not canonical and is not known cheap. "No canonical order" is exactly the statement that there is no preferred spelling to search toward. The canonical form must be computed, not found by enumeration: the class is not a sealed room.

### Underivable vs unreachable-at-budget

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40-41 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."

→ Here: "no efficient canonical form is known" is an *unreachable-at-this-budget* fact, not an *underivable* one. Nothing read this loop proves the efficient canonical form is impossible; the honest status is "not found, more search", not "go outside." This is the line that keeps the room open rather than closed negative.

### Cost is the open question

Fig 14 :147 "The reading-composition is legal and unbounded, and its cost is the open question."
Fig 14 :150-151 "R14-1 a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :139-140 "a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

→ Here: the canonical form is a composition of two readings (the function and the syntax) into one pass. Whether it can be held "at preserved cost" is exactly the open question, and the figure already names it. The witness is imported: no frame certifies its own canonical form.

### The lineage is the term; the reading discards it

Fig 13 :127-130 "The array cannot be checked by inspection, so the record is what makes it verifiable. Nothing about a composed term tells you, from looking at it, which route produced it or whether that route was available. ... A term carries the atoms it was built from and the bonds that joined them. That record is not documentation of the term. It is the term."
Fig 13 :131-134 "Which makes two different questions answerable, and the second is the one that is usually not. The first is provenance: how did this come to be, and from what. The second is decidability: given the library as it stands, could this have been reached at all."
Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."
Fig 10 :86 "Whoever is measured by a reading cannot own it."

→ Here: the canonical form is a *reading* of the class, not the class's whole record. The lineage (which circuit, which route) is kept in the record even when the canonical form is perfect. This is the figure's answer to the apparent tension with the world's "unique representation depending only on functionality" (below): the form is unique per function, and the lineage is a separate seat that the form does not own.

### Infinite reach, finite set

Fig 13 :116-118 "Six members, and no amount of arranging produces a seventh: a new member would have to be a new kind, and composition only ever rearranges the kinds already held. Meanwhile the arrangements over those six do not run out. So a frame can search without end and still not arrive: infinite effort inside a finite reach."
Fig 6 :21 "MINT composes inside the closure and can never add an atom."
Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

→ Here: the class of equivalent circuits is an infinite arrangement space over a fixed function. Enumeration never arrives. A canonical form is a finite description that selects one arrangement - and only an import (a different frame, here the world's algorithms) moves the wall.

### Independence: agreeing instruments are one pool

Fig 2 :31-32 "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are."
Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 14 :160-161 "R14-4 the readings never settle each other: agreement between two projections is one evidence pool, not a witness. The ground is the only closer, and it is corrected against separately."

→ Here: two canonical forms that agree are one pool unless they were derived independently. The obfuscator's output being a canonical form is one reading; the adversary's inability to separate is another. They must not be averaged.

**Strain test.** Every quoted line governs the quantity this room decides: the arrangement/quotient (Fig 12), the price of the arrangement (Fig 12, Fig 5), the canonical check vs the non-canonical search (Fig 14, Fig 9), existence vs efficiency (Fig 8, Fig 14 :147), and lineage vs reading (Fig 13, Fig 14 :58). No line is stretched across a different quantity. Where no figure line governs - specifically the zero-knowledge proof for equivalence, a world notion - that is reported below as a GAP, not delegated to the world as a verdict.

---

## WORLD (secondary, opened sources only)

Five sources were opened this loop (four searches, five opened pages; the cap is on searches). Each quote is verbatim from the opened page, with authors, venue and year.

**A. Graph canonization vs graph isomorphism: the equivalence is open.**
- "Graph canonization", *Wikipedia* (article, accessed this loop; the complexity section cites Arvind-Das-Köbler 2007 for the reduction): "Clearly, the graph canonization problem is at least as computationally hard as the graph isomorphism problem. In fact, graph isomorphism is even AC0-reducible to graph canonization. However, it is still an open question whether the two problems are polynomial-time equivalent." And the unsolved-problem box: "Is graph canonization polynomial-time equivalent to the graph isomorphism problem?" And: "A commonly known canonical form is the lexicographically smallest graph within the isomorphism class ... However, the computation of the lexicographically smallest graph is NP-hard." And: "In 2019, László Babai announced a quasi-polynomial-time algorithm for graph canonization".
- Predicts: **canonization ≥ isomorphism, and the converse reduction is open.** A canonical form solves isomorphism by comparing forms; an isomorphism test is *not* known to yield a canonical form. The canonical form is the priced object, not the free one: the naive lexicographic form is NP-hard.
- **Corroborates** Fig 12 :24 (the search does not consult the bond), Fig 9 :29 (checking is one-pass, searching is not), Fig 12 :44 (the arrangement is priced).

**B. Babai: quasipolynomial isomorphism, and canonical partitioning inside it.**
- L. Babai, "Graph Isomorphism in Quasipolynomial Time", arXiv:1512.03547 (STOC 2016): "We show that the Graph Isomorphism (GI) problem and the related problems of String Isomorphism (under group action) (SI) and Coset Intersection (CI) can be solved in quasipolynomial (exp((log n)^O(1))) time." And: "The algorithm builds on Luks's SI framework and attacks the barrier configurations for Luks's algorithm by group theoretic 'local certificates' and combinatorial canonical partitioning techniques. We show that in a well-defined sense, Johnson graphs are the only obstructions to effective canonical partitioning."
- Predicts: the isomorphism test is quasipolynomial; the algorithm's own tool is a *canonical partition*, i.e. it produces canonical structure as it goes. This does not give a polynomial-time canonical form.
- **Corroborates** Fig 14 :83 ("the verifier is canonical; the search is not"): Babai's algorithm makes the *partition* canonical while the branching search remains the non-canonical part.

**C. Canonical labeling is open, and canonization gives isomorphism in linear time.**
- O. Verbitsky, M. Zhukovskii, "Canonical Labeling of Sparse Random Graphs", STACS 2025 (LIPIcs vol. 327): "Given the labelings λG and λG′, it takes linear time to check whether G and G′ are isomorphic." And: "The existence of polynomial-time algorithms for testing isomorphism of two given graphs and, in particular, for producing a canonical labeling remain open." And: "Babai's breakthrough quasi-polynomial algorithm for testing graph isomorphism [7] was subsequently extended to a canonical labeling algorithm of the same time complexity [8]."
- Predicts: the *check* after a canonical labeling is linear; the *production* is open; quasipolynomial extends from GI to canonization.
- **Corroborates** Fig 9 :29 and Fig 14 :83. It also shows the asymmetry: canonization → isomorphism is easy, isomorphism → canonization is not known.

**D. Circuit equivalence is coNP-complete, and a normal form would be iO.**
- S. P. Jordan, "Strong equivalence of reversible circuits is coNP-complete", arXiv:1307.0836 (2013), NIST: "It is well-known that deciding equivalence of logic circuits is a coNP-complete problem." And: "Proving containment in coNP is easy; if two Boolean circuits are inequivalent then there exists an input on which their outputs differ, which serves as a concise, efficiently-verifiable proof of inequivalence." And: "one may wish to reduce a given logic circuit to a normal form dependent only on the function f:{0,1}^n→{0,1}^m that it implements. This would achieve indistinguishability obfuscation, as defined in [2],[3]."
- Predicts: the equivalence *test* for circuits is coNP-complete - an efficient test is not known, and a canonical form would give one (compare forms). The normal-form reduction is named as *achieving iO*, which is the world's corroboration that the canonical form is the sufficient side, not a side condition.
- **Corroborates** Fig 12 :94 (the arrangement is the substance: the normal form depends only on the function), Fig 9 :60 (the witness is what the filter cannot give).

**E. Best-possible obfuscation: canonical representation sufficient, SZK equivalence necessary, iO equivalent.**
- S. Goldwasser, G. N. Rothblum, "On Best-Possible Obfuscation", *Journal of Cryptology* 27:480-505 (2014; Springer, published 22 May 2013): "A sufficient condition for statistically best-possible obfuscation of a class of circuits is having an efficiently computable canonical representation, whereas a necessary condition is having a statistical zero knowledge proof for the equivalence problem." And (on the POBDD example): "The canonical representations of P and P′ are identical if and only if P and P′ compute the same functionality." And: "any best-possible obfuscator is also an indistinguishability obfuscator. For efficient obfuscators the definitions are equivalent (Proposition 3.5)."
- Predicts: **the canonical representation is the sufficient-condition side, not the necessary one.** An efficient canonical form gives statistically best-possible obfuscation, hence iO. The necessary condition is a statistical zero-knowledge proof for equivalence - a different, and not known to be stronger, target. So the canonical-form room *contains* a sufficient door into iO and is not identical to iO.
- **Corroborates** Fig 5 :70-72 (settled is not sufficient for usable), Fig 8 :40-41 (different conditions, different instructions), Fig 14 :147 (cost is the open question).

---

## TRIANGULATE

Each row: the figure verdict, then the world's contribution (corroborates / silent / conflicts). Each row is one evidence pool; rows are not averaged.

- **A canonical form exists; the efficient one is the open object.** Figures: Fig 12 :42-44 (priced or free), Fig 13 :116-118 (infinite reach), Fig 14 :147 (cost open). World: Wikipedia (lexicographic form NP-hard; Babai 2019 quasipolynomial canonization), Verbitsky-Zhukovskii (production open), Goldwasser-Rothblum (canonical rep sufficient, not known efficient for general circuits), Jordan (normal form would be iO). → **Triangulated; the world agrees and supplies the exact graph instance.**

- **Canonization is at least as hard as equivalence/isomorphism; the converse is open.** Figures: Fig 12 :24 ("nothing consults the bond"), Fig 9 :29 ("matching is a one-pass check, not a search"), Fig 14 :83 ("The verifier is canonical; the search is not"). World: Wikipedia ("graph isomorphism is even AC0-reducible to graph canonization. However, it is still an open question whether the two problems are polynomial-time equivalent"), Verbitsky-Zhukovskii (linear-time check after labeling), Jordan (equivalence coNP-complete; normal form would give an equivalence test). → **Triangulated: form → test is easy, test → form is open, in both the graph and circuit cases.**

- **The efficient canonical form is sufficient for iO, and not known necessary.** Figures: Fig 5 :70-72 (settled is one condition, usable another), Fig 8 :40-41 (two facts, two instructions), Fig 14 :150-151 (a composition at preserved cost would end the duality). World: Goldwasser-Rothblum (sufficient = efficient canonical representation; necessary = statistical ZK for equivalence; efficient best-possible ⇔ iO). → **Triangulated in shape; the world supplies the exact theorem.** No figure is contradicted: Fig 14 :150-151's "cost" is exactly the gap between the sufficient and necessary conditions.

- **The naive canonical form is the priced arrangement, not a free normal form.** Figures: Fig 12 :99 ("A bond costs what it could have been"), Fig 12 :102 (MDL applied to the relation). World: Wikipedia (lexicographically smallest is NP-hard), Goldwasser-Rothblum (POBDDs have an efficient canonical representation because OBDDs are uniquely minimal; general circuits do not), Jordan (circuit equivalence coNP-complete). → **Triangulated: the canonical form is priced by the choice among spellings, and only special classes make it cheap.**

- **Lineage vs reading: apparent tension, reconciled by the figure.** Fig 13 :127-130 says "That record is not documentation of the term. It is the term"; Goldwasser-Rothblum's canonical representation is "unique, depending only on the functionality." These are different seats: the canonical form is a reading of the class; the lineage is the record kept beside it. Fig 14 :58 already separates them: "the lineage is kept even when the copy is perfect." Fig 10 :86: "Whoever is measured by a reading cannot own it." → **No conflict after the figure's own split; recorded, not averaged.**

- **No source proves the efficient canonical form impossible.** Figures: Fig 8 :39 ("a search that finds nothing is never a proof of absence"), Fig 8 :40-41 (unreachable-at-budget ≠ underivable). World: every opened source states the problem as open; none gives a lower bound against canonization. → **The room is open, not closed negative. Triangulated.**

---

## THE LEGO LIST

Recursion to the smallest pieces. Each piece is one term, with a status: **HELD** (established), **OWED** (a term is missing; mint named), **UNREACHABLE** (a reading names it out of reach), **GAP** (no governing line or source).

| # | Piece | Status | Why (line / source) |
|---|---|---|---|
| 1 | `≡` is an equivalence relation; the class is the fibre | **HELD** | definition; symmetric identity bond, Fig 12 :65-69 |
| 2 | A canonical form exists in unbounded time (truth table / lex-first equivalent circuit) | **HELD** | Fig 12 :94 (arrangement is the substance); Jordan (normal form would be iO); prior room `loop_io_concrete_forms.md` records it PROVED (trivial) |
| 3 | The lexicographically smallest equivalent circuit is NP-hard to compute | **HELD** | Wikipedia (citing Babai-Luks 1983) |
| 4 | A canonical form yields an equivalence test (compare forms) | **HELD** | immediate; Fig 9 :29 |
| 5 | An equivalence test yields a polynomial-time canonical form | **OWED** - mint: *canonization-from-equivalence* | open for graphs (Wikipedia) and for circuits; lex-first search needs an exponential bound |
| 6 | Circuit equivalence is coNP-complete | **HELD** | Jordan 2013 |
| 7 | An efficient canonical representation ⇒ statistically best-possible obfuscation | **HELD** | Goldwasser-Rothblum |
| 8 | Efficient best-possible obfuscation ⇔ iO | **HELD** | Goldwasser-Rothblum (Proposition 3.5) |
| 9 | A statistical ZK proof for equivalence is necessary for statistically best-possible obfuscation | **HELD** | Goldwasser-Rothblum |
| 10 | A statistical ZK proof for circuit equivalence exists | **GAP** - no source opened this loop; no figure line governs ZK proofs | named target, not decided |
| 11 | An efficient canonical form for all circuits exists | **OWED** - mint: *the efficient canonical representative* | this is the room; not known |
| 12 | Graph canonization is polynomial-time equivalent to graph isomorphism | **OWED** - mint: *canonization-from-isomorphism* | open, Wikipedia; the reduction GI ≤ canonization is HELD |
| 13 | Graph isomorphism is AC0-reducible to graph canonization | **HELD** | Wikipedia |
| 14 | Quasipolynomial GI extends to quasipolynomial canonical labeling | **HELD** | Verbitsky-Zhukovskii STACS 2025; Wikipedia (Babai 2019 announcement) |
| 15 | The fibre is infinite; enumeration never exhausts it | **HELD** | definition; Fig 13 :116-118; Fig 9 :44 |
| 16 | The check is canonical; the search is not | **HELD** | Fig 14 :83; Fig 9 :29 |
| 17 | An efficient canonical form is UNREACHABLE | **not held** - the candidate reading is refused as a verdict | circuit equivalence being coNP-complete names the *search* expensive, not the *form* impossible; Fig 8 :39-41, Fig 9 :60 |

**Where it sits.** The smallest open pieces are #5, #10, #11, #12. #11 is the iO-sufficient door; #10 is the world's necessary target; #5 and #12 are the algorithmic equivalence questions (circuits and graphs). The pieces that are held (#1-#4, #6-#9, #13-#16) are exactly the definitional skeleton: a form exists, a form gives a test, the test is hard in general, the form suffices for iO, the graph check is easy after the form, and the search is not canonical.

**No piece is UNREACHABLE.** Nothing read this loop names the efficient canonical form out of reach. The distinction matters: UNREACHABLE is a verdict that needs a witness from outside (Fig 9 :19-20), and no opened source supplies one.

---

## VERDICT

**1. Is the canonical-form room open in the same sense iO is? Yes.**
Both are efficiency questions about an object that already exists in unbounded time. For iO: inefficient iO is trivial (canonical form / truth table), efficient iO is open. For the canonical form: an unbounded-time form exists (#2), a polynomial-time one is open (#11). For graphs: the form exists and is quasipolynomial (Babai 2019), a polynomial-time one is open, and whether it is equivalent to isomorphism is open (#12). The senses match: an efficient separator of a fibre that is already separable.

**2. Does an efficient canonical form SUFFICE for iO? Yes - it is the sufficient-condition side, not merely a necessary condition.**
Goldwasser-Rothblum: an efficiently computable canonical representation is sufficient for statistically best-possible obfuscation, and efficient best-possible obfuscation is equivalent to iO. So an efficient canonical form gives iO outright. This is stronger than "help": it closes the target.

**3. Is it NECESSARY? Not as far as the opened sources say.**
The necessary condition Goldwasser-Rothblum prove is a statistical zero-knowledge proof for the equivalence problem - a different target, and one not known to require a canonical form. So the honest shape is:

    efficient canonical form  ⇒  statistically best-possible  ⇒  iO  ⇔  efficient best-possible
    statistical ZK for equivalence  ⇐  statistically best-possible

with the left-to-right arrows held and the right-to-left ones open. The canonical form is a sufficient door, stronger than the necessary target, not the definition of iO.

**4. The room is at least as hard as iO, exactly as canonization is at least as hard as isomorphism.**
A canonical form gives an equivalence test (#4), so the form is at least as hard as the test; iO needs only the best-possible guarantee. The graph case is the same shape: GI is AC0-reducible to canonization, and the converse is open. In both cases the canonical form is the stronger object, never known weaker.

**One line:** the canonical-form room is open in the same sense iO is, and an efficient canonical form *suffices* for iO (the sufficient-condition side); it is not known to be necessary, since the necessary condition is a statistical ZK proof for equivalence - so the room contains iO's sufficient door, and it is not the whole of iO.

**Cost if wrong.** High. If iO is reachable more cheaply than through a canonical form (for instance through an SZK proof for equivalence), then aiming at the canonical form overpays - and Fig 6 :24 "A wrong atom costs more than starting from primitives" prices that. If, conversely, the canonical form is in fact necessary, then abandoning it would abandon the only known sufficient route.

**Undoable?** Yes. This is a choice of target, not a record edit: nothing here writes to the record, and the room can be re-entered from either side.

**Reversed by:**
- a polynomial-time canonical form for all circuits (closes #11 and gives iO);
- a statistical ZK proof for circuit equivalence (discharges #10, the necessary target, without a canonical form);
- a proof that iO exists but no efficient canonical form does (shows the sufficient door is not necessary - the room is strictly larger than the form);
- for graphs: a polynomial-time isomorphism algorithm without canonization, or a polynomial-time canonization algorithm, or a proof that the two are not equivalent (settles #12 either way);
- any witness that names the efficient canonical form UNREACHABLE (would move #17 from "not held" to a verdict; none was found).

Nothing here moves the ladder's legs. It refines the prior room's one open isomer: the quotient/canonical-form room is open in the same sense iO is, the canonical form is the sufficient side rather than the necessary one, and the efficient representative remains OWED.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line). Prior rooms: `PvNP-Lean/papers/loop_green_separators.md`, `PvNP-Lean/papers/loop_io_concrete_forms.md`, `PvNP-Lean/papers/loop_green_isomers.md`.

World (opened this loop):
- "Graph canonization", Wikipedia, https://en.wikipedia.org/wiki/Graph_canonization (complexity section, accessed 2026-12-15).
- L. Babai, "Graph Isomorphism in Quasipolynomial Time", arXiv:1512.03547 (STOC 2016), https://arxiv.org/abs/1512.03547 (abstract).
- O. Verbitsky, M. Zhukovskii, "Canonical Labeling of Sparse Random Graphs", STACS 2025, LIPIcs vol. 327, https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.75/LIPIcs.STACS.2025.75.html (introduction).
- S. P. Jordan, "Strong equivalence of reversible circuits is coNP-complete", arXiv:1307.0836 (2013), https://arxiv.org/html/1307.0836v1 (abstract and introduction).
- S. Goldwasser, G. N. Rothblum, "On Best-Possible Obfuscation", Journal of Cryptology 27:480-505 (2014), https://link.springer.com/doi/10.1007/s00145-013-9151-z (abstract and full text); earlier abstract at https://publications.csail.mit.edu/abstracts/abstracts07/goldwasser/goldwasser.html.

Named, not opened this loop (no quote attributed): statistical zero-knowledge proof systems for circuit equivalence; the POBDD/OBDD unique-minimum argument beyond the one sentence quoted; Babai's 2019 canonization announcement itself (only the Wikipedia statement about it and the STACS attribution were read).
