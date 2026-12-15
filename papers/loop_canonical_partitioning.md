# The canonical-partitioning room

The next room after `loop_canonical_form.md` and `loop_szk_equivalence.md`. The canonical-form room left the efficient circuit representative OWED; the SZK room showed the necessary target is collapse-conditional for general circuits. Both rooms returned the same guard: the canonical-form room is SPENT for another pass on the same closure, and the instruction is to move to IMPORT. This room runs the named outward import: **Babai's combinatorial canonical partitioning** (individualization-refinement, the Design Lemma, Split-or-Johnson), the method that gives graphs a canonical form in quasipolynomial time, imported into the circuit canonical-form room.

The frame type under test is a **structural decomposition into invariant blocks**. The predicted shape of R is **circuit equivalence classes with an invariant block decomposition the way graphs have one**. The candidate import is **Babai's canonical partitioning as the decomposition rule**.

Read-only: no builds, no record edits, no commits. No P = NP or P ≠ NP claim is made or implied anywhere, and no lower bound against any circuit class is attempted.

The figures are the arbiter (`watson/FIGURES_TEXT.md`, cited `Fig N :line`); the world only corroborates, and only sources actually opened this loop are quoted. Each field is kept separate; nothing is averaged across fields.

---

## QUESTION

Given a class of objects with an equivalence `≡`, a **canonical form** is a map `γ` with `γ(C) ≡ C` and `C ≡ C′ ⇒ γ(C) = γ(C′)`. This room asks a narrower question than the prior canonical-form room:

> Can Babai's combinatorial canonical-form method be imported into the circuit canonical-form room?

Stated per the import rules:

- **the frame type**: a structural decomposition into invariant blocks.
- **the predicted shape of R**: circuit equivalence classes with an invariant block decomposition the way graphs have one.
- **the candidate import**: Babai's canonical partitioning as the decomposition rule.

What the candidate import actually is, precisely: Babai's algorithm solves Graph Isomorphism and the related **String Isomorphism under group action (SI)**. Its combinatorial engine refines a partition of the permutation domain into blocks invariant under the group action, individualizes a point when refinement stalls, and invokes Split-or-Johnson when the obstruction is a Johnson scheme. The output is a **canonical partition** (and, extended, a canonical labeling). The three ingredients are: (i) a group acting on a set, (ii) a refinement that is invariant under that group, (iii) a case analysis whose only obstruction is Johnson.

So the import succeeds or fails on one structural question: **does a circuit equivalence class present a group action with an invariant block decomposition?** If it does, canonical partitioning is the decomposition rule. If the group is smaller than the class, the decomposition is a refinement and not a canonical form.

---

## DOMAIN CENSUS

**R, the reading.** Arity: the equivalence relation is binary at the pair level (`C ≡ C′`), a canonical form is unary (`C ↦ γ(C)`), and an equivalence class is of unbounded arity. Symmetry: `≡` is symmetric (the identity bond, Fig 12 :65-69). Scale: circuit size `n`; the class of circuits computing one function is infinite, and a canonical form must compress it to one representative. The description that matters, in the figures' own terms, is Fig 9 :22: "arity · symmetry · scale".

**Domains (actors / currency / anchor):**

- **the equivalence class (the fibre)** - actors: all circuits computing one function / currency: the function / anchor: semantic identity (the truth table).
- **the circuit DAG (syntax)** - actors: gates and wires / currency: a fanin structure / anchor: the directed acyclic relation.
- **the automorphism group of the DAG** - actors: permutations of inputs and gates that preserve the DAG / currency: one group element / anchor: the DAG is unchanged.
- **the canonical partition** - actors: a refinement procedure / currency: a partition of the DAG's nodes / anchor: invariance under the group.
- **the graph frame (Babai SI)** - actors: a group plus a string / currency: a canonical partition or labeling / anchor: orbit equality under the group action.
- **the function** - actors: none (it is the anchor) / currency: the truth table / anchor: itself.
- **the budget** - actors: time / currency: quasipolynomial in the permutation-domain size `N` / anchor: `N`.

**Dependency order.** Two tracks that share the syntax and part at the anchor:

    circuit → DAG → Aut(DAG) → canonical partition → canonical DAG     (the structural track)
    circuit → function → equivalence class → canonical function        (the semantic track)

The first track is a group-action problem and the second is a semantic one. Fig 6 :28-31 governs how they are read: "Which makes reachability two questions, not one. The instruments are opposed. / inward: is our representation adequate to hold it? ... outward: does another frame already hold it? ... Run them as two tracks, and never read one against the other."

**The anchor.** The function, not the circuit. A canonical form is an anchor only if it does not move when the notation moves. The DAG's automorphism group is an anchor for *syntax*: it does not move when the circuit is relabelled. It does move - indeed it fails to see - when the circuit is rewritten to an equivalent one. The question is which anchor Babai's decomposition serves.

---

## TETHER (primary, verbatim)

Read from `watson/FIGURES_TEXT.md`. Each quote is given with its figure line, then what it says here. Strain-tested per quote.

### The arrangement is the substance, and a decomposition records an arrangement

Fig 12 :5 "A set of ingredients is not one. The bond is the rest of the information, and it is the half nothing was recording."
Fig 12 :14-17 "the ingredients are recorded and the arrangement is not / nothing downstream can tell them apart, / and nothing signals that anything was lost / → the parts are not the thing"
Fig 12 :94 "The arrangement is the substance."
Fig 12 :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

→ Here: a structural block decomposition is an *arrangement*. Babai's canonical partition records the arrangement of the syntax - which gate sits in which block - and that is real information the flat gate list does not carry. But the circuit's substance is the function, and the decomposition is a statement about the DAG, not about the function. Fig 12 :14-17 is the exact warning: the arrangement is recorded, and "nothing downstream can tell them apart" is what happens when the arrangement recorded is the wrong one. A canonical partition of the DAG can be perfectly canonical and still fail to distinguish two equivalent circuits, because their difference is not an arrangement of gates - it is a difference of function.

### Symmetry decides what counts as one term - and the size of the symmetry is the whole question

Fig 12 :23 "this bond is symmetric, so the four are one term"
Fig 12 :24 "and nothing consults the bond to find that out"
Fig 12 :71 "Symmetry decides whether an arrangement is a new thing."
Fig 12 :72-74 "Under a symmetric bond, k operands have k! spellings and one term, so a code that charges for the sequence overcharges by log₂(k!) while the bond term undercharges. Both wrong, in opposite directions, and only one is usually noticed. Under an ordered bond, different orders are different terms, and charging for the sequence is correct."

→ Here: this is the governing law for Babai's method. Individualization-refinement is the exploitation of symmetry: the blocks are the orbits, and the canonical form is one representative per orbit. Fig 12 :71 says the *symmetry* decides what is one thing. If the group is the DAG's automorphism group, the orbits are structural classes, and equivalent circuits that are not DAG-isomorphic are *not* one term under that bond. Fig 12 :24 is the sharp edge: "nothing consults the bond to find that out" - the refinement consults the group action, not the function. Canonical partitioning is therefore exactly as good as the group it runs under, and no better.

### The level decides what is irreducible; there is no bottom

Fig 12 :103-106 "Composition is recursive, and the level decides what is irreducible. A settled molecule becomes an atom for whatever composes over it. So irreducible is a fact about a level and never about the world, and there is no bottom for the same reason Figure 4 says there is no top: the transform between levels is lossy, and the level a composition lands on remakes it. Which is why a system that cannot settle has one level however large its library. Nothing composes over what was never admitted as a part."
Fig 13 :110-112 "And each composition becomes an atom for whatever composes over it. A settled composition enters the library as a term, and is then an operand like any other. Which puts it under the same two rules as everything else: composition never leaves the closure it started in, and only an import moves that wall."
Fig 14 :210-212 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it. ... A reading of a reading is a reading; there is no bottom and no top, and the composition of readings is itself read, at the next level, by the same six."

→ Here: the recursive decomposition of a circuit into blocks is legitimate and it never reaches a semantic base case. A block becomes an atom at the next level *only if it is settled* - and settling a block means knowing its function, which is the original problem at smaller scale. The decomposition narrows size but not the question: at the bottom is a single gate, whose function is trivial, but the composition of canonically-named blocks is not canonical, because the *bonding of the blocks* is a new arrangement with its own symmetry. This is the difference from the graph case. For graphs, a discrete partition is a labeling and two graphs are isomorphic iff their canonical labelings agree; the recursion bottoms out in a combinatorial base case. For circuits, a discrete structural partition is a canonical DAG, and two equivalent circuits can have different canonical DAGs. The recursion has no semantic base case because "the level a composition lands on remakes it."

### Import: source gate, shadow test, and the direction of the atom

Fig 6 :11-14 "IMPORT / source gate: provenance / shadow test: explains a gap / the only operator that moves the wall"
Fig 6 :21-23 "MINT composes inside the closure and can never add an atom. / NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure. / No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :24-25 "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives. / An import adds no atom to the world."
Fig 6 :28-31 "Which makes reachability two questions, not one. The instruments are opposed. / inward: is our representation adequate to hold it? The instrument extends access. Fails by refining forever on an axis that cannot carry it. Sharpen in our own terms. / outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms. / Neither answer tells you much about the other. Run them as two tracks, and never read one against the other."

→ Here: the import passes the source gate - Babai's canonical partitioning is a real atom from a live peer, with provenance (STOC 2016). The shadow test is the one that decides: does it explain the circuit gap? The gap is "an efficient canonical representative for functional equivalence." The atom explains a *different* gap: "a canonical form for a group-action quotient." Fig 6 :24 prices the mismatch: an import from the graph frame is debited against that frame's independence, and a wrong atom costs more than starting from primitives. The inward and outward instruments are opposed and must not be read against each other: the structural track ("is our DAG representation adequate?") will succeed, and that success says nothing about the semantic track ("does the function's class have a canonical block decomposition?").

### The surplus exists only where the closures differ, and must be aimed at a described residual

Fig 8 :19 "closures differ, so a surplus exists"
Fig 8 :29-30 "low overlap: B does not draw on A's evidence / underivable, and searchable"
Fig 8 :46 "Composition crosses the boundary between them, and that surplus is where imports live."
Fig 8 :52-53 "Residual first, frame second. / The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."
Fig 8 :56 "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

→ Here: the graph frame and the circuit frame do have a surplus - the graph frame holds canonization-under-group-action and the circuit frame does not. That surplus is exactly the import. But Fig 8 :52 orders the work: residual first. The residual must be described before the frame is chosen, or "any frame you pick will seem to fit" (Fig 9 :27-28). The residual here is not "canonical form" in the abstract - that would make the graph frame look like a fit by overlap alone, and Fig 8 :29 warns that high overlap means one frame wearing two names. The residual is "canonical form for a *semantic* equivalence whose class is not an orbit of the circuit's structural symmetry." Against that description, the graph frame's atom is adjacent but not identical. And Fig 8 :56 is the honest scope: the triangulation procedure is a known-cases fit, not a tested-forward theorem.

### Residual described first; filters are not verdicts

Fig 9 :21-26 "R, described / arity · symmetry · scale / the frame whose / closure predicts it / one lookup / R's own predicates name the habitat that holds φ*"
Fig 9 :27-29 "describe it before you go looking, or / any frame you pick will seem to fit / matching is a one-pass check, not a search"
Fig 9 :60 "Use filters for the budget and witnesses for the verdict."

→ Here: R's own predicates are arity (binary at the pair, unbounded at the class), symmetry (the identity bond), scale (`n`). The frame whose closure predicts that is the graph frame *only if* the symmetry is a group action on a polynomially-sized set. That is the predicate that fails. And Fig 9 :60 separates what a canonical partition would be: a filter for the budget (it prunes the search) from a witness for the verdict (it proves the class). Babai's canonical partition is a canonical *filter*; the verdict that two circuits are equivalent still needs the function.

### One canonical check, no canonical order; cost is open

Fig 14 :64-69 "one discrete node space; one budget; / one canonical check. No order, no / single path through it: a web. / No canonical order. No single path. / The readings project it; none of them / is it. (the mapping is a web, not a tree)"
Fig 14 :82-83 "The verifier is canonical; the search is not."
Fig 14 :130 "The readings are jointly covering and individually manifesting; the arrangement selects which manifests."
Fig 14 :147 "The reading-composition is legal and unbounded, and its cost is the open question."
Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

→ Here: this room is a reading-composition - the structural reading and the semantic reading held in one pass - and Fig 14 :147 says its cost is exactly the open question. Babai's method is one reading: it gives a canonical order *relative to a group*. Fig 14 :67 says there is no canonical order in the web itself; the group supplies one. If the circuit's symmetry does not supply one, the other reading must, and that is the function - the witness that "is always imported" (:152). Fig 14 :83 is the precise place Babai's method sits: the verifier (the partition refinement) is canonical, the search (individualization branching) is not, and Johnson is the only obstruction to that search.

### Infinite reach, finite set

Fig 13 :116-118 "Six members, and no amount of arranging produces a seventh: a new member would have to be a new kind, and composition only ever rearranges the kinds already held. Meanwhile the arrangements over those six do not run out. So a frame can search without end and still not arrive: infinite effort inside a finite reach."

→ Here: the equivalence class is an infinite arrangement space over one function. A canonical partition of the DAG is an arrangement of the *syntax*; the arrangements of the syntax do not run out either, and refining them never produces the function as a new block. The block decomposition is an arrangement over the held kinds, and the function is not one of the held kinds - it is the anchor.

**Strain test.** Every quoted line governs a quantity this room decides: the arrangement versus the substance (Fig 12), the symmetry that decides term identity (Fig 12), the level and no-bottom recursion (Fig 12, Fig 13, Fig 14), the source gate and shadow test of an import (Fig 6), the surplus and its aiming (Fig 8), residual-first and filter-versus-verdict (Fig 9), the cost-open reading-composition (Fig 14), and the infinite arrangement space (Fig 13). No line is stretched across a different quantity. Where no figure line governs - Babai's actual algorithm, the circuit-isomorphism complexity, the NPN quotient - that is reported below as WORLD, not delegated to the figures as a verdict.

---

## WORLD (secondary, opened sources only)

Five searches were run this loop (the cap), and five pages were opened and are quoted verbatim with authors, venue and year where the page gives them. PDF-only results were not opened and are named at the end rather than quoted.

**A. Babai: canonical partitioning lives inside a group action.**
- L. Babai, "Graph Isomorphism in Quasipolynomial Time", arXiv:1512.03547 (STOC 2016), abstract: "We show that the Graph Isomorphism (GI) problem and the related problems of String Isomorphism (under group action) (SI) and Coset Intersection (CI) can be solved in quasipolynomial (exp((log n)^O(1))) time." And: "The algorithm builds on Luks's SI framework and attacks the barrier configurations for Luks's algorithm by group theoretic 'local certificates' and combinatorial canonical partitioning techniques. We show that in a well-defined sense, Johnson graphs are the only obstructions to effective canonical partitioning."
- Predicts: the decomposition rule is defined *relative to a group action on a permutation domain*, and its obstruction theory is about that action. It is not a general rule for an arbitrary equivalence relation.

**B. The graph method, in detail: individualization-refinement and canonical labeling.**
- J. Kun, "A Quasipolynomial Time Algorithm for Graph Isomorphism: The Details", Math ∩ Programming (blog, 2015-11-12), notes on Babai's 2015 Chicago lecture: "The analogy that Babai used, which goes back to graphs, is the following. If you have a graph X and you want to know its automorphisms, one thing you can do is to partition the vertices by degree. You know that an automorphism has to preserve the degree of an individual vertex, so in particular you can break up the assumption that Aut(X) = Sym(V) into the fact that Aut(X) must be a subgroup of the product of the symmetry groups of the pieces of the partition; then you recurse." And: "The central graph-theoretic picture is that of 'individualizing' a vertex by breaking it off from an existing equitable partition, which then breaks the equitable partition structure so you need to do some more (polytime) work to further refine it into an equitable partition again. But the point is that you can take all the vertices in a block, pick all possible ways to individualize them by breaking them into smaller blocks. If you traverse these possibilities in a canonical order, you will eventually get down to a partition of singletons, which is your 'canonical labeling' of the graph. And if you do this process with two different graphs and you get to different canonical labelings, you had to have started with non-isomorphic graphs." And: "The main combinatorial lemma that Babai proves to avoid this problem is that the Johnson graphs are the *only* obstacle to finding efficient partitions."
- Predicts: the method is canonical labeling under the automorphism group; the blocks are orbits; the hard case is a Johnson scheme embedded in the action. Nothing in the method reads a function.

**C. Circuit isomorphism and circuit equivalence are different problems, one level apart.**
- MathOverflow question 238743, "Finite objects for which isomorphism is NP-hard or harder?" (asked 2016, answer 2020), quoting J. Grochow: "Circuit Isomorphism is the problem: given two circuits C₁, C₂ on n inputs, is there a permutation π ∈ Sₙ such that C₁(x⃗) and C₂(π(x⃗)) are equivalent? Circuit Isomorphism has a status similar to that of Graph Isomorphism, but one level higher in PH: it is coNP-hard (by the same reduction above), not known to be in coNP, in Σ₂P, but not Σ₂P-complete unless PH = Σ₃P". And the question's own quote of Drechsler's IBDD material: "for IBDDs ... the equivalence test is coNP-complete even if there are only two layers." And the question: "'Equivalence' appears very close to isomorphism and means representing the same boolean function." And from the answer citing Bauland-Hemaspaandra, "Isomorphic Implication", Theory Comput Syst (2009): "The formula isomorphism problem is in Σ₂P, NP-hard, and unlikely to be Σ₂P-complete." And from Joe Bebel's answer (2016): "isomorphism testing of succinct graphs is known to be hard for PSPACE; that is, succinct graphs are ones given implicitly by a circuit C where C(u,v)=1 iff there exists an edge (u,v) in the graph."
- Predicts: the isomorphism-style quotient of circuits is already a hard group-action problem (coNP-hard, in Σ₂P), and *equivalence* - the semantic quotient - is a different relation that the group-action reading does not resolve. The succinct representation is exactly why the semantic version does not behave like GI.

**D. NPN equivalence is a genuine finite group action, and it has canonical representatives.**
- J. Zhang, L. Ni, S. Zheng, H. Liu, X. Zou, F. Wang, G. Luo, "Enhanced Fast Boolean Matching based on Sensitivity Signatures Pruning", arXiv:2111.06213 (2021), §II-C: "An NP transformation of a Boolean function is composed of variables negations and permutations. ... For an n-variable Boolean function, there are 2ⁿ ways of transformations by flipping the inputs and n! ways of transformations by swapping the variables. Besides, there are two polarities of the function derived by complementing its output. In total, there are 2ⁿ⁺¹n! transformations of the function by swapping its inputs and flipping its inputs and output." And: "The NPN canonical form of function f is one function belonging to its NPN class, also called the representative of this class." And: "Algorithms based on canonical form work by computing some complete and unique canonical forms of the Boolean functions, and all Boolean functions in an equivalence class have the same canonical form."
- Predicts: where the circuit quotient *is* a group action, canonical partitioning in the broad sense (invariant signatures plus a canonical representative) is exactly the standard method, and it works. This is the working import instance, and it is restricted: the group is finite but of size `2ⁿ⁺¹n!`, and the representative is over functions, so the truth table is the ambient object.

**E. Structural decomposition of circuits is real, and it is structural: Strash, MFFC, and the function-dependent boundary.**
- K. Zhu, "Rethinking Logic Optimization Operators: Theory-Derived Operator Compression via Agentic Source Analysis", arXiv:2607.23672 (2026), tables and definitions: "Strash | Structural hashing, the canonical AIG construction"; "MFFC | Maximal fanout-free cone rooted at a node"; "NPN Class | Functions equal up to negation and permutation". Definition 10: "Let σ(s) be the directed typed multigraph of s after erasing every edge-complement bit and every primary-input variable name, while retaining adjacency, multiplicity, node type (constant, primary input, or gate operator), outputs, and the distinguished root when one is specified. A structural predicate is any predicate that factors through σ." Definition 3: "An operator is function-dependent when its acceptance rule reads Boolean function data (truth tables, canonical forms, simulation) beyond the polarity-erased structure."
- Predicts: the circuit's invariant-block decomposition exists and is used - MFFC is the block, Strash is the canonical construction - and it is explicitly *structural*: it erases polarity and input names and cannot read the truth table. Function-dependence is a separately named property, not something the structural decomposition supplies.

---

## TRIANGULATE

Each row: the figure verdict, then the world's contribution (corroborates / silent / conflicts). Each row is one evidence pool; rows are not averaged.

- **Babai's canonical partitioning is canonization under a group action.** Figures: Fig 12 :71 ("Symmetry decides whether an arrangement is a new thing"), Fig 12 :23-24 (symmetric bond, and nothing consults the bond), Fig 14 :82-83 (verifier canonical, search not). World: Babai (SI under group action; Johnson the only obstruction), Kun (individualization-refinement, blocks as orbits, canonical labeling). → **Triangulated. The method's frame type is a group-action decomposition, exactly as stated in the question.**

- **The circuit's natural group is its DAG automorphism group, and it is strictly finer than functional equivalence.** Figures: Fig 12 :14-17 (the arrangement recorded, the substance not), Fig 6 :23 (the bound moves only on contact with a frame whose closure differs). World: MathOverflow/Grochow (circuit isomorphism = input permutation + equivalence of functions; a separate relation from equivalence), Zhu (Strash canonical AIG construction; structural predicate factors through the polarity-erased graph), Zhang et al. (NPN = 2ⁿ⁺¹n! transformations on functions). → **Triangulated: the group-action quotient is the isomorphism/NPN quotient, and equivalence is a coarser semantic relation.**

- **Where the quotient is a group action, the import works.** Figures: Fig 12 :23 (k! spellings, one term), Fig 12 :72-74 (symmetry decides the price), Fig 12 :103-106 (level decides irreducible). World: Zhang et al. (NPN canonical form is the standard method). → **Triangulated. This is the positive half of the import.**

- **The parameter mismatch: the semantic action would live on 2ⁿ points.** Figures: Fig 13 :116-118 (infinite reach, finite set), Fig 9 :44 (no sealed room). World: Babai (quasipolynomial in the permutation-domain size), MathOverflow/Bebel (succinct graph isomorphism is PSPACE-hard), MathOverflow (IBDD equivalence coNP-complete even with two layers). → **Triangulated as a parameter reading, not a lower bound: Babai's guarantee is exp((log N)^O(1)); encoding the function as a truth table gives N = 2ⁿ, so the guarantee is exponential in circuit size. The method's efficiency parameter is the domain, and the circuit's description is succinct in that domain.**

- **The decomposition has no semantic base case.** Figures: Fig 12 :103-106 ("there is no bottom", "the level a composition lands on remakes it"), Fig 13 :110-112 (settled becomes an atom; only an import moves the wall), Fig 14 :210-212 (no bottom and no top). World: Zhu (MFFC recursion, each block's function-dependent work is separate). → **Triangulated: blocks recurse, and each level's canonicalization is the same problem, not a smaller one in kind.**

- **No source read gives a function-invariant block decomposition.** Figures: Fig 8 :52 ("Residual first, frame second"), Fig 8 :39-41 (underivable vs unreachable), Fig 9 :27-28 (describe before looking). World: every decomposition opened is structural (MFFC, Strash, NPN's function-side group) and none is invariant under functional equivalence. → **GAP. The figures name the discipline, the world is silent on the object.**

- **The Johnson obstruction has no circuit analogue read.** Figures: silent (the figures do not name Johnson schemes). World: Babai and Kun name Johnson as the only obstruction *to the group-action partition*. → **World supplies it for the graph action; for the circuit's semantic class there is no read obstruction theory at all. GAP.**

- **The import is real but it is a wrong atom if aimed at the semantic room.** Figures: Fig 6 :24 ("A wrong atom costs more than starting from primitives"), Fig 6 :28-31 (two tracks, never averaged), Fig 8 :29-30 (low overlap, underivable and searchable). World: the graph method solves the isomorphism quotient; the semantic quotient is a different relation. → **Triangulated as a caution, not a refutation: the atom is right for the structural track and not shown for the semantic one.**

---

## THE LEGO LIST

Recursion to the smallest pieces. Each piece is one term, with status: **HELD** (established), **OWED** (a term is missing; mint named), **UNREACHABLE** (a reading names it out of reach), **GAP** (no governing line or source).

| # | Piece | Status | Why (line / source) |
|---|---|---|---|
| 1 | `≡` is an equivalence relation; the class is the fibre | **HELD** | definition; symmetric identity bond, Fig 12 :65-69 |
| 2 | A circuit's natural symmetry is its DAG automorphism group (input and gate permutations) | **HELD** | MathOverflow/Grochow (circuit isomorphism = input permutation); Zhu (structural predicate factors through the polarity-erased DAG) |
| 3 | Functional equivalence is strictly coarser than DAG isomorphism: equivalent circuits need not be isomorphic | **HELD** | MathOverflow ("equivalence ... means representing the same boolean function" vs isomorphism as a permutation); Zhang et al. (NPN moves functions, not DAGs); distributivity rewrites change the DAG and not the function |
| 4 | Babai's canonical partitioning is a decomposition under a group action | **HELD** | Babai 2016 abstract (SI under group action; Johnson the only obstruction); Kun (individualization-refinement, canonical labeling) |
| 5 | A canonical partition plus individualization yields a canonical labeling of a graph or DAG under its automorphism group | **HELD** | Kun (graph case); a DAG encodes as a colored graph |
| 6 | Canonical labeling of the DAG is a canonical form for circuit *isomorphism*, not for circuit *equivalence* | **HELD** | #3 |
| 7 | Circuit isomorphism is coNP-hard and in Σ₂P | **HELD** | MathOverflow/Grochow 2020 |
| 8 | Circuit equivalence is coNP-complete | **HELD** | prior rooms (`loop_canonical_form.md`, `loop_szk_equivalence.md`); MathOverflow (IBDD equivalence coNP-complete with two layers) |
| 9 | NPN equivalence is a finite group action and has computable canonical representatives | **HELD** | Zhang et al. 2021 |
| 10 | Structural hashing is a canonical construction for the structural AIG quotient, and MFFC is its invariant block | **HELD** | Zhu et al. 2026 |
| 11 | A function-invariant block decomposition for general circuits | **OWED** - mint: *the semantic block decomposition* | the import's missing piece; no source read gives it |
| 12 | Babai's canonical partitioning yields a canonical form for functional equivalence | **not held** - refused: the group is finer than the class (#3) and the semantic domain is 2ⁿ | #3, #13, Babai's parameter |
| 13 | The truth-table action for functional equivalence has permutation-domain size `N = 2ⁿ`, so Babai's `exp((log N)^O(1))` guarantee is exponential in circuit size | **HELD** | Babai's bound read against `N = 2ⁿ`; a parameter calculation, not a lower bound |
| 14 | Succinct graph isomorphism is PSPACE-hard | **HELD** | MathOverflow/Bebel 2016 |
| 15 | The Johnson obstruction is the only obstruction for the circuit DAG's automorphism group | **GAP** - no source read | Babai/Kun state it for the graph action; nothing read extends it to circuit DAGs |
| 16 | The recursive block decomposition reaches a semantic base case | **not held** - refused: no bottom | Fig 12 :103-106; Fig 14 :210-212 |
| 17 | An efficient canonical form suffices for statistically best-possible obfuscation (hence iO) | **HELD** | prior room (`loop_canonical_form.md`, Goldwasser-Rothblum) |
| 18 | The Babai import discharges the general circuit canonical form (hence iO) | **not held** - refused: #11, #12 | it gives the isomorphism quotient, not the semantic one |
| 19 | The import transfers to restricted group-action circuit classes | **HELD** in principle, **OWED** at scale | NPN canonical form (Zhang et al.) is exponential in `n` in practice; ROBDD equivalence is in P only for a fixed variable order |

**Where it sits.** The smallest open pieces are #11, #12, #15. #11 is the missing object: a decomposition invariant under *function*, not just syntax. #12 is the import claim itself and is refused on the group mismatch. #15 is a separate structural question about the DAG's own automorphism group. The held skeleton (#1-#10, #13, #14, #17, #19-in-principle) is: the method is group-action canonization; the circuit's group is finer than its equivalence; the structural quotient is already canonized in practice; and the semantic domain is exponentially larger than the graph domain.

**No piece is UNREACHABLE.** Nothing read this loop names a function-invariant block decomposition out of reach. The distinction matters (Fig 8 :39-41): the absence is unreachable-at-this-budget, not underivable, and no opened source supplies a witness that it cannot exist.

---

## VERDICT

**Does the import transfer? Partially - it transfers to the group-action quotient and is not shown for the semantic room.**

1. **What the graph method predicts for circuits.** It predicts that R has an invariant block decomposition whose blocks are orbits of a group action, and that the canonical form is one representative per orbit, computed by refinement plus individualization. That prediction is *correct* for the circuit's structural quotient: the DAG's automorphism group acts, MFFC is the block, Strash is the canonical construction, and for restricted function quotients that are group actions (NPN, `2ⁿ⁺¹n!`) the canonical-representative method is the standard one and works. So the frame type is right for the isomorphism reading.

2. **Where it strains.** The circuit's equivalence class is not an orbit of that group. Two circuits computing the same function need not be DAG-isomorphic, and the refinement consults the group, not the bond (Fig 12 :24). The function is the substance (Fig 12 :94) and the block decomposition is an arrangement of the syntax. Worse, if one tries to encode equivalence as an action on truth tables, the permutation domain is `2ⁿ`, and Babai's guarantee is quasipolynomial *in the domain*, hence exponential in circuit size. The decomposition also never bottoms out semantically: each block's canonicalization is the same problem at the next level (Fig 12 :103-106, Fig 14 :210-212). None of this is a lower bound; it is the statement that the method's parameter and its invariant are both pointed at the wrong object.

3. **Does it pass the shadow test (Fig 6 :13)?** For the gap "canonical form for circuit isomorphism / NPN", yes. For the gap "canonical form for circuit functional equivalence", no: it explains a gap that is adjacent, not the one named. By Fig 6 :24, importing it as the semantic decomposition would be a wrong atom, and a wrong atom costs more than starting from primitives. Imported explicitly as the *structural* block rule, it is a correct atom and it is already in use.

4. **The smallest live piece.** *The semantic block decomposition* (#11): a decomposition rule that is preserved by functional equivalence, so that a block is an invariant of the function rather than of the DAG. The graph method's own shape suggests what it would have to be - a partition whose refinement is invariant under the equivalence relation itself, with a Split-or-Johnson-style case analysis whose obstruction is a genuine obstruction for functions - but no source read constructs one. A second, smaller live piece is #15: whether Johnson is the only obstruction for the DAG's automorphism group, which is a well-posed graph question on the circuit's syntax and would at most give the isomorphism quotient.

**One line:** Babai's canonical partitioning imports cleanly into the circuit room exactly where the circuit quotient is a group action - the DAG-isomorphism and NPN readings, where structural hashing and canonical representatives already work - and it does not import as a canonical form for functional equivalence, because its invariant blocks are orbits of the circuit's structural symmetry while the equivalence class is a semantic object strictly larger than any such orbit, and its quasipolynomial guarantee is measured against a permutation domain that the truth table makes `2ⁿ`.

**Cost if wrong.** High, in both directions. If a function-invariant block decomposition exists and this room treats the structural import as the end, then the semantic track is abandoned for the track that already works - and Fig 6 :24 prices the wrong atom above starting from primitives. If the semantic decomposition does not exist and effort keeps refining structural partitions, the effort lands above the break: the partition gets finer and the class does not get separated. The two are symmetric because the two tracks are opposed (Fig 6 :28-31) and neither answer tells you much about the other.

**Undoable?** Yes. A target choice, not a record edit: nothing here writes to the record beyond this file, and the room can be re-entered from either track.

**Reversed by:**
- a function-invariant block decomposition for a circuit class (moves #11, and would make the import literal);
- a polynomial-size group action whose orbits are exactly the functional equivalence classes (moves #12 - the import would then apply directly, and #13's parameter objection would have to be re-read against the new domain);
- a proof that Johnson is the only obstruction for the circuit DAG's automorphism group (moves #15; gives the isomorphism quotient, not the semantic one);
- a canonical representative for NPN or another group-action circuit quotient that scales polynomially (strengthens #19);
- a published bridge applying canonical partitioning to a semantic equivalence relation (would corroborate Fig 8 :56's triangulation claim forward for the first time here);
- any witness that names a function-invariant decomposition UNREACHABLE (would move #11 from OWED to a verdict; none was found, and Fig 8 :39 keeps that open).

Nothing here moves the ladder's legs. It refines the canonical-form room's OWED representative into two pieces: the structural quotient is reachable by the imported method, and the semantic quotient is where the import stops.

---

## SOURCES

Figures: `watson/FIGURES_TEXT.md` (Fig N :line). Prior rooms: `PvNP-Lean/papers/loop_canonical_form.md`, `PvNP-Lean/papers/loop_szk_equivalence.md`, `loop_green_separators.md`, `loop_io_concrete_forms.md`.

World (opened this loop):
- L. Babai, "Graph Isomorphism in Quasipolynomial Time", arXiv:1512.03547 (STOC 2016), https://arxiv.org/abs/1512.03547 (abstract).
- J. Kun, "A Quasipolynomial Time Algorithm for Graph Isomorphism: The Details", Math ∩ Programming, 2015-11-12, https://www.jeremykun.com/2015/11/12/a-quasipolynomial-time-algorithm-for-graph-isomorphism-the-details/ (notes on Babai's 2015 lecture).
- MathOverflow question 238743, "Finite objects for which isomorphism is NP-hard or harder?", https://mathoverflow.net/questions/238743/finite-objects-for-which-isomorphism-is-np-hard-or-harder (answers quoting J. Grochow, M. Bauland & E. Hemaspaandra, Theory Comput Syst 2009, and J. Bebel; accessed this loop).
- J. Zhang, L. Ni, S. Zheng, H. Liu, X. Zou, F. Wang, G. Luo, "Enhanced Fast Boolean Matching based on Sensitivity Signatures Pruning", arXiv:2111.06213 (2021), https://arxiv.org/html/2111.06213v1 (§II-C).
- K. Zhu, "Rethinking Logic Optimization Operators: Theory-Derived Operator Compression via Agentic Source Analysis", arXiv:2607.23672 (2026), https://arxiv.org/html/2607.23672v1 (definitions 3, 10 and the notation table).

Named, not opened this loop (no quote attributed): Babai's 2019 canonization announcement itself; the ICM 2018 survey "Group, graphs, algorithms: the Graph Isomorphism Problem" (PDF could not be opened); the ELTE thesis "Algorithms for graph canonization" and the FRAIGs/ABC equivalence-checking papers (PDF-only search hits); Drechsler's IBDD paper (quoted only through the MathOverflow question); Bryant's ROBDD unique-minimum argument; the CEUR paper on permutation code equivalence (quoted in the prior room).
