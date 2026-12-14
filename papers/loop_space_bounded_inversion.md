# WATSON–Tether loop: Space-bounded inversion

**Loop:** recursive narrowing on one sub-question of the space–time action loop.
**Sub-question:** SPACE-BOUNDED INVERSION — is there any function for which *every* inversion needs superlinear memory?
**Mode:** read-only. No record edits, no commits, no builds. This file is the only output.
**Established context (not re-derived here):** memory is the action currency; the record boundary is where cost bites when heat does not; the class-level `S·T ≥ X(f)` is owed.

---

## QUESTION

For a function `f : {0,1}ⁿ → {0,1}ᵐ`, an inversion is any `x` with `f(x) = f(x₀)` (a witness, not necessarily `x₀`). Measure space in bits of work memory (input read-only), time in steps.

Is there a function `f` such that **every** machine computing an inverse needs `ω(n)` space? Equivalently: is there an `f` whose inversion is not in `SPACE(o(n))`?

Five sub-questions were handed in: (1) the trivial space bound; (2) what is proved; (3) the pebble-game relation; (4) whether a space lower bound would separate anything and whether it dodges the barriers; (5) the smallest live piece. They are answered per piece in **THE LEGO LIST** and closed in **VERDICT**.

---

## DOMAIN CENSUS

**R** — the inversion relation `R_f = {(y,x) : f(x)=y}` over the object `x` (n bits) and the reading `y` (n bits).

- **Arity.** `f` is unary (one operand). `R_f` is binary (y, x). Inversion is a *search* over the preimage set, so the answer is a witness, not a value: one input, one output, but a 1-to-many relation.
- **Symmetry.** The preimage set is unordered and any witness is accepted (existential over preimages). The governing bond is disjunction over preimages, not sequence. For a permutation the preimage is unique and the task is a function with trivial symmetry; for a general function the symmetry is the whole of the witness-existence symmetry.
- **Scale.** `n = |y|` in, `n` out; domain size `N = 2ⁿ`. Space is measured in bits, time in steps, and the object of the question is the pair (S, T), a point on a curve, not a single number.

**Domains** (each a different term, per Fig 13 :75-76; kept separate, never averaged):

| # | Actor | Currency (what is spent) | Anchor (what settles it) |
|---|-------|--------------------------|--------------------------|
| D1 | exhaustive-search inverter | work-tape cells | the check `f(x)=y` |
| D2 | reversible inverter | checkpoint pebbles (each S bits) | the computation history |
| D3 | pebbling strategy | pebbles + recomputation steps | the DAG's dependency relation |
| D4 | precomputation adversary | S advice bits + T oracle queries | the oracle `f` |
| D5 | space-bounded decompressor | program length + s cells | that the output is correct |
| D6 | space-class machine | cells | a decision problem (`y ∈ range(f)`) |

**Partition or union?** A union over *models*, not a partition: the same inversion is read in each, and the models disagree about what counts as space (work tape vs advice vs pebbles). **Order by dependency:** D6 (the container: classes) → D1 (the trivial inverter) → D3 (the combinatorial model) → D2 (the reversible realisation) → D4 (the trade-off adversary) → D5 (the information cost).

---

## TETHER (primary; the figures decide)

Read from `watson/FIGURES_TEXT.md`. Each line is quoted verbatim before anything is concluded from it, then strain-tested: does it govern the quantity being decided?

### D-a. Space and time are two states, never one number

Fig 13 :9-12
> "space / near, far, between, contained / time / the ordered succession of differences"

Fig 13 :14
> "conserved, finite, directionless alone"  (energy)

Fig 13 :75-76
> "Two states never bond directly. It is not space-time but space, a structure, time; and two structures join only through a state. Energy and a gradient compose a flow. A gradient over space and one over time are different terms, because which state it is bonded to is part of what it is."

**What it says here.** Space is a *state* ("near, far, between, contained"), not a conserved quantity; energy is the conserved member, and it is "directionless alone." Space and time do not bond directly. So a statement of the form `S·T ≥ X` is a *composition through a structure* (gradient), not a product of two like quantities, and `S` alone cannot be read as a conserved budget that must be spent. **Strain test:** the line governs the *form* of any memory bound (a curve with time, read per object), not a magnitude. It is the right domain for "superlinear memory" because it forbids collapsing memory to a single conserved number. Relevant.

### D-b. The record boundary: memory or recompute

Fig 12 :107-110
> "Settling compresses the description and not what it cost to establish. Whether that cost must be paid again depends on the substrate: where the arrangement is recorded, re-deriving it is a lookup and the actions were spent once. Where it is not, the result carries forward and the deriving does not, so every lineage pays again. Which boundary matters is the one the record does not cross. Inside a run the arrangement persists and nothing is re-earned; across a boundary that drops it, everything is."

**What it says here.** This is the figure's statement of the memory/recomputation exchange: a recorded arrangement is a lookup; a dropped record makes every lineage pay the derivation again. An inverter with enough memory records the candidate and the checkpoints; an inverter without it recomputes. The "boundary that matters is the one the record does not cross" is exactly the space bound of the machine. **Strain test:** governs memory-as-currency directly. Relevant, and the closest figure line to the question.

### D-c. Two currencies that do not add

Fig 12 :125-130
> "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall. It proposes arrangements it cannot afford to test, and the budget is what decides how much of the space is reached at all. The two readings come apart in both directions. A long chain of cheap parts is expensive to describe and may cost one action to refute. A short arrangement over a costly operand is cheap to state and may take a whole budget to settle. Neither figure predicts the other, so both are read or the choice is made blind. Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

**What it says here.** A space bound (bits) and a time bound (actions) are two readings and must be reported as a pair, per object. The question "superlinear memory" is therefore only well posed at a stated time budget; `S·T` is a *joint* reading, and any verdict must say at which T. **Strain test:** directly governs the shape of a space–time trade-off. Relevant.

### D-d. Finite reach, unbounded search

Fig 13 :117-118
> "Meanwhile the arrangements over those six do not run out. So a frame can search without end and still not arrive: infinite effort inside a finite reach."

Fig 6 :49
> "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

**What it says here.** More time at the same memory visits more of the space but does not change the reach. This is the figure-side statement that the space bound is the *reach* parameter and time is the *visit* parameter: an inverter with linear memory and exponential time is the "search without end" case. **Strain test:** governs the search-vs-space distinction. Relevant.

### D-e. What a frame can certify about its own limit

Fig 6 :27
> "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

Fig 8 :37
> "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."

Fig 8 :40-41
> "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

Fig 1 :27
> "A frame cannot score itself with a quantity it also produces."

Fig 9 :19
> "the witness is always imported"

**What it says here.** A machine that runs in space `s` and claims "no inverter runs in less than `s`" is scoring itself with the very quantity it spends (Fig 1 :27), and from inside, "requires superlinear memory" and "I have not found the smaller algorithm" are the same reading (Fig 6 :27). The figure-side consequence: a space lower bound for inversion is an *imported* verdict, not one a bounded-space frame can certify (Fig 9 :19; Fig 8 :37). **Strain test:** governs the *barrier* character of the question, not the magnitude. Relevant.

### D-f. Reversibility and the measured gap

Fig 4 :28-31
> "But it means the trip is not reversible, and something carried up and brought back down will not match what was sent. ... So take the round trip and measure the gap. ... The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

Fig 9 :39-41
> "cheap because the new atom shrank the space / a wrong cut removes the answer and speeds up / so keep every cut ranked and reversible"

**What it says here.** The lossy direction is the one that drops detail; inversion is the attempt to run it back, and what cannot be recovered must be recomputed or recorded. The gap is the memory or time the round trip costs. **Strain test:** governs the cost of un-doing, not a bound. Relevant to D2.

### Tether conclusion (per domain, before the world)

- **D1 (exhaustive inverter):** memory that records the candidate makes the answer a lookup (Fig 12 :108-109); linear memory therefore always suffices.
- **D2 (reversible inverter):** the record boundary is the checkpoint boundary (Fig 12 :109-110); dropping a checkpoint repays its derivation.
- **D3 (pebbling):** two currencies, held apart (Fig 12 :125-130); the pebble count is the reach, the recomputation is the visit (Fig 13 :117-118).
- **D4 (adversary):** same two-currency reading; `S·T` is a joint curve at a stated budget.
- **D5 (information):** "bits price the description" (Fig 12 :126) is exactly the space-bounded complexity currency.
- **D6 (classes):** space is the record, reach is derived and can fall (Fig 6 :42-44); more space is more power, but no figure states a *lower-bound law* for memory.

**Status of the Tether reading:** the *form* of the answer (two currencies, per object, record boundary, imported witness) is **triangulated** across Figs 12, 13, 6, 8, 1 with low overlap. The *magnitude* of any memory lower bound is a **GAP**: no figure line states one. Space is a state, not a conserved quantity (Fig 13 :9-14), so there is no conservation law to derive one from.

---

## WORLD (secondary; each source opened and read)

Five searches were run. Only sources actually opened are quoted.

**W1.** Li, Tromp & Vitányi, *Reversible Simulation of Irreversible Computation by Pebble Games*, arXiv:quant-ph/9703009v3 (1997); journal version Physica D 120 (1998) 168-176 (per the Numdam reference list). Read in full (HTML).

> "if the simulated irreversible computation uses S space, then for some constant c>1 the simulation uses T′≈c+cT time and S′≈c+c(S+T) space" (Bennett 1973).

> "The maximum reachable node with n pebbles is ∑ᵢ₌₀ⁿ⁻¹ 2ⁱ = 2ⁿ − 1."

> "Pebble games G of size 2ⁿ−1 can be won using n pebbles but not using n−1 pebbles."

> "among all simulations that can be modelled by the pebble game, Bennett's simulation is optimal in that it uses the least auxiliary space for the greatest number of simulated steps."

> "there exists a linear space reversible simulation of an irreversible computation ... The reversible simulation time can be exponential in the irreversible computation time." (citing Lange, McKenzie & Tapp, *Reversible space equals deterministic space*, Computational Complexity 1997)

- Predicts: inversion with bounded memory is the pebble game on `f`'s computation DAG; with exponential time allowed, reversible space equals deterministic space. Corroborates D2/D3.

**W2.** Královič, *Time and space complexity of reversible pebbling*, RAIRO Theoretical Informatics and Applications 38(2):137-161 (2004). Abstract read at Numdam.

> "the time needed to achieve optimal space for chain topology is Ω(n lg n) for infinitely many n"

> "a tight optimal space bound for the binary tree of height h of the form h+Θ(lg* h)"

> "These results give an evidence that reversible computations need more resources than standard computations."

> "an upper bound on time and space complexity of the reversible pebble game based on the time and space complexity of the standard pebble game, regardless of the topology of the graph."

- Predicts: reversible pebbling has provable, graph-specific space–time costs, and they exceed the irreversible ones. Corroborates D2/D3. It is a statement about *graphs in the pebble model*, not about functions.

**W3.** Abusalah, Alwen, Cohen, Khilko, Pietrzak & Reyzin, *Beyond Hellman's Time-Memory Trade-Offs with Applications to Proofs of Space*, IACR ePrint 2017/893, ASIACRYPT 2017. Abstract read.

> "Hellman showed that any permutation over a domain of size N can be inverted in time T by an algorithm that is given S bits of auxiliary information whenever S·T ≈ N (e.g., S=T≈N^{1/2}). For functions Hellman gives a weaker attack with S²·T≈N²."

> "The best known lower bound is S·T ∈ Ω(N) and holds for random functions and permutations."

> "for any constant k we construct a function [N]→[N] that cannot be inverted unless S^k·T ∈ Ω(N^k) (in particular, S=T≈N^{k/(k+1)}). Our construction does not contradict Hellman's time-memory trade-off, because it cannot be efficiently evaluated in forward direction."

> "any adversary who gets S bits of auxiliary information, makes at most T oracle queries, and inverts h on an ε fraction of outputs must satisfy S²·T ∈ Ω(ε²N²)."

- Predicts: the space–time trade-off is real and quantitative; the only lower bounds are oracle-model bounds, and the functions achieving them are not efficiently computable. Corroborates D4; matches Fig 12 :125-130 (two currencies).

**W4.** Bauwens & Marchenko, *Space-bounded online Kolmogorov complexity is additive*, arXiv:2502.02777v2 (2025). Read in full (HTML).

> "The Kolmogorov complexity C^s(x|y) with space-bound s, is the minimal length of a program that prints x on input y and uses at most s cells of memory."

> "Note that there is no hope to prove a time-bounded version of this result, because it would contradict the existence of one-way functions."

> Theorem 1.3: "C_ev^{s′}(x)+C_odd^{s′}(x) ≤ C^s(x)+O(log s+log|x|)", where "s′=s+6|x|+O(1)".

- Predicts: with a space bound, information is still additive (the record stays a record); it is the *time* bound that a one-way function would break. Corroborates D5 and the figures' record/recompute split.

**W5.** *Advanced Topics in Complexity Theory*, lecture notes at tonia.ai (no named author or date; theorems attributed in text). Read in full.

> "Savitch's Theorem (1970): NSPACE(f(n)) ⊆ SPACE(f(n)²) for f(n) ≥ log n."

> "Space Hierarchy Theorem: For space-constructible f and g with f(n) = o(g(n)), SPACE(f(n)) ⊊ SPACE(g(n))."

> "PSPACE ⊆ EXPTIME: Any polynomial-space computation has at most exponentially many distinct configurations, so it halts in exponential time."

> inclusion chain "L ⊆ NL ⊆ P ⊆ NP ⊆ PSPACE ⊆ EXPTIME"

- Predicts: space classes are nested and strictly separated as classes; nondeterminism buys at most a square in space; and small space implies bounded time by configuration counting. Corroborates D6 and supplies the `space ⇒ time` step used in Q4.

---

## TRIANGULATE

**Figures' verdict:** triangulated on the *form* (Figs 12, 13, 6, 8, 1 agree, drawing on different quantities); **single-source-to-gap** on the *magnitude* (no figure line states a memory lower bound).

**World:**

| Reading | Figures | World | Outcome |
|---|---|---|---|
| Linear memory always suffices for inversion | Fig 12 :108-109 (recorded = lookup) | W5 (PSPACE, Savitch), W1 (history simulation) | **corroborates** |
| Bounded memory = pebble game; reversible costs more | Fig 12 :109-110, Fig 13 :117-118 | W1 (pebble optimality), W2 (chain Ω(n lg n), tree h+Θ(lg* h)) | **corroborates** |
| Space and time are two readings, not one sum | Fig 12 :125-130, Fig 13 :75-76 | W3 (S·T, S²·T), W1 (Bennett optimality) | **corroborates** |
| Space-bounded information is well behaved | Fig 12 :126 | W4 (additivity; time would break it) | **corroborates** |
| A space lower bound is not certifiable from inside | Fig 6 :27, Fig 8 :37, Fig 1 :27 | W3 (only oracle-model bounds; functions not efficient), W5 (space ⇒ time) | **corroborates** |
| The class-level `S·T ≥ X(f)` | no figure line | no source read states it | **silent** |

No conflict. The world never overrules the figures here; it fills the magnitude the figures leave open.

---

## THE LEGO LIST

Narrowed pieces, smallest first. Each is per-object and never averaged with its neighbours. `HELD` = established and usable; `OWED` = named but unproven; `UNREACHABLE` = no current route, with the reading that blocks it named; `GAP` = nothing in the Tether governs it.

**1. TRIVIAL-SPACE (D1) — HELD.**
Inversion of any circuit-computable `f` is in `O(n)` space and `2ⁿ` time: enumerate `x`, evaluate `f(x)` (circuit evaluation is `O(log n)` space by DFS), compare. Nondeterminism buys nothing: `PSPACE = NPSPACE` (Savitch, W5), and inversion is in PSPACE trivially.
*Tether:* Fig 12 :108-109 (a recorded arrangement is a lookup).
*Correction to the handed-in framing:* the "sqrt-space" meet-in-the-middle figure is `N^{1/2} = 2^{n/2}` values, each `n` bits, i.e. **exponential in n**; it is square-root of the *domain*, not of the input length. In input-length units the trivial bound is linear, and nothing sublinear is known.

**2. PEBBLE-EQUIV (D3) — HELD.**
Inverting `f` at bounded memory is pebbling `f`'s computation DAG: a pebble is a stored checkpoint; lifting one costs memory, dropping one costs recomputation. The reversible pebble game is the reversible inverter.
*Tether:* Fig 12 :109-110. *World:* W1 §6-7 (the reversible pebble rule), W2.

**3. CHAIN-LOWER (D3/D2) — HELD, model-bound.**
In the reversible pebble game, a chain of `2ⁿ−1` nodes needs `n` pebbles and not `n−1`; the time is `≈3ⁿ = T^{log 3}`. A binary tree of height `h` needs `h+Θ(lg* h)` reversibly versus `h+1` irreversibly; the chain at optimal space needs `Ω(n lg n)` time.
*Tether:* Fig 13 :117-118. *World:* W1 (Corollary 2, Theorem 2), W2.
*Ceiling:* this is a lower bound inside the pebble-game *model* for a *graph*. It is **not** a lower bound against any circuit class or against any algorithm for a function: a better inverter need not follow that DAG. (Route-ceiling discipline; no circuit-class claim is made here.)

**4. REVERSIBLE-SPACE = SPACE (D2) — HELD, with exponential time.**
Reversible space equals deterministic space (Lange–McKenzie–Tapp, quoted in W1). So if only space matters, inversion costs no more space than the forward computation, up to a constant; the price is paid in time.
*Tether:* Fig 4 :28-31 (the trip is not reversible; the gap is measured).

**5. OWF-TO-SPACE (D6) — OWED, but implication HELD.**
A deterministic machine with `s` work space on input length `n` has at most `n·2^{O(s)}` configurations, so it halts within that many steps (W5: PSPACE ⊆ EXPTIME by the same counting). Hence: if inversion needs superpolynomial time, then every inverter satisfies `s = ω(log n)`. If one-way functions exist, inversion is not in `L` and needs more than logarithmic memory. Named: **the log-space floor**.
*Tether:* Fig 6 :27, Fig 8 :40-42.
*Note:* this is `ω(log n)`, not `ω(n)`. The gap between them is the whole question.

**6. ORACLE-TMTO (D4) — HELD, oracle model.**
For random functions/permutations, `S·T = Ω(N)`. Constructed functions satisfy `S^k·T = Ω(N^k)`, so with unbounded time `S = Ω(N^{(k-1)/k})` (`k ≥ 2`), which is superlinear in `n = log N` for a function that is **not efficiently computable forward**.
*Tether:* Fig 12 :125-130. *World:* W3.
*Ceiling:* advice-bit space in an oracle model; it is not a space bound for a computable `f`, and it does not answer the question for a one-way function.

**7. SPACE-BOUNDED-K (D5) — HELD.**
`C^s` (program length under `s` memory) is additive (W4, Theorem 1.3). A *time*-bounded version would contradict one-way functions (W4). So space-bounded information behaves like a record, while time-bounded information is where the one-way barrier lives.
*Tether:* Fig 12 :125-130 (bits price the description, actions price finding out).

**8. SUPERLINEAR-FOR-EFFICIENT (D6) — UNREACHABLE, by the named reading.**
A proof that an explicit efficiently computable `f` needs `ω(log n)` space (hence certainly `ω(n)`) would establish a one-way function by piece 5. No technique in W1–W5 does this; the strongest unconditional results are oracle-model and for non-efficient `f` (piece 6). The blocking reading: from inside, "needs superlinear memory" and "not yet found" are the same (Fig 6 :27); a frame cannot certify its own limit (Fig 8 :37); the witness is imported (Fig 9 :19).

**9. CLASS-LEVEL `S·T ≥ X(f)` (D-all) — OWED.**
Named: **the memory-action law.** The figures give the two-currency form (Fig 12 :125-130) and the record-boundary mechanism (Fig 12 :107-110), but no figure states a lower-bound law trading S against T for a function. Space is a state, not a conserved quantity (Fig 13 :9-14), so no conservation argument yields it.

**10. A FIGURE LINE FOR MEMORY LOWER BOUNDS — GAP.**
There is no Tether line governing the magnitude of a memory lower bound. Energy is the conserved member (Fig 13 :14); space is "near, far, between, contained" (Fig 13 :10). This is a gap for the figure-set, not a licence to let the world decide it.

---

## VERDICT

**Q1. Trivial space bound.** `O(n)` bits, deterministic, `2ⁿ` time (enumerate the candidate). Nondeterminism does not improve it in space (`PSPACE = NPSPACE`, Savitch). Meet-in-the-middle is `2^{n/2}·n` bits — square-root of the domain, exponential in `n`; it is not a sublinear-space bound. In the oracle model the same linear bound appears as the index requirement `S ≥ log N`.

**Q2. Is a function known where every inversion needs superlinear memory?**
For an **efficiently computable** `f`: **no.** No one-way function is known to exist, and a superlinear-memory lower bound would prove one (piece 5). What is proved is only: `S·T = Ω(N)` for random functions/permutations, and `S^k·T = Ω(N^k)` for explicitly *constructed* functions that are not efficiently computable forward (W3). In the pebble model, specific graphs have proven pebbling-space lower bounds (W1, W2), but those are model readings of graphs, not function lower bounds. So: superlinear memory is proven only where efficiency (or the model) has already been given up.

**Q3. Relation to the pebble game.** Inversion at bounded memory *is* pebbling the computation DAG of `f`: pebbles are checkpoints, recomputation replaces dropped ones. Bennett's strategy is optimal in that game (W1). The proven bounds are per-graph (`n` pebbles for the `2ⁿ−1` chain; `h+Θ(lg* h)` for the tree) and they are not lower bounds for inverting any function.

**Q4. Would it separate anything; does it dodge the barriers?**
Yes, it would separate: a space bound `s` implies a time bound `n·2^{O(s)}` (configuration counting, W5), so `ω(log n)` space for an explicit efficient `f` proves a one-way function, which is a stronger statement than the P vs NP question (in the sense that the P vs NP collapse would preclude one-way functions). It does **not** dodge the barriers: it is a time lower bound in disguise, so every obstruction to proving one-way functions applies. And the Tether adds its own reading: the bound would be an imported witness (Fig 9 :19), not something the bounded-space frame certifies (Fig 1 :27, Fig 8 :37), and from inside it is indistinguishable from a failed search (Fig 6 :27).

**Q5. Smallest live piece.** The smallest closed piece is the **reversible pebble-game bound on a concrete DAG** (piece 3): exact, proved, and fully inside a named model. The smallest *open* piece is the **step from `ω(log n)` to `ω(n)`** for an explicit efficient `f` (piece 5 → 8) — equivalently, an inversion algorithm below linear space, or a proof none exists. The class-level **memory-action law** `S·T ≥ X(f)` (piece 9) is the piece the whole loop is for and it remains OWED.

**Verdict in one line.** The Tether holds that memory is a currency paid at the record boundary and that space and time are two readings that never bond into one number; the world shows that superlinear-memory inversion is proved only for functions that are not efficiently computable (or inside pebble models), and that any such bound for an efficient function would be a one-way function. The general question is therefore **GAP/OWED**, not HELD: no function is known to force superlinear memory on every inversion, and proving one is out of reach by the readings named.

**Cost if wrong / undoable / reversed by.**
- *Cost if wrong:* high. A wrong "no superlinear bound exists" reading would miss a separation-grade fact; a wrong "one does" claim would be a false one-way-function claim. The two directions are not symmetric: asserting a lower bound that fails is worse than asserting none.
- *Undoable:* per Fig 6 :42-46, a refutation adds a term and removes nothing; the reach falls but the record stays. So the reading is revisable without loss of the record.
- *Reversed by:* (i) an inversion algorithm for an explicit `f` in `o(n)` space (would push the floor below linear and refute any superlinear claim); (ii) a proof of `ω(log n)` or more space for an explicit efficient `f` (would establish a one-way function and settle the question above the floor); (iii) a pebble-space lower bound that is shown to apply to a function rather than only to a chosen DAG (would move piece 3 from model-bound to function-bound); (iv) a figure line stating a memory-action law (would close the GAP).

---

## SOURCES

Read (opened in full or abstract read as noted):

- Li, Tromp & Vitányi, *Reversible Simulation of Irreversible Computation by Pebble Games*, arXiv:quant-ph/9703009v3 (1997) — https://arxiv.org/abs/quant-ph/9703009 (HTML read in full).
- Královič, *Time and space complexity of reversible pebbling*, RAIRO Theoretical Informatics and Applications 38(2):137-161 (2004) — https://www.numdam.org/item/ITA_2004__38_2_137_0 (abstract read).
- Abusalah, Alwen, Cohen, Khilko, Pietrzak & Reyzin, *Beyond Hellman's Time-Memory Trade-Offs with Applications to Proofs of Space*, IACR ePrint 2017/893, ASIACRYPT 2017 — https://eprint.iacr.org/2017/893 (abstract read).
- Bauwens & Marchenko, *Space-bounded online Kolmogorov complexity is additive*, arXiv:2502.02777v2 (2025) — https://arxiv.org/abs/2502.02777 (HTML read in full).
- *Advanced Topics in Complexity Theory*, lecture notes, tonia.ai (no named author or date) — https://tonia.ai/advanced-complexity.html (read in full).

Tether (primary): `watson/FIGURES_TEXT.md` — Fig 1, 4, 6, 8, 9, 12, 13, Operators and Symbols tables. Cited as `Fig N :line` above.
