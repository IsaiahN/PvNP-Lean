# The space–time action bound for computation

A WATSON loop (recursive narrowing) on one question: is there an invariant bounding
**space × time** for inverting a function, and does it bite where **energy** does not?

Read-only: no builds, no record edits, no commits. This file is the loop's only output.

**No P = NP or P ≠ NP claim is made or implied anywhere below.** No lower bound against any
circuit class is attempted or banked. The deliverable is a shape: what the figures govern,
what the world corroborates, and what stays open.

The Tether half was run against the figure text (`watson/FIGURES_TEXT.md`, cited
`Fig N :line`); the World half against opened sources only. The two halves are read
separately and nothing is averaged across them.

---

## QUESTION

Is there an invariant bounding space × time for inverting a function, and does it bite
where energy does not?

The question arrives with a context that changes what "invariant" can mean:

- earlier loops put the thermodynamic invariants on **erasure** and not on reversible
  computation: a one-way permutation erases nothing, so a reversible inverter pays no
  Landauer heat;
- the hint **"priced at a record boundary"** says the cost may live in **memory**, not heat;
- in physics `action = energy × time`; the proposed computational analogue is
  `space × time` (**work**). Space-bounded and time-bounded classes are different strata,
  and the question is whether their product is the invariant.

The question set, as handed over:

1. the formal space–time tradeoff literature for **inverting functions** (pebbling,
   reversible computation's memory cost, Bennett's time–space tradeoffs, the reversible
   pebbling game);
2. is a **class-level invariant** of the form `space × time ≥ X(f)` provable, and how does
   it compare with the counting/uniform bounds;
3. does the **record boundary** give a bite that heat does not — is memory the action
   currency;
4. what would such an invariant have to dodge, and does the fact that it is a **resource
   tradeoff** rather than a circuit lower bound help or not.

---

## DOMAIN CENSUS

**R** (the residual): a *resource* question, not a *state* question. Arity 3 — (a function
`f`, an inversion task on it, a resource pair `(S, T)`). Symmetry: **space and time are not
interchangeable** (Fig 13 :35-36: adjacency is not duration), so the product is symmetric
in form but its factors are not. Scale: one frame (complexity theory) plus the record's
own strata, read against a ground that does not update.

One line per domain (actors / currency / anchor):

- **the function** `f : [N] → [N]` / the map / description bits / the oracle: `f(x)` is the
  one thing that does not update (Fig 2 :33).
- **the inverter** / an algorithm, a machine, a pebble strategy / time (queries, moves) and
  space (advice bits, pebbles) / the measured resources.
- **the record** / intermediate states, the advice string, the pebbles on the DAG / bits /
  **the boundary that drops it** (Fig 12 :107-110).
- **the ground** / the verifier / one check / `f(x) = y` — the anchor.
- **the wall** / a class-level lower bound / the curve / **no anchor is held** (the same
  shape as the P-vs-NP wall: no nameable separator).

**Partition or union.** A *union*, not one question: (Q1) the literature lookup, (Q2) the
invariant's existence, (Q3) the currency, (Q4) the barrier. Q2 and Q3 share one residual
read twice; Q1 is the lookup; Q4 is meta. Fig 9 :54-59: unbundle before searching.

**Order by dependency** (Fig 3): literature → invariant → currency → barrier.

---

## TETHER

*(primary; every quote verbatim from `watson/FIGURES_TEXT.md`; strained after each)*

### 1. Space, time and energy are three terms, not one quantity

> Fig 13 :9-14 "space / near, far, between, contained / time / the ordered succession of
> differences / energy / conserved, finite, directionless alone"

> Fig 13 :35-36 "Space, time and energy are not three readings of one quantity. Neither are
> spectrum, gradient and network. Each answers a question the other two cannot: adjacency
> is not duration, an ordering is not a pathway, a pathway is not a direction."

**Strain.** This is the first thing the question must survive: `action = energy × time`
does **not** transpose to `space × time` by renaming. Space and time are two different
states; energy is a third. A product `S × T` is therefore not "the same invariant in
another domain" — it is a *composition* that needs a bond, and the bond is not given by the
product notation. The question's own framing ("space × time is the analogue of action") is
exactly the kind of cross-reference that Fig 14 :53-56 warns is vocabulary, not
construction: "The definitions' cross-references are the reading's vocabulary, not the
construction's parts: description is not composition."

### 2. The middle term of the product is the record

> Fig 13 :75-76 "Two states never bond directly. It is not space-time but space, a
> structure, time; and two structures join only through a state. Energy and a gradient
> compose a flow. A gradient over space and one over time are different terms, because
> which state it is bonded to is part of what it is."

**Strain.** This is the loop's central derivation and it holds. Space and time are both
*states*; two states never bond directly; a bond between them must pass through a
*structure*. In an inversion, the structure between "space" and "time" is the **record**:
the memory that holds what the forward pass produced. So `S × T` is shorthand for
`space → record → time`, and the price of the product is the price of the record.
"Priced at a record boundary" is therefore not a hint beside the figures; it is the
figures' own grammar of the product.

> Fig 13 :130 "A term carries the atoms it was built from and the bonds that joined them.
> That record is not documentation of the term. It is the term."

### 3. The record boundary is a cost boundary

> Fig 12 :107-110 "Settling compresses the description and not what it cost to establish.
> Whether that cost must be paid again depends on the substrate: where the arrangement is
> recorded, re-deriving it is a lookup and the actions were spent once. Where it is not,
> the result carries forward and the deriving does not, so every lineage pays again. Which
> boundary matters is the one the record does not cross. Inside a run the arrangement
> persists and nothing is re-earned; across a boundary that drops it, everything is."

**Strain.** This is the strongest single line for the question, and it holds under the
strain of being read as a *conditional* rather than a universal. It says exactly:
- keeping the record = paying **space**;
- dropping the record = paying **time** again;
- which one binds "depends on the substrate."

So the `S × T` bound, insofar as it exists, is **fibered over a boundary**: it is a family of
tradeoffs, one per substrate/boundary, not one invariant. The line also refuses the
averaging move: "every lineage pays again" is per-lineage (Fig 1 :19: "The residual is
indexed by object slot, not aggregated.").

### 4. The two currencies do not add

> Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price
> the description. Actions price finding out whether it holds. They are in different
> units, so a system holding one accounting cannot compare them and will not notice the
> shortfall. It proposes arrangements it cannot afford to test, and the budget is what
> decides how much of the space is reached at all. The two readings come apart in both
> directions. A long chain of cheap parts is expensive to describe and may cost one action
> to refute. A short arrangement over a costly operand is cheap to state and may take a
> whole budget to settle. Neither figure predicts the other, so both are read or the
> choice is made blind. Summing them into one figure is the error this names, not the fix
> for it. A price in bits and a price in actions are two readings, held apart."

**Strain.** Holds, and it decides the *form* of any answer. Space is bits, time is actions.
The figure forbids **summing** them into one scalar. It does not forbid the *product*: a
product of two currencies is a Pareto curve written as one expression, and it is exactly
the form the world's literature uses (`T·S² = N²`). But the product is a curve, not a
number: for each budget point one coordinate is set and the other is read. So "an
invariant `S × T ≥ X(f)`" can only honestly mean "a frontier", never "a constant".

### 5. The two projections, and the self-certification limit

> Fig 14 :194-198 "time and space (states) / the two projections / held in every domain;
> settled by none of them … The coupling is the frame's own: energy is directionless alone
> (Fig 13 :14); the gradient is its direction. The toll says what each step spends; the
> bound says where."

**Strain.** Holds, and it splits the question's two words: **time is the toll** (what each
step spends), **space is the bound** (where). Neither settles the other. A lower bound on
their product would have to be a statement *about* the projections, not one *from* them:

> Fig 14 :90-94 "A frame cannot score itself with a quantity it also produces. (Fig 1 :27.)
> The time-instrument reads the web through the sequence it itself produces, and scores the
> web by the sequence's cost: the projection reads its own artifact back as the web's
> property."

> Fig 8 :34-37 "A frame cannot reach its own metaframe. … A frame cannot certify its own
> limit."

So `X(f)` cannot be supplied by the `(S, T)` pair itself. It must come from the ground
(the function), and no frame certifies its own bound. This is the loop's answer in advance
to Q4: the tradeoff route helps only if `X(f)` is read from outside the pair.

### 6. The curve lives inside the closure

> Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not
> change. Same atoms, same wall, more of the space actually visited."

> Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame
> whose closure differs."

**Strain.** Holds. A space–time tradeoff moves *along* a curve inside the closure; it does
not move the wall. This is why the question can be answered as a resource question and
still say nothing about separation: the tradeoff is the shape of the visit, not the size of
the house.

### 7. Inversion is the non-invertible round trip

> Fig 4 :27-32 "The transform between scales loses information, and that is the point.
> Going up throws away detail; that is what makes the result reapplicable. But it means the
> trip is not reversible, and something carried up and brought back down will not match
> what was sent. So take the round trip and measure the gap. Without it you are navigating
> by dead reckoning: confident about a position nobody checked. The gap is not an error to
> eliminate. It is the measurement of what the coarser description cannot hold, and it is
> the only honest report of how much was given up."

> Fig 10 :70 "If levels were copies there would be one lineage drifting and no branches. The
> tree of life is what a non-invertible transform looks like from outside."

**Strain.** Holds. Inversion *is* the attempt to cross a non-invertible transform back. The
gap `R_T = gap(x, (T_E ∘ T_A)(x))` (Symbols :76-78) is the measure of what the forward map
dropped, and it is the only candidate the loop finds for `X(f)` that is **per object**
rather than a class constant. Fig 10 :70 adds the direction: non-invertibility is what
produces branching, so the memory an inverter needs is the memory of the branching.

### 8. Energy is directionless alone; the second law is not the space–time law

> Fig 13 :63-68 (removal table) "time / first, third / no time-translation symmetry, and no
> finite operations to leave a remainder … energy / second / finiteness in a finite region
> is what makes the counting terminate … gradient / second, third / no direction to drive
> the flow, and no remainder left after each step"

**Strain.** Holds. Energy is load-bearing in the second law (counting terminates); time in
the first and third; space in the first and second. Each covers a different law, which is
the figure's own minimality argument (Fig 13 :49-50). So a space–time bound is *not* an
energy bound and cannot be derived from one. The reversible case makes this vivid: zero
heat, non-zero record.

### 9. Keep the cut reversible

> Fig 9 :39-42 "cheap because the new atom shrank the space / a wrong cut removes the
> answer and speeds up / so keep every cut ranked and reversible"

**Strain.** Holds as a discipline. Inverting is a search with cuts; a cut that removes the
answer is unrecoverable unless it was kept. This is the practical face of the record
boundary: reversibility is bought with storage.

---

## WORLD

*(secondary; at most five searches were run; only opened sources are cited. Sources marked
"opened" were read directly; sources marked "via" were read only as reported by an opened
secondary, and are labelled as such.)*

### W1. Reversible computation and the pebble game

The founding object is **Bennett's pebble game**: a reversible simulation of an irreversible
computation by keeping some intermediate states ("pebbles") and recomputing the rest.

- **Bennett 1989**, *Time/space trade-offs for reversible computation*, SIAM J. Comput.
  18(4):766-776. *(Primary not opened; read only as reference [1] in Královič 2004.)*
  The paper the whole line builds on: a reversible machine is 1:1, and a pebbling argument
  gives the tradeoff.

- **Knill 1995**, *An analysis of Bennett's pebble game*, arXiv:math/9508218 (abstract
  opened). Verbatim: "Bennett's pebble game was introduced to obtain better time/space
  tradeoffs in the simulation of standard Turing machines by reversible ones. So far only
  upper bounds for the tradeoff based on the pebble game have been published. Here we give
  a recursion for the time optimal solution of the pebble game given a space bound. We
  analyze the recursion to obtain an explicit asymptotic expression for the best
  time-space product."

  This is the closest thing the literature has to the question's exact object: it names
  **the time-space product** as the quantity to optimize, and it is a *product*, not a
  constant.

- **Královič 2004**, *Time and space complexity of reversible pebbling*, RAIRO-ITA
  38(2):137-161 (eudml.org/doc/245602, abstract opened). Verbatim: "Introduced by Bennett,
  a reversible pebble game is an abstraction of reversible computation that allows to
  examine the space and time complexity of various classes of problems. … Using this
  technique we show that the time needed to achieve optimal space for chain topology is
  Ω(n lg n) for infinitely many n and we discuss time-space trade-offs for chain. Further
  we show a tight optimal space bound for the binary tree of height h of the form
  h + Θ(lg* h) … These results give an evidence that reversible computations need more
  resources than standard computations."

  Concrete space–time tradeoff, exact on two structures (chain, binary tree), and the
  honest word "evidence."

- **Kornerup, Sadun, Soloveichik 2025**, *Tight Bounds on the Spooky Pebble Game:
  Recycling Qubits with Measurements*, Quantum 9, 1636, arXiv:2110.08973 (abstract opened).
  Verbatim: "for all ε ∈ (0,1], any classical computation requiring time T and space S can
  be implemented on a quantum computer using only O(T/ε) gates and O(T^ε S^{1-ε}) qubits.
  This improves on the best known bound for the reversible pebble game with that number of
  qubits, which uses O(2^{1/ε} T) gates."

  The current frontier of the same curve, now with qubits: `T^ε S^{1-ε}` is the product
  read as a family.

### W2. Inverting functions: time–memory tradeoffs

- **Dinur & Golovnev 2026**, *Improved Time-Space Tradeoffs for 3SUM-Indexing*,
  arXiv:2512.04258v2 (HTML opened; §2.1 and §3.1 read). This paper states the inversion
  literature in exactly the question's terms. Verbatim:

  > "Hellman gave a heuristic algorithm for the Function Inversion problem with a
  > time-space tradeoff of T S² = Õ(N²), assuming that f is chosen uniformly at random."

  > "Fiat and Naor made Hellman's algorithm rigorous … T S² = Õ(N³ · C(f)) … This leads to a
  > worst-case time-space tradeoff of T S² = Õ(N³/S) (i.e., T S³ = Õ(N³)) for inverting any
  > function."

  > Theorem 3.3 "[Fiat–Naor] For every 0 ≤ δ ≤ 1, there is an (S,T)-algorithm for Function
  > Inversion with space S = Õ(N^{1−δ/3}) and T = Õ(N^δ)."

  So the canonical curve is `T·S² = Õ(N²)` **heuristically** (Hellman) and `T·S³ = Õ(N³)`
  **rigorously** (Fiat–Naor). Both are *algorithms*: upper bounds on time for a given space.

- **Hellman 1980**, *A cryptanalytic time-memory trade-off*, IEEE Trans. Inf. Theory
  26(4):401-406. *(Primary not opened; account read in Dinur–Golovnev and in the
  algorithm.tamnd.com page, which states the matrix stopping rule `m t² = N` and
  `T M² = N²`, e.g. `T = M = N^{2/3}`, success about 55%.)*

- **Fiat & Naor 1991**, *Rigorous time/space tradeoffs for inverting functions*, STOC.
  *(Primary not opened; read as Theorem 3.3 and §2.1 of Dinur–Golovnev.)*

- **Barkan, Biham & Shamir 2006**, *Rigorous bounds on cryptanalytic time/memory
  tradeoffs*, CRYPTO. *(Primary not opened; cited in both secondary pages as a lower bound
  for a broad class of chain-based schemes.)* This is the important negative fact: the
  proven lower bounds are **restricted to a class of algorithms**, not to inversion in
  general.

### W3. Pebbling hardness

- **Demaine & Liu 2017**, *Inapproximability of the Standard Pebble Game and Hard to Pebble
  Graphs*, WADS 2017, arXiv:1707.06343 (abstract opened). Verbatim: "it is PSPACE-hard to
  determine the minimum number of pebbles to an additive n^{1/3−ε} term for all ε > 0 …
  using constant k pebbles requires Ω(n^k) moves to pebble in both the standard and
  black-white pebble games."

  So optimizing the curve in general is hard, and the `Ω(n^k)` move bound for constant
  pebbles is the exact shape of "space fixed, time explodes."

### What the world does **not** have

No opened source proves a general, unconditional `S · T ≥ X(f)` for inverting an arbitrary
function with `X(f)` non-trivial. What exists is: (i) algorithms with curves; (ii) lower
bounds in restricted models (chain-based schemes; pebble games on fixed DAGs); (iii) the
trivial counting floor. That is a literature of **frontiers**, not of one invariant.

---

## TRIANGULATE

Order: the figures' verdict first, then the world as corroborating / silent / conflicting.

1. **The product form.** Figure verdict: the product is a composition needing a middle
   term (Fig 13 :75-76), and the two currencies do not add (Fig 12 :125-130).
   **World corroborates**: Knill names "the best time-space product"; Hellman/Fiat–Naor
   write `T S²`, `T S³`; Královič and Kornerup et al. write space as a function of time
   along a curve. The world uses the product exactly as the figures say it must be used:
   as a curve, never as a conserved number.

2. **Space and time are not one quantity.** Figure verdict: Fig 13 :35-36. **World
   corroborates**: no source treats `S` and `T` as interchangeable; every tradeoff is
   asymmetric (`T` on one side, a power of `S` on the other), and the powers differ by
   model (2 heuristic, 3 rigorous). The asymmetry is measured, not stipulated.

3. **Memory bites where heat does not.** Figure verdict: Fig 12 :107-110 (the record
   boundary) + Fig 13 :14 (energy directionless alone). **World corroborates**: the entire
   reversible-pebbling literature exists precisely because a reversible computation pays
   no erasure heat and must still pay memory or recomputation. Královič's chain result
   (`Ω(n lg n)` time for optimal space) is a memory–time bill with zero heat. This is the
   loop's clearest HELD piece.

4. **No class-level invariant.** Figure verdict: Fig 8 :40-43 (underivable vs
   unreachable-at-budget are different facts) + Fig 14 :90-94 (a frame cannot score itself)
   + Fig 6 :49 (the curve is inside the closure). **World corroborates**: the proven
   general bounds are algorithms; the lower bounds are model-restricted; approximating the
   pebbling optimum is PSPACE-hard. The world is *silent* on any general `X(f)` beyond the
   counting floor, and that silence is exactly the figure's "underivable" face.

5. **The counting bound is a different animal.** Figure verdict: it is one currency (bits),
   so it is legal as information but is not a *price* (Fig 12 :125-130). **World
   corroborates**: the counting floor `S + T log N ≥ log N` (elementary: `S` advice bits
   plus `T` queries each with at most `N` answers must distinguish `N` preimages) is
   **additive in bits**, while every algorithmic tradeoff is **multiplicative** in
   `(T, S)`. The two are not the same invariant, and comparing them is a category error the
   figures already name. *(The counting inequality is arithmetic, stated here as such, not
   a lower-bound attempt.)*

6. **Energy vs space–time.** Figure verdict: different terms covering different laws
   (Fig 13 :63-68). **World corroborates by absence**: no source in the inversion
   literature derives its bounds from Landauer's principle; the reversible-pebbling bills
   are combinatorial, not thermodynamic. There is no conflict, and no derivation either.

No conflict between the figures and the world was found. The relations are:
corroborates (1-6), silent (a general class-level `X(f)`), and one gap (whether the
substrate-dependence of Fig 12 :108 can be removed).

---

## THE LEGO LIST

Each piece is the smallest independently-checkable claim, with its status. HELD = the
figures and the opened world agree; OWED = a named mint is required and not bought;
UNREACHABLE = the reading that would settle it is named and out of reach from inside; GAP =
the record is silent.

1. **HELD.** `space × time` is not a primitive product: it is `space → record → time`
   (Fig 13 :75-76). The record is the bond.
2. **HELD.** The two currencies (bits, actions) do not add; the honest object is a Pareto
   curve, not a scalar (Fig 12 :125-130; corroborated by `T S²`, `T S³`, `T^ε S^{1−ε}`).
3. **HELD.** The record boundary is a cost boundary: recorded → lookup, dropped → re-derived
   (Fig 12 :107-110). This is the bite heat does not have.
4. **HELD.** Reversible computation pays memory/recomputation with zero erasure heat;
   chain optimal space costs `Ω(n lg n)` time; binary tree optimal space is
   `h + Θ(lg* h)` (Královič 2004).
5. **HELD.** The heuristic and rigorous inversion curves are `T S² = Õ(N²)` and
   `T S³ = Õ(N³)`; the lower bounds are model-restricted (Hellman 1980; Fiat–Naor 1991;
   Barkan–Biham–Shamir 2006, all via Dinur–Golovnev 2026 except as noted).
6. **HELD.** Optimizing the pebble curve is PSPACE-hard to approximate; `k` pebbles can
   force `Ω(n^k)` moves (Demaine–Liu 2017).
7. **OWED (mint: `the inversion frontier`).** A per-object function `X(f)` such that the
   frontier is `S · T ≥ X(f)`. The only candidate the loop finds is the round-trip gap
   `R_T` (Fig 4 :27-32; Symbols :76-78), which is per object, not a class constant. It is
   not bought: no source proves the frontier equals `R_T`, and the figures only say the gap
   is "the measurement of what the coarser description cannot hold."
8. **OWED (mint: `the record-crossing cost`).** A proof that the substrate-dependence of
   Fig 12 :108 is removable, or that it is not. The figures make it conditional
   ("depends on the substrate"); the world's pebbling models are exactly one substrate.
9. **UNREACHABLE (reading: `the class-level tradeoff separator`).** A theorem of the form
   "some class cannot be inverted below the frontier." Named and out of reach from inside:
   it is the same lower-bound wall (Fig 8 :34-37, Fig 14 :90-94), and no frame certifies it
   for itself. This is the route ceiling; the loop does not attempt it.
10. **UNREACHABLE (reading: `the conserved action`).** An *invariant* in the strict
    physics sense (a conserved quantity, a Noether charge) for `S × T`. The figures give
    none: space and time are states, not conserved quantities (Fig 13 :9-14), and only
    energy is named conserved. What exists is a constraint, not an invariant.
11. **GAP.** Whether the product is the right scalarization at all. The figures say the
    currencies do not add (Fig 12 :125-130); they do not say the product is the unique
    composition. The world uses products because they are convenient frontiers, not
    because anything proves the product is canonical.

---

## VERDICT

**The space–time action bound is a reading, not an invariant.**

- `Space × time` is not the computational image of `energy × time`. Space, time and
  energy are three terms, not three readings of one quantity (Fig 13 :35-36), and only
  energy is conserved (Fig 13 :14). There is no conserved "action" here; there is a
  frontier. **An invariant in the strict sense is UNREACHABLE** (piece 10).

- **The middle term of the product is the record** (Fig 13 :75-76), and **the record
  boundary is exactly where the bound bites when heat does not** (Fig 12 :107-110):
  reversible computation erases nothing, so the thermodynamic bill is zero, but the record
  either crosses the boundary (paid in space) or is re-derived (paid in time). This is
  **HELD**, and it is the loop's answer to "does it bite where energy does not": yes, in
  the reversible regime, and the bite is combinatorial, not thermodynamic.

- **Is there a class-level invariant `S · T ≥ X(f)`?** The *form* is legal, the *content*
  is **OWED**. The literature has curves, not one invariant: `T S² = Õ(N²)` heuristic,
  `T S³ = Õ(N³)` rigorous, exact pebbling tradeoffs on chains and trees, and model-
  restricted lower bounds (Hellman 1980; Fiat–Naor 1991; Královič 2004; Kornerup et al.
  2025; Dinur–Golovnev 2026; Barkan–Biham–Shamir 2006 via). No opened source proves a
  general `X(f)` beyond the trivial counting floor, and the counting floor is additive in
  bits while the tradeoffs are multiplicative in `(T, S)` (piece 5).

- **Does the resource-tradeoff route dodge the barrier?** Partly, and it is the honest
  reason it is worth running. It is not a circuit lower bound: it aims at a *curve*, which
  is a weaker target, and curves are exactly what restricted models (pebbles, branching
  programs, chain schemes) have proved. So the route **helps** in that it produces real
  theorems where a separation produces none. It **does not help** at the sharp end: proving
  the curve optimal for general `f` is the same lower-bound wall, and the frame cannot
  certify it (Fig 8 :34-37; Fig 14 :90-94; Fig 6 :49). This is the route-ceiling clause:
  what the literature has is reported; nothing against a circuit class is attempted.

**Reversal conditions.** The verdict flips if any of these lands:

1. an unconditional `S · T = Ω(N^{1+δ})` (or similar) for inverting a random function, or a
   proof that Hellman's `T S² = Õ(N²)` is optimal for all algorithms — the frontier becomes
   an invariant (would move pieces 7, 9, 10);
2. an inversion algorithm with sublinear space and polynomial time for a general one-way
   function — the record boundary would stop being a cost boundary (would refute pieces 3,
   8);
3. a case where the two currencies *sum* rather than multiply in the optimum — would refute
   the two-currency reading (piece 2);
4. a substrate in which re-derivation is free (a lookup from outside) — would empty the
   "memory is the action currency" claim (pieces 3, 8);
5. a proof that a space–time tradeoff *separates* a class — would move the wall and make
   the question a separation after all (piece 9; not attempted here).

Until one of those lands: the product is **HELD as the record's price**, the frontier is
**OWED as a per-object function**, the conserved invariant is **UNREACHABLE**, and the
separator is **UNREACHABLE**. The record's next room is the substrate question (piece 8),
because that is where the figures' conditional and the world's one model meet.

---

## SOURCES

**Figures** (primary, verbatim): `watson/FIGURES_TEXT.md` — Fig 1, 2, 4, 6, 8, 9, 10, 12,
13, 14, Symbols. Lines quoted in place above.

**World** (opened directly):
- Richard Královič, *Time and space complexity of reversible pebbling*, RAIRO-ITA
  38(2):137-161, 2004. eudml.org/doc/245602 (abstract opened).
- Emanuel Knill, *An analysis of Bennett's pebble game*, arXiv:math/9508218, 1995
  (abstract opened).
- Niels Kornerup, Jonathan Sadun, David Soloveichik, *Tight Bounds on the Spooky Pebble
  Game: Recycling Qubits with Measurements*, Quantum 9:1636, 2025; arXiv:2110.08973
  (abstract opened).
- Erik D. Demaine, Quanquan C. Liu, *Inapproximability of the Standard Pebble Game and Hard
  to Pebble Graphs*, WADS 2017; arXiv:1707.06343 (abstract opened).
- Itai Dinur, Alexander Golovnev, *Improved Time-Space Tradeoffs for 3SUM-Indexing*,
  arXiv:2512.04258v2, 2026 (HTML opened; §2.1, §3.1 read).
- *Hellman time-memory tradeoff*, algorithm.tamnd.com (secondary reference page, no
  author; opened for the `T M² = N²` statement and the matrix stopping rule).

**World** (secondary only, explicitly not opened as primary):
- Martin E. Hellman, *A cryptanalytic time-memory trade-off*, IEEE Trans. Inf. Theory
  26(4):401-406, 1980 — read via Dinur–Golovnev §2.1 and the tamnd page.
- Amos Fiat, Moni Naor, *Rigorous time/space tradeoffs for inverting functions*, STOC 1991
  — read via Dinur–Golovnev Theorem 3.3.
- Elad Barkan, Eli Biham, Adi Shamir, *Rigorous bounds on cryptanalytic time/memory
  tradeoffs*, CRYPTO 2006 — citation only, via the two secondary pages.
- Charles H. Bennett, *Time/space trade-offs for reversible computation*, SIAM J. Comput.
  18(4):766-776, 1989 — reference [1] in Královič 2004; the primary was not opened.

**Counts.** 5 web searches run (the cap). 6 world sources opened directly; 4 read only
through opened secondaries and labelled as such above.
