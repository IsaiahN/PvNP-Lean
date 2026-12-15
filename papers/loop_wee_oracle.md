# WATSON-Tether loop - Is GapLearn hard at sigma_1 relative to Wee's oracle?

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read at the governing
lines), the banked relativizing-branch loop (`loop_relativizing_branch.md`), the
banked approximator loop (`loop_approximator.md`), and the published sources
opened this run (listed in SOURCES; nothing is cited that was not read).

No claim about P vs NP is made anywhere in this note. No lower bound against any
circuit class is attempted. Where a source states a collapse or a separation of
relativized classes, it is reported as the source states it, never asserted about
the unrelativized world. An oracle reading is a CONTACT, never a verdict on the
unrelativized world.

---

## QUESTION

Relative to Wee's oracle `O` (Wee, TCC 2006, "Finding Pessiland"), is `GapLearn`
**hard** at the factor `σ1 = ℓ/polylog ℓ`?

Why it matters (established by the parent loop, `loop_relativizing_branch.md`):
HN26 (STOC 2026 / ECCC TR26-052) reduce ruling out Pessiland to closing the gap
between `σ1 = ℓ/polylog ℓ` and `σ2 = O(ℓ)` in the approximation factor of `GapLearn`
(Corollary 1.6), and they leave open whether the `σ1` improvement of Theorem 1.5
can be had by relativizing proofs. Wee's oracle already witnesses Pessiland, so it
is the natural candidate witness for a `σ1` barrier:

- **HARD at σ1 relative to O**: a relativizing barrier is confirmed for the
  specific improvement; the proof must be non-relativizing.
- **EASY at σ1 relative to O**: that oracle does not bar the improvement, and a
  relativizing proof is not excluded by the only known Pessiland oracle.

The residual `R` is the pair (hard-at-σ1, easy-at-σ2) read **per oracle and per
convention**, never averaged (Fig 1 :19, :28).

Sub-questions:

1. What exactly does Wee's oracle realize - which worlds does it separate, what
   is true relative to it?
2. Does HN26's Corollary 1.6 hold relative to it? What is the smallest missing
   lemma?
3. What would a proof of `σ1`-hardness relative to the oracle need? Would it be
   relativizing itself?
4. What do the figures say about an oracle as a frame whose closure differs?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R's arity.** The question has three slots, read separately:

| slot | the object | the quantifier |
|---|---|---|
| a | the target statement: `(GapLearn^O at σ1, D) ∉ HeurBPP^O for some D^O` | a sentence about one fixed oracle |
| b | the convention for the relativized definition: does the hypothesis `h` get `O`? | a definitional choice, not a theorem |
| c | the oracle `O = (V^π, V_f, T, PSPACE)` | fixed (Wee's construction) |
| d | the reading: hard / easy | two, asymmetric |

**R's symmetry.** Strongly **asymmetric**. *Hard* needs one distribution `D^O` and
a lower bound against every `HeurBPP^O` algorithm; *easy* needs one algorithm for
every `D^O`. One algorithm kills every hardness claim at that oracle; one hard
distribution kills every easiness claim. The burden is one-sided in the same way
as the parent loop's (Fig 6 :41-43: what is reachable is derived and can fall; a
single refusal term removes the reach).

**R's scale.** Class-scale, and per-oracle: all algorithms in `HeurBPP^O`, all
samplable `D^O`, `ℓ` polynomial in `n`. No finite record decides it; every row is
oracle-scoped and convention-scoped.

**Domains, by actors / currency / anchor.**

| | this question |
|---|---|
| **actors** | the four components of `O` (a permutation verification oracle `V^π`, a function verification oracle `V_f`, a trapdoor oracle `T`, a PSPACE oracle); the algorithm deciding `GapLearn^O`; the hypothesis `h`; the example oracle `E^O`; the instance distribution `D^O` |
| **currency** | two (Fig 12 :125-130): *bits* (the hypothesis length `s` and the factor `σ` that multiplies it) and *actions* (queries to `O` and samples from `E^O`) |
| **anchor** | `O`'s membership answers - they do not update on what the algorithm reports (Fig 2 :29-33) |

**Partition or union.** The question is a **union of two well-formed questions**
indexed by slot `b` (the hypothesis convention), not one question: the two
readings give different answers below, and the difference is not a matter of
effort. Fig 9 :4-5 governs: "Disagreements that do not shrink with effort, where
each rule keeps working well on a different subset, are not one hard question but
several well-formed ones. Split it rather than search."

**Order by dependency (Fig 3).** the inventory of `O` -> which classes collapse
relative to `O` -> the decision class of `GapLearn^O` -> the `σ1` verdict. Each
link consumes what the one above produces. The question lives at the third link.

---

## TETHER

Searched `FIGURES_TEXT.md` for: oracle, closure, barrier, import, contact,
frame, PSPACE, relativiz. Quoted verbatim before concluding; strain-tested.

### Fig 6 - closure, import, and the oracle as the frame whose closure differs

> Fig 6 :21-22 - "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :14 - "the only operator that moves the wall"

**Application.** The oracle is the frame whose closure differs (Fig 6 :23). Under
the standard reading of a relativized statement, every machine in the world has
`O` - so `O`'s atoms are in the closure of every actor. The question is which
atoms `O` contributes, and what they make reachable. This is the figure's answer
to sub-question 4: an oracle is not a wall around the world; it is an imported
primitive that expands the closure, and the world inside `O` composes with it.

> Fig 6 :17-20 - "atoms(Γ) + one / the imported primitive / mint can now reach φ* / closure expands; φ* now reachable"

**Application.** This is the governing line for what follows: if `O` supplies an
atom that makes the `σ1` target reachable, then the `σ1` target is reachable
relative to `O` - regardless of whether it is reachable unrelativized. The PSPACE
component of `O` is exactly such an atom (see WORLD), and the derivation below is
an instance of this line.

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** Two quantities, not one: the *record* (what `O` contains) only
grows; the *reach* (which targets are reachable) is derived and can fall. Adding
`V^π` to a PSPACE oracle can make a target fall out of reach even while the record
grows. So "Pessiland exists relative to O" and "GapLearn is easy at σ1 relative to
O" are not in tension by themselves - they are readings of different quantities
(record vs reach) - and only a characterization (Cor 1.6) would force them into
one.

### Fig 8 - the union surplus, and relativization barriers named

> Fig 8 :19-21 - "closures differ, so a surplus exists / but no residual is described / nothing was aimed; the union is mute"

> Fig 8 :27 - "1: describe R, then find the frame that already predicts its shape"

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

> Fig 8 :56-57 - "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

**Application.** `:19-21` is the exact shape of this loop: `O`'s closure and the
unrelativized closure differ, so a surplus exists; but the exact relativized
statement `R` (which machines read which coordinates) is not described in any
source, and until it is, "the union is mute". `:27` orders the work: describe `R`
first. `:56-57` is the discipline: relativization barriers are a *fitted* known
case, "not tested forward" - so Fig 8 licenses the shape, never the answer for
this statement.

### Fig 14 - the barrier as coordinate mismatch

> Fig 14 :163-165 - "the anti-argument clause: you cannot argue with the image on the surface - corrections are re-coordinations, never counter-projections. And the barrier is a coordinate mismatch: the universal reader's design excludes the target's coordinates (its pretext, its subtext), not merely its information."

> Fig 14 :216-217 - "SELF-CONSISTENT: every rule is governed by a figure line (the ledger above), and a strain sends the provision to re-census. BARRIER THEOREM: the no-translation theorems are its partial instances, and the reading-composition is named cost-open rather than assumed."

**Application.** The live definitional slot (`b`) is literally a question about
*which coordinates the hypothesis may read*: a plain `h` reads only the sample
strings; `h^O` reads the oracle's membership bits as well. Fig 14 :163-165 says a
barrier is a coordinate question, not an information shortage - which is exactly
why this loop's split matters and why it is not settled by counting anything.
`:216-217` says barriers are *partial* instances with the composition cost-open:
the figure predicts a barrier would be local, not total.

### Fig 9 - verdict, lookup, narrowing; filters vs witnesses

> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

> Fig 9 :43-44 - "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." / "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

**Application.** An oracle reading is a contact, not a verdict on the unrelativized
world (`:60`). A failed search for a barrier oracle is not a proof that none exists
(`:44`). The verdict here is about the *oracle*, and every verdict below is
scoped to `O`.

### Fig 2 - the anchor

> Fig 2 :29-33 - "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... If it moves when you push on it, it is not an anchor."

**Application.** `O` is the anchor: it answers membership and does not update on
what the algorithm or the prover reports. Two algorithms reading the same `O` are
not independent witnesses.

### Fig 1, Fig 12, Fig 5 - per object, two currencies, gap kinds

> Fig 1 :19 - "The residual is indexed by object slot, not aggregated."

> Fig 1 :28 - "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."

> Fig 12 :125-130 - "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. ... Summing them into one figure is the error this names, not the fix for it."

> Fig 5 :10-14 - "sort the gap into four kinds / held: the model was right, nothing owed / new: extend perception, aim the probe here / mis-attached: refit what you have, do not invent / mechanism broken: a new term is owed"

**Application.** The two convention readings are two object slots; they are kept
apart, never averaged. The `σ1` question trades actions (samples, oracle queries)
for bits (hypothesis length), and the two prices are held apart. The gap between
"easy" and "hard" at `O` sorts, below, as **mis-attached** in one reading and
**new** in the other - refit the convention, not invent a new oracle.

### Strain tests

1. **"Atom" language.** The figures' import is over atoms in a library; a PSPACE
   oracle is not an atom, and `GapLearn` is not a term in a library. The transfer
   holds for the *closure-internal vs imported* distinction; the word strains.
   Recorded as strain, not conflict.
2. **Fig 8 :56-57 is retrospective.** It names relativization barriers as a
   fitted case "not tested forward". Reading it as a forward prediction for this
   statement would be exactly what the figure forbids. The figure verdict is
   deliberately thin.
3. **Fig 14 :163-165 is about a "universal reader", not an oracle machine.** The
   coordinate-mismatch reading transfers because a relativizing proof is a reader
   uniform in the oracle. Recorded as strain.
4. **The figures say nothing about PSPACE oracles.** No figure line names
   `GapLearn`, `σ1`, PSPACE, coAM, OWF, or the hypothesis convention. The bridge
   from the figures' closure/import distinction to a proof-technique class is the
   reader's inference.

---

## WORLD

Sources opened this run. Tether figures remain primary; these corroborate.

### 1. Wee 2006 - what the oracle is (read from the full text)

H. Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442, DOI
10.1007/11681878_22. Opened: the author's PDF (full text, 14 pages, extracted).

> "Theorem 1. There exists an oracle relative to which there exists a strongly hard-on-average language in NP ∩ coNP, but no one-way functions. Furthermore, there is a 2-round public-coin argument system with poly-logarithmic communication complexity for a language that lies within NP but outside BPTime(2^o(n))."

> "Theorem 2. There exists an oracle relative to which there exists a strongly hard-on-average language in NP, but no auxiliary-input one-way functions."

The construction itself (Construction 2, which establishes Theorem 1):

> "For each n ∈ N, we have an oracle (Vπ, Vf, T), for some appropriate choices of f ∈ Fn,3n and {πy ∈ Π_O(log2 n) | y ∈ {0,1}^3n}. In addition, we provide access to a PSPACE oracle."

The same line is in Construction 1 (the Impagliazzo-Rudich review: "In addition,
we provide access to a PSPACE oracle.") and in Construction 3 (Theorem 2: "In
addition, we provide access to a PSPACE oracle.").

The hardness and the OWF exclusion, as Wee argues them:

> "Ruling out one-way functions. The analysis is virtually identical to that for the Impagliazzo-Rudich Pessiland, since a polynomial-time oracle Turing machine is unlikely to query (Vπ, Vf, T) at any input where the answer is neither 0 nor ⊥. ... However, we do not know how to rule out every auxiliary-input one-way function for this construction."

> (Construction 1) "Using the PSPACE oracle, we may then invert MZ everywhere and thus MVπ almost everywhere."

> Lemma 5. "For all sufficiently large n, for every f ∈ Fn,3n, with probability 1 − 2^{-Ω(n log n)} over {πy} ... for all y ∈ {0,1}^3n and for all oracle circuits A of size n^{log n}, Pr_{x∼Uℓ}[A^{Vf,πy,{(πy′,πy′^{-1})|y′≠y}}(πy(x)) = x] < 2^{-n log n}"

**What `O` realizes (sub-question 1), read per object:**

- `O` = a family of oracles with four components: `V^π` (permutation verification),
  `V_f` (function verification), `T` (a trapdoor oracle for computing `π_y` and
  `π_y^{-1}` given a witness), and a PSPACE oracle.
- Relative to `O`: no (standard) one-way functions exist; a language in
  `NP ∩ coNP` is strongly hard on average; there is a non-trivial 2-round
  argument system for an NP language outside `BPTime(2^{o(n)})`.
- Relative to `O`: **PSPACE ⊆ P^O** - the PSPACE oracle is part of the world, so
  every machine with `O` can decide any PSPACE language in polynomial time. This
  is the structural fact the parent loop did not carry, and it is decisive below.
- Relative to `O`: **NP^O ⊄ P^O**. This loop's inference from Wee: the
  hard-on-average language is in `NP^O` and is hard for nonuniform polynomial time
  with `O` (Definition 2 of Wee), and `P^O ⊆ P/poly^O`; if `NP^O ⊆ P^O` the
  language would be easy, contradiction. (Note this does *not* conflict with
  `PSPACE ⊆ P^O`: the NP whose hardness Wee proves is `NP^O = NP^{Vπ,...}`, which
  contains more than the unrelativized NP; a PSPACE oracle absorbs only what is
  PSPACE-computable without `V^π`.)
- Wee's oracle does **not** by construction make `GapLearn` hard at `σ1`:
  `GapLearn` does not appear in Wee at all.

### 2. HN26 - Corollary 1.6 and Section 1.3 (read this run)

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1. Opened: the ECCC rev.1 text and
the ACM abstract.

> Corollary 1.6 (rev.1). "There exist functions ε(ℓ), γ(ℓ) = o(1), σ1(ℓ) = ℓ^{1−o(1)} and σ2(ℓ) = O(ℓ) such that Pessiland exists if and only if, for every sufficiently large ℓ ∈ N, the following two conditions hold: • (Gap{ε,γ}_{σ1(ℓ)}Learn[ℓ], D1) ∉ HeurBPP for some polynomial-time samplable distribution D1; and • (Gap{ε,γ}_{σ2(ℓ)}Learn[ℓ], D2) ∈ HeurBPP for every polynomial-time samplable distribution D2."

> "The first barrier is the relativization barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus non-relativizing proofs are necessary for ruling out Pessiland. In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22]). Thus, it may be possible that the inapproximability factor σ(n) = O(ℓ(n)) of Theorem 1.5 can be improved to σ(n) = ℓ(n)/polylog ℓ(n) by relativizing proofs, which is sufficient for ruling out Pessiland. Whether there is a relativizing barrier for improving Theorem 1.5 or not is left as an important open question."

> Theorem 1.3 (rev.1). "There exist functions ε(ℓ), γ(ℓ) = o(1), and σ(ℓ) = ℓ^{1−o(1)} such that the problem Gap^{ε(ℓ),γ(ℓ)}_{σ(ℓ)}Learn[ℓ] is NP-hard under randomized many-one reductions for every sufficiently large ℓ ∈ N."

`GapLearn` (Definition 1.2), as quoted in the banked record `loop_approximator.md`:
Yes: "There exists a linear-time program h of length s such that
Pr_{(x,b)∼E}[h(x) = b] ≥ 1 − ε(n)"; No: "For all programs h of length at most
s·σ(n), Pr_{(x,b)∼E}[h(x) = b] < 1/2 + γ(n)/2."

### 3. Ren-Santhanam 2022 - relativization for meta-complexity

H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity," STACS
2022, LIPIcs 219, 54:1-54:13, DOI 10.4230/LIPIcs.STACS.2022.54. Opened: the LIPIcs
record and the PDF text.

> "We show that a relativization barrier applies to many important open questions in meta-complexity. We give relativized worlds where: 1) MCSP can be solved in deterministic polynomial time, but the search version of MCSP cannot be solved in deterministic polynomial time, even approximately. ... 3) Levin's time-bounded Kolmogorov complexity Kt(x) can be approximated to a factor (2+ε) in polynomial time, for any ε > 0. 4) Natural proofs do not exist, and neither do auxiliary-input one-way functions. ..."

**What it establishes here.** The relativization status of meta-complexity is
*mixed*: some theorems relativize, and central questions have oracle worlds with
the opposite answer. Their `Kt`-approximation world (item 3) is the closest object
to `GapLearn`, whose quantity is the minimum description length of programs.

### 4. Baker-Gill-Solovay 1975 - the template

T. Baker, J. Gill, R. Solovay, "Relativizations of the P =? NP Question," SIAM J.
Comput. 4(4):431-442, 1975, DOI 10.1137/0204037. Opened: the SIAM abstract and the
original PDF text.

> "We construct a recursive set A such that P^A = NP^A. On the other hand, we construct a recursive set B such that P^B ≠ NP^B. Oracles X are constructed to realize all consistent set inclusion relations between the relativized classes P^X, NP^X, and coNP^X ..."

Known instance of `A` (read in the Cai lecture notes, UW-Madison CS 810, 2003,
scribes M. Lee, Y. Liu, U. Okpara): `A = QBF` gives `P^A = PSPACE = NP^A`. This is
the mechanism the `σ1` derivation uses: relative to a PSPACE oracle, an NP
question is a polynomial-time question.

### 5. Bounded relativization - the methodology

S. Hirahara, Z. Lu, H. Ren, "Bounded Relativization," CCC 2023, LIPIcs 264,
6:1-6:45, DOI 10.4230/LIPIcs.CCC.2023.6; ECCC TR23-070. Opened: the ECCC record and
the LIPIcs abstract.

> "For a complexity class C, we say that a statement is C-relativizing if the statement holds relative to every oracle O ∈ C. It is easy to see that every result that relativizes also C-relativizes for every complexity class C. On the other hand, we observe that many non-relativizing results, such as IP = PSPACE, are in fact PSPACE-relativizing."

> Proposition 1. "For every oracle O ∈ PSPACE, IP^O = PSPACE^O."

**What it establishes here.** The right relativization vocabulary is *bounded*:
"holds relative to every oracle in a class", not only "holds relative to every
oracle". Wee's `O` is not in PSPACE (a random permutation oracle is not a PSPACE
set), but `O` *contains* a PSPACE oracle, so `PSPACE ⊆ P^O` - the condition the
derivation needs is "contains PSPACE", which is weaker than "is in PSPACE" on the
algorithm side. The `IP = PSPACE` fact in their proposition is what makes the
`MA ⊆ PSPACE` route legitimate under relativization.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading. An oracle is a frame
whose closure differs (Fig 6 :23), and an imported atom expands the closure so
that a previously unreachable target becomes reachable (Fig 6 :17-20); the record
grows monotonically while the reach is derived and can fall (Fig 6 :41-43). A
surplus between differing closures exists but "the union is mute" until `R` is
described (Fig 8 :19-21, :27). Barriers are coordinate mismatches (Fig 14
:163-165), partial instances with the composition cost-open (Fig 14 :216-217), and
relativization barriers are a fitted case "not tested forward" (Fig 8 :56-57).
No figure decides whether *this* statement has a barrier.

**Corroborates.**

- *An oracle's atom expands the closure* (Fig 6 :17-20): Wee's construction
  explicitly includes a PSPACE oracle, so relative to `O`, PSPACE is inside
  `P^O`. Corroborated by Wee 2006 (Construction 2) and by BGS's `P^QBF = PSPACE`.
- *The barrier is a coordinate mismatch* (Fig 14 :163-165): the plain-vs-oracle
  hypothesis convention is exactly a question about which coordinates `h` reads.
  Corroborated by HN26's silence on the point (their Definition 1.2 says only
  "program h").
- *Record monotone, reach not* (Fig 6 :41-43): relative to `O` the record contains
  a PSPACE oracle (monotone growth) while the reach for the `σ1` target depends on
  the convention (can fall).
- *Barriers are partial* (Fig 14 :216-217): HN26 leave the `σ1` barrier question
  open rather than claiming a barrier.

**Silent.** No figure or source read says whether `GapLearn` is hard at `σ1`
relative to `O`. Wee does not mention `GapLearn`; HN26 do not relativize their
characterization; no source fixes the hypothesis convention under relativization.

**Conflicts / strain (a conflict re-censuses).**

1. **"Pessiland exists relative to O" vs "GapLearn easy at σ1 relative to O"
   (plain-h reading).** Cor 1.6 says Pessiland iff hard at `σ1` and easy at `σ2`.
   Relative to `O` the first conjunct would fail under the plain-h reading, so
   Cor 1.6 would not relativize to `O`. *Re-census:* no contradiction is read -
   HN26 themselves state Theorem 1.3 is non-relativizing, which is exactly what a
   failure of Cor 1.6 at some oracle would mean. The two statements are kept
   apart; the resolution is the non-relativizing step, not an error in either
   source.
2. **Relativization as barrier vs relativization as tool.** HN26 use a
   non-relativizing hardness theorem and speculate about a relativizing proof of
   the upper side. *Re-census:* they are different statements - hardness is a
   lower bound (non-relativizing here), easiness under `¬OWF` is an algorithm
   (relativizing so far). Fig 6 :41-43 matches: hardness is the recorded side,
   the algorithm the reachable side.
3. **Ren-Santhanam "barrier applies" vs "not fundamental".** *Re-census:* they
   explicitly hold both - the barrier is to current techniques, not to the truth
   of the questions.

No surviving conflict with the figures. The world search corroborates the *shape*
(barriers are real, partial, coordinate-based) and decides nothing about the
specific statement.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) /
UNREACHABLE (reading named) / GAP.

### HELD (established; each a solid piece)

1. **Wee's oracle contains a PSPACE oracle.** `O = (V^π, V_f, T, PSPACE)`.
   (Wee 2006, Construction 2 - "In addition, we provide access to a PSPACE
   oracle"; same in Constructions 1 and 3.)
2. **Relative to `O`: Pessiland.** A strongly hard-on-average language in
   `NP ∩ coNP` and no one-way functions. (Wee 2006, Theorem 1.)
3. **Relative to `O`: `PSPACE ⊆ P^O`.** Immediate from 1.
4. **Relative to `O`: `NP^O ⊄ P^O`.** This loop's inference from 2 and
   `P^O ⊆ P/poly^O` against Wee's Definition 2.
5. **`GapLearn ∈ MA ⊆ AM ⊆ IP = PSPACE` (unrelativized).** This loop's
   observation: the Yes case is checkable by sending the hypothesis `h` (poly
   length) and estimating its agreement from samples; in the No case no `h` of
   length `≤ sσ` passes. Standard inclusions then put it in PSPACE.
6. **Under the plain-hypothesis convention: `GapLearn^O` at `σ1` ∈ `BPP^O`, hence
   in `HeurBPP^O` - EASY at `σ1`.** This loop's derivation (see VERDICT 2).
7. **Therefore, under the plain-hypothesis convention, Cor 1.6 does not hold
   relative to `O`.** Pessiland holds at `O` while the hard-at-`σ1` conjunct
   fails.
8. **HN26's own report of the state:** Theorem 1.3 is non-relativizing; whether
   the `σ1` improvement has a relativizing barrier is open. (HN26 §1.3.)
9. **Relativization is mixed for meta-complexity.** Many central questions have
   oracle worlds answering opposite to expectation; some theorems relativize.
   (Ren-Santhanam 2022.)
10. **BGS template.** Relativizing techniques cannot settle questions whose
    relativized answers differ. (Baker-Gill-Solovay 1975.)
11. **Tether: an oracle is a frame whose closure differs; import expands the
    closure; barriers are coordinate mismatches and partial instances.**
    (Fig 6 :17-23, :41-43; Fig 8 :19-21, :56-57; Fig 14 :163-165, :216-217.)

### OWED (the mint is named)

1. **The exact relativized definition of `GapLearn`.** Does the hypothesis `h`
   (and the example oracle `E`, and the distribution `D`) get `O`? HN26 state no
   convention. Mint named: a convention clause in Definition 1.2. This is the
   smallest live piece.
2. **Under the oracle-hypothesis convention: is `GapLearn^O` hard at `σ1`?**
   Mint named: a relativized Corollary 1.4 (or a relativized Theorem 1.3) for
   `GapLearn^O` with `h^O`. It is not settled by this loop.
3. **A `σ1`-hardness at some oracle with `¬OWF` (a barrier witness), if one
   exists.** Mint named: an oracle `A` with `¬OWF^A` and `GapLearn^A` hard at
   `σ1` under a stated convention. Wee's `O` is not that oracle under the
   plain-hypothesis reading.
4. **The exact formulation of "improving Theorem 1.5".** Whether it is the
   equivalence at `σ1`, the implication `hard at σ1 ⇒ OWF`, or the algorithm
   under `¬OWF`; they are not literally the same sentence. Owed by HN26. (Carried
   from the parent loop.)

### UNREACHABLE (under which reading)

1. **Ruling out Pessiland relative to `O` by relativizing techniques.** Barred by
   Wee's oracle (HN26 §1.3). Named as a route-ceiling, not attempted.
2. **Settling the unrelativized `σ1` question from any oracle reading.** An
   oracle separation is a contact, not a verdict (Fig 9 :60). Named as a
   route-ceiling.
3. **A lower bound against a circuit class.** Not attempted (route-ceiling).

### GAP

1. **No figure line names `GapLearn`, `σ1`, a PSPACE oracle, or the hypothesis
   convention.** Fig 8 :56-57 names the barrier as a fitted surplus case but "not
   tested forward"; the bridge from closure/import to proof-technique class is the
   reader's inference.
2. **The hypothesis convention is not in any source read.** The two readings
   below are both defensible; the difference is a definition, not a theorem.
3. **No source relativizes Cor 1.6.** Whether it holds at `O` is this loop's
   derivation (plain-h) or open (h^O); nothing in HN26 says either.

**One sentence.** Wee's oracle is a frame whose closure differs, and it carries a
PSPACE atom that makes the `σ1` target PSPACE-decidable: under the plain-program
convention `GapLearn` is provably easy at `σ1` relative to it, so it is not a `σ1`
barrier; under the oracle-program convention the question stays open, and the
smallest missing piece is the convention itself.

---

## VERDICT

From the figures first, then the world. Each answer is scoped to `O` and to a
convention.

**1. What exactly does Wee's oracle realize?**
`O` is a family of oracles with four components: `V^π`, `V_f`, `T`, and a PSPACE
oracle (Wee 2006, Construction 2). Relative to `O`: (i) no one-way functions;
(ii) a strongly hard-on-average language in `NP ∩ coNP`; (iii) a 2-round
public-coin argument system with polylog communication for an NP language outside
`BPTime(2^{o(n)})`; (iv) `PSPACE ⊆ P^O`; (v) `NP^O ⊄ P^O`. The Theorem 2 oracle
(`V_f` + PSPACE) realizes `¬`aux-input-OWF and NP hard on average. It separates
hard-on-average NP from OWFs. It says nothing about `GapLearn` by construction.

**2. Does Corollary 1.6 hold relative to `O`? What is the smallest missing
lemma?**
- *Plain-hypothesis convention (h is a plain program): no.* `Pessiland^O` holds,
  but `GapLearn^O` is easy at `σ1` (the derivation below), so the hard-at-`σ1`
  conjunct of Cor 1.6 fails. The smallest missing lemma would be a proof that
  `GapLearn^O` at `σ1` ∉ `HeurBPP^O` for some `D^O` - and under this convention
  that lemma is false, not merely unproved.
- *Oracle-hypothesis convention (`h^O`): undetermined.* The smallest missing
  lemma is the same relativized `σ1` hardness, now not known to be false.

**The derivation (this loop's, plain-hypothesis convention; marked as an
inference, not a source claim).**

1. `GapLearn ∈ MA` (HELD 5). The verifier receives `h` of length `s`, draws
   `N = poly` samples from `E`, and accepts iff the empirical agreement exceeds a
   threshold between `1/2 + γ/2` and `1−ε`. With `N = O((sσ1 + 1)/δ²)` samples the
   union bound over all `2^{sσ1+1}` programs `h` of length `≤ sσ1` estimates all
   their agreements within `δ` simultaneously, where `δ` is a third of the promise
   gap.
2. Hence `GapLearn ∈ PSPACE`: sample `N` times, then quantify over all `h` (poly
   space per `h`, exponential time in all) and compare each empirical agreement.
3. Relative to `O`, this algorithm runs in `P^O`: it makes poly queries to `E^O`,
   and its one remaining question, "does there exist `h` of length `≤ sσ1` with
   empirical agreement `≥ θ`?", is an *unrelativized* NP statement (the samples
   are fixed strings and `h` is a plain program), hence in PSPACE, hence answered
   by the PSPACE oracle in `O` in one query.
4. So `GapLearn^O` at `σ1` ∈ `BPP^O ⊆ HeurBPP^O` for every `D^O`: **EASY at
   `σ1`**.
5. By contrast, under the `h^O` convention step 3's question becomes
   `NP^O`, and relative to `O` `NP^O ⊄ P^O` (HELD 4): the PSPACE oracle does not
   answer it. That is where the two conventions part.

**3. What would a proof of `σ1`-hardness relative to the oracle need? Would it be
relativizing itself?**
It would need a distribution `D^O` samplable with advice `ℓ` and a proof that
every `BPP^O` algorithm fails on it - equivalently, a relativized Corollary 1.4
(or Theorem 1.3) under the chosen hypothesis convention. The coAM route is not
available in general: relative to `O`, `AM^O ⊇ NP^O ⊄ P^O` (since `NP ⊆ AM`
relativizes), so the AGGM conclusion is not vacuous at `O`. Would such a proof be
relativizing? If it worked for every oracle `A`, it would prove hardness at every
oracle; under the plain-hypothesis convention that is already false at `O` (the
derivation), so a plain-convention hardness proof cannot be relativizing. Under
the `h^O` convention no such contradiction is known, and the question stays open.
In either case, a proof of hardness at `O` alone is oracle-specific, not a
relativizing proof of the unrelativized statement, and settles nothing about the
unrelativized world (Fig 9 :60).

**4. What do the figures say about an oracle as a frame whose closure differs?**
Fig 6 :23: "No frame escapes its own closure. The bound moves only on contact
with a frame whose closure differs." The oracle is that frame; import is "the only
operator that moves the wall" (Fig 6 :14). Fig 6 :17-20 gives the mechanism:
"the imported primitive / mint can now reach φ* / closure expands; φ* now
reachable" - which is literally the derivation above: the PSPACE atom is the
imported primitive and the `σ1` target is `φ*`. Fig 6 :41-43 keeps two quantities
apart: the record only grows, the reach can fall. Fig 8 :19-21 warns that the
surplus alone is mute until `R` is described; `R` here is not fully described
because the hypothesis convention is missing. Fig 14 :163-165 says the barrier, if
any, is a coordinate mismatch - which is exactly the convention question.

**5. What is the smallest live piece?**
**The exact relativized definition of `GapLearn`** - whether the hypothesis `h`
gets the oracle. It is one definitional clause, owed by HN26, and it decides the
answer at Wee's oracle: plain `h` -> EASY (proved); `h^O` -> OWED. A still smaller
piece is the parent loop's OWED 4, the exact formulation of "improving Theorem
1.5", because the three formulations are not literally one sentence.

**What the assigned question answers.** "Is `GapLearn` hard at `σ1` relative to
Wee's oracle?" - **Not established, and under the plain-program convention
provably not (EASY). Under the oracle-program convention it stays open (OWED).**
In neither reading is Wee's oracle shown to witness a `σ1` relativizing barrier,
so it does not by itself confirm the barrier horn.

**Cost if wrong.** Reading the barrier as confirmed when it is not would abandon
a relativizing route prematurely (cost: a technique class given up); reading it as
absent when it is there would spend effort minting inside a closure that cannot
contain the answer (Fig 6 :21). Both are recoverable by settling the convention,
which is why that is the live piece.

**Undoable.** Yes. The record is additive: a refutation "adds a term that refuses;
it removes nothing" (Fig 6 :42-43). Every row is oracle-scoped and
convention-scoped, and re-readable.

**Reversed by.** (i) A statement in HN26 (or a later version) fixing the
hypothesis convention - decides which reading is `R`'s. (ii) Under `h^O`, a proof
that `GapLearn^O` at `σ1` ∉ `HeurBPP^O` for some `D^O` - would confirm the barrier
at Wee's oracle. (iii) Under `h^O`, a proof that it is easy - would complete the
EASY verdict. (iv) A relativizing proof of the `σ1` improvement (would settle the
proof horn at every oracle and force a re-reading of Cor 1.6). (v) A
non-relativizing proof of the improvement (answers HN26, leaves the barrier
question moot). It is *not* reversed by an oracle separation read as a verdict on
the unrelativized statement, nor by any P vs NP claim (none is made).

**No-claim check.** No P=NP or P≠NP claim is made. No OWF-exists or
OWF-does-not-exist claim is made (the `¬OWF` at `O` is reported as Wee states it,
about the relativized world). No Pessiland-holds or Pessiland-is-ruled-out claim
is made about the unrelativized world. No lower bound against any circuit class is
attempted. Relativized facts are reported as the sources state them, about oracle
classes; the unrelativized conditions are reported as definitions and open
implications. P VS NP: OPEN.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 5, 6, 8, 9, 12, 14
  quoted at the governing lines; searched for oracle, closure, barrier, import,
  contact, frame, relativiz).
- `PvNP-Lean/papers/loop_relativizing_branch.md` - the parent loop (the question
  this loop narrows).
- `PvNP-Lean/papers/loop_approximator.md` - the banked approximator loop (the
  σ1/σ2 interval; quotes HN26 Definition 1.2).
- `PvNP-Lean/papers/pessiland_frontier.md` - the third assembly.

**World search (secondary; opened this run).**
- H. Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442, DOI
  10.1007/11681878_22 - author's PDF, full text (Theorem 1, Theorem 2,
  Constructions 1-3, Lemmas 5-6).
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
  DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1 - ECCC rev.1 text (Corollary
  1.6, Theorem 1.3, Section 1.3), ACM abstract.
- H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity,"
  STACS 2022, LIPIcs 219, 54:1-54:13, DOI 10.4230/LIPIcs.STACS.2022.54 - LIPIcs
  record and PDF text (abstract).
- T. Baker, J. Gill, R. Solovay, "Relativizations of the P =? NP Question,"
  SIAM J. Comput. 4(4):431-442, 1975, DOI 10.1137/0204037 - SIAM abstract, original
  PDF text; `A = QBF` fact from J.-Y. Cai, CS 810 lecture notes, UW-Madison, 2003
  (scribes M. Lee, Y. Liu, U. Okpara).
- S. Hirahara, Z. Lu, H. Ren, "Bounded Relativization," CCC 2023, LIPIcs 264,
  6:1-6:45, DOI 10.4230/LIPIcs.CCC.2023.6; ECCC TR23-070 - ECCC record and LIPIcs
  abstract (definition of C-relativizing; Proposition 1).

**Named within the sources but not opened this run (not cited for any claim).**
- R. Impagliazzo, S. Rudich - the first relativized Pessiland construction
  (attributed by Wee 2006).
- A. Akavia, O. Goldreich, S. Goldwasser, D. Moshkovitz (AGGM06) - nonadaptive
  reduction barrier.
- K. Ko 1991; S. Hirahara FOCS 2022 - the non-relativizing `σ1` hardness, as cited
  by HN26.
- R. Impagliazzo, L. Levin 1990; Hirahara-Nanashima FOCS 2023 - the `O(ℓ)`
  no-OWF learner, as cited by HN26.
- Goldwasser-Sipser, Shamir (IP = PSPACE); Savitch.
