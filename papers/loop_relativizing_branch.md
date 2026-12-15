# WATSON loop - Relativizing proof or relativizing barrier for the polylog improvement?

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read at the governing
lines), the banked approximator loop (`loop_approximator.md`), and the published
sources opened this run (listed in SOURCES; nothing is cited that was not read).

No claim about P vs NP is made anywhere in this note. No lower bound against any
circuit class is attempted. Where a source states a collapse or a separation of
relativized classes, it is reported as the source states it, never asserted about
the unrelativized world.

---

## QUESTION

The approximator loop (`loop_approximator.md`) narrowed the Pessiland frontier
to one piece: under no OWF, the `O(ℓ)` average-case approximator of the MDL
quantity would have to be improved to the small factor `σ1 = ℓ/polylog ℓ`
(equivalently `ℓ^{1-o(1)}`). Hirahara and Nanashima (STOC 2026 / ECCC TR26-052
rev.1) leave open a *methodological* sub-question about that piece:

> "it may be possible that the inapproximability factor σ(n) = O(ℓ(n)) of
> Theorem 1.5 can be improved to σ(n) = ℓ(n)/polylog ℓ(n) by relativizing
> proofs, which is sufficient for ruling out Pessiland. Whether there is a
> relativizing barrier for improving Theorem 1.5 or not is left as an important
> open question." (HN26, Section 1.3)

So the question in effect terms: **is the next step a relativizing proof, or is
there a relativizing barrier?** Each horn leads somewhere different:

- *relativizing proof*: the improvement is provable by a technique valid for
  every oracle; that would rule out Pessiland (HN26's claim);
- *relativizing barrier*: there is an oracle relative to which the improvement
  fails; the proof must be non-relativizing, and the frontier moves to the
  non-relativizing technique classes.

Sub-questions:

1. What exactly would a relativizing proof of the polylog improvement look like?
2. Is there a relativizing barrier - an oracle where the improvement fails?
   What does HN26 Section 1.3 say?
3. What is the status of relativization for meta-complexity statements in
   general?
4. If the barrier is relativizing, what technique class remains? What does that
   imply for the frontier?
5. What is the smallest live piece?

The residual `R` is the pair (proof-horn, barrier-horn), read per oracle and
never averaged (Fig 1 :19, :28).

---

## DOMAIN CENSUS

**R's arity.** The question is a meta-statement about a proof technique, not a
numeric value. Its slots, read separately:

| slot | the object | the quantifier |
|---|---|---|
| a | the target statement: `¬OWF ⇒ GapLearn ∈ HeurBPP at σ1` (equivalently `GapLearn hard at σ1 ⇒ OWF`) | a sentence |
| b | the technique class: relativizing / non-relativizing | `forall` steps are oracle-invariant vs there is a step that is not |
| c | the oracle, `A`, the "frame" | `forall A` (for a proof) vs `exists A` (for a barrier) |
| d | the horn: proof or barrier | two, and they are not symmetric |
| e | the world condition: `¬OWF`, `OWF`, or neither | a definition, carried by `A` |

**R's symmetry.** Strongly **asymmetric**, and this is the loop's first reading.
A *relativizing proof* must hold at **every** oracle. A *relativizing barrier*
needs **one** oracle. One counterexample oracle kills every relativizing proof
of the statement; a thousand oracles agreeing with it prove nothing. The burden
is therefore one-sided: the barrier horn is cheap to confirm and expensive to
refute, the proof horn the reverse. (This is Fig 6 :41-43 read on the technique:
what is reachable can fall, and a single refusal term removes the reach.)

**R's scale.** Class-scale: all oracles `A`, all polynomial-time algorithms and
samplable distributions with oracle access, `ℓ` polynomial in `n`. No finite
record decides it; any row is oracle-scoped.

**Domains, by actors / currency / anchor.**

| | this question |
|---|---|
| **actors** | the prover; the oracle `A`; the learner (approximator); the OWF; the distribution `D`; the reduction |
| **currency** | two (Fig 12 :125-130): *bits* (the hypothesis length `s` and the factor `σ` that multiplies it) and *actions* (queries to `A`, samples from `E^A`) |
| **anchor** | the oracle's membership answers - they do not update on what the prover's construction reports (Fig 2 :29-33) |

Dependency order (Fig 3): the target statement -> the technique class -> the
oracle world -> the verdict. Each link consumes what the one above produces.
The question lives at the technique-class link, under the oracle quantifier.

---

## TETHER

Searched `FIGURES_TEXT.md` for relativiz, oracle, frame, closure, barrier,
contact; quoted verbatim before concluding; strain-tested.

### Fig 8 - the union surplus, and relativization barriers named

> Fig 8 :56-57 - "How to read the claims here. Rules 1 to 3 are proved theorems. The triangulation claim fits four cases already known and has not been tested forward: Wiles and Frey, Montgomery and Dyson, Bekenstein and holography, the relativization barriers in complexity theory."

This is the single most direct Tether line for the question: **relativization
barriers are named as a known instance** of the union-surplus pattern - two
frames whose closures differ, where the union reaches what neither reaches
alone. But it is explicitly a *known case fitted after the fact*, "not tested
forward". So the figure says a relativizing barrier has the *shape* of a
surplus, and does not say whether one exists for this statement.

> Fig 8 :19-21 - "closures differ, so a surplus exists / but no residual is described / nothing was aimed; the union is mute"

> Fig 8 :27 - "1: describe R, then find the frame that already predicts its shape"

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

**Application.** `:19-21` is the open-question's exact shape: an oracle world and
the real world have differing closures (a surplus exists), but until `R` -
the exact statement - is described, "nothing was aimed; the union is mute". HN26
have described `R` (the σ1 improvement of Theorem 1.5); `:27` says the next move
is to find the frame whose closure predicts it - i.e. test the Pessiland oracle
against the described residual. `:39-43` is the discipline: an unsuccessful
search for a barrier oracle is not a proof that no barrier exists, and the two
readings (no proof possible / not found yet) must be kept apart.

### Fig 6 - closure, import, and the distinction relativizing draws

> Fig 6 :21-22 - "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :27 - "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

**Application.** This is the figure's definition of the two horns. A
*relativizing* proof is composition **inside one closure**: every step valid at
every oracle, minting no new atom (Fig 6 :21). A *non-relativizing* step is an
**import** from a frame whose closure differs (Fig 6 :23) - here, the oracle world
is exactly the frame whose closure differs, and the imported atom is the
information about `A` that no oracle-invariant step can supply. So "is the next
step relativizing?" is, in the figure's terms, "can the improvement be minted
inside the closure, or does it require an import?" And `:27` is the epistemics:
from inside, "no relativizing proof exists" and "we have not found one" look the
same - which is why the oracle test is the instrument, not the search.

### Fig 9 - verdict, lookup, narrowing

> Fig 9 :16-20 - "the edge can only be named from beyond it ... the witness is always imported ... → 'it is not in here' cannot be proved from inside"

> Fig 9 :43-44 - "The verdict tells you to leave. The lookup tells you where to go. Elimination is what you do after you arrive." / "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."

**Application.** A relativizing barrier is an oracle that names the edge "from
beyond" the relativizing technique's closure; the witness (the oracle) is always
imported. `:44` forbids reading a failed search for a barrier oracle as a verdict
that none exists, and `:43` orders the work: first the verdict (is the statement
even in the relativizing frame?), then the lookup (which oracle predicts its
shape?), then elimination.

### Fig 14 - the barrier as coordinate mismatch; the barrier theorem

> Fig 14 :163-165 - "the anti-argument clause: you cannot argue with the image on the surface - corrections are re-coordinations, never counter-projections. And the barrier is a coordinate mismatch: the universal reader's design excludes the target's coordinates (its pretext, its subtext), not merely its information."

> Fig 14 :216-217 - "SELF-CONSISTENT: every rule is governed by a figure line (the ledger above), and a strain sends the provision to re-census. BARRIER THEOREM: the no-translation theorems are its partial instances, and the reading-composition is named cost-open rather than assumed."

**Application.** `:163-165` gives what a relativizing barrier *is*: not an
information shortage but a **coordinate mismatch** - the universal (oracle-
invariant) reader's design excludes the target's coordinates. An oracle that
encodes the answer in its own membership bits is exactly a coordinate the
relativizing prover's design cannot read. `:216-217` says barriers are *partial
instances* and the composition is cost-open: the figure predicts barriers are
localized, not total, which matches HN26 leaving the specific question open
rather than claiming a barrier.

### Fig 2 - anchor and independence

> Fig 2 :29-31 - "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ... Independence, between two frames, is how little they draw on the same evidence."

> Fig 2 :40 - "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

**Application.** The oracle is the anchor: it settles membership and does not
update on the prover's construction. Two oracle worlds that share the same
construction are not independent witnesses. Reading a barrier off an oracle that
is built from the same reduction the prover would use is one frame wearing two
names.

### Per-domain reading (each verdict kept separate)

| domain | question | figure verdict | status |
|---|---|---|---|
| D1 | is relativizing the right technique class? | mint-inside-closure vs import (Fig 6 :21-23); barriers are a surplus case, untested forward (Fig 8 :56-57) | open reading |
| D2 | is there an oracle barrier? | the oracle is the frame whose closure differs; one oracle suffices (Fig 6 :23; Fig 9 :16) | not decided by any figure |
| D3 | what technique remains if barred? | import from a differing frame (Fig 6 :23); non-relativizing step | named, not chosen |
| D4 | which horn is actual? | unreachability depth vs absence look the same from inside (Fig 6 :27) | not decidable here |

No figure line names the approximation factor, CMMSA, `GapLearn`, coAM or OWF.
The bridge from the closure/import distinction to a proof-technique class is the
reader's inference, recorded as strain below.

### Strain tests

1. **"Atom" language.** The figures' import is over atoms in a library; a proof
   technique is not an atom. The transfer holds for the *closure-internal vs
   imported* distinction; the word strains. Recorded as strain, not conflict.
2. **Fig 8 :56-57 is retrospective.** It names relativization barriers as a fitted
   case, "not tested forward". Using it to predict *this* barrier would be reading
   a confirmed case as a forward prediction - the figure forbids that. So the
   figure verdict here is deliberately thin: the shape is available, the answer is
   not.
3. **Fig 14 :163-165 is about a "universal reader", not an oracle machine.** The
   coordinate-mismatch reading transfers because a relativizing proof is exactly a
   reader uniform in the oracle; recorded as strain.

---

## WORLD

Sources opened this run. Tether figures remain primary; these corroborate.

### 1. Hirahara-Nanashima 2026, Section 1.3 - the two barriers

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1. Opened: the ECCC full text
(Section 1.3) and the ACM PDF text.

**Relativization, as they state it:**

> "The first barrier is the relativization barrier. Wee [Wee06] presented an
> oracle under which Pessiland exists, and thus non-relativizing proofs are
> necessary for ruling out Pessiland."

> "In fact, Theorem 1.3 is non-relativizing (see [Ko91; Hir22]). Thus, it may be
> possible that the inapproximability factor σ(n) = O(ℓ(n)) of Theorem 1.5 can
> be improved to σ(n) = ℓ(n)/polylog ℓ(n) by relativizing proofs, which is
> sufficient for ruling out Pessiland. Whether there is a relativizing barrier
> for improving Theorem 1.5 or not is left as an important open question."

**The nonadaptive-reduction barrier, as they state it:**

> "The second barrier is the nonadaptive (black-box) reduction barrier of Akavia,
> Goldreich, Goldwasser, and Moshkovitz [AGGM06]. They showed that any problem
> reducible to the task of inverting one-way functions via randomized nonadaptive
> reductions is in coAM, and in particular, no NP-complete problems can be
> reducible to the task of inverting one-way functions unless NP ⊆ coAM."

> Theorem 1.12. "Let γ, C, ℓ, and ε be as in Theorem 1.5. Suppose there is a
> randomized polynomial-time parametric-honest nonadaptive reduction from a
> paddable language L to Gap_{ε,γ,σ}Learn[ℓ] for σ(n) := C·ℓ(n). Then L ∈ coAM."

And their own suggestion past it:

> "in the computational learning theory literature, adaptive reductions have been
> successfully employed in the context of boosting algorithms ... This suggests that
> adaptive reductions could offer a viable path toward overcoming this barrier."

**What Section 1.3 says, read per horn.**

- *Barrier horn*: Wee's oracle has Pessiland, so **ruling out Pessiland cannot be relativizing**. That is a settled relativizing barrier to the *conclusion* the improvement would buy.
- *Proof horn*: Theorem 1.3 (the σ1 NP-hardness of `GapLearn`) is **non-relativizing**; therefore the specific improvement of Theorem 1.5 to σ1 is *not known to be barred*, and might be provable relativizingly.
- *Open*: whether the σ1 improvement of Theorem 1.5 is itself subject to a relativizing barrier.

Why the two do not immediately contradict each other (this loop's key reading):
Wee's oracle has `¬OWF` and hard-on-average NP, but `GapLearn` hardness at σ1
comes from Corollary 1.4, whose proof routes through the **non-relativizing**
Theorem 1.3. So the Pessiland oracle does not automatically make `GapLearn` hard
at σ1. If the characterization (Cor 1.6) relativized to Wee's oracle, there
*would* be a barrier; if it does not, there need not be. HN26's open question is
therefore, to this reader, equivalent to **whether Corollary 1.6 relativizes to
Wee's oracle.** HN26 do not state it this way; the equivalence is this loop's
inference (see GAP 2).

### 2. Wee 2006 - the Pessiland oracle

H. Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442,
DOI 10.1007/11681878_22. Opened: the TCC 2006 full text (IACR archive) and the
author's copy.

> "Theorem 1. There exists an oracle relative to which there exists a strongly hard-on-average language in NP ∩ coNP, but no one-way functions."

> "In an unpublished work, Impagliazzo and Rudich gave the first relativized construction of Pessiland, which yields a black-box separation between hard-on-average languages in NP and one-way functions."

> "a proof of this statement must use a non-relativizing argument or make some stronger assumptions on the underlying language."

**What it establishes here.** Relative to this oracle, `¬OWF` holds *and* some NP
language is hard on average - Pessiland. It is the oracle HN26 cite. It is a
barrier to any relativizing proof that "hard-on-average NP + no OWF" is impossible,
and (via HN26's claim) to any relativizing proof ruling out Pessiland. It does
**not** by itself say anything about `GapLearn` at σ1, because it was not built
for that problem.

### 3. Ren-Santhanam 2022 - relativization for meta-complexity

H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity," STACS
2022, LIPIcs vol. 219, 54:1-54:13, DOI 10.4230/LIPIcs.STACS.2022.54; ECCC
TR21-089. Opened: the LIPIcs full text (via the Dagstuhl record and the
author's copy).

> "We show that a relativization barrier applies to many important open questions in meta-complexity."

Oracles they construct (from their Theorem list):

> "MCSP ∈ P, but search-MCSP is very hard."

> "MCSP[2^{n/2}] ∈ P, but MCSP[2^{n/4}] is very hard."

> "Natural proofs do not exist, and neither do auxiliary-input one-way functions." (Theorem 16)

> Theorem 17 (informal). "There is a relativized world where GapMCSP is hard on average under some samplable distribution, and auxiliary-input one-way functions do not exist."

with the caveat:

> "we do not necessarily infer that there are fundamental barriers to solving the major open questions; we can only say that new techniques will be required in many cases."

**What it establishes here.** The status of relativization for meta-complexity
in general is **mixed**: some theorems relativize (they say Theorems 1 and 2 do),
while many central questions have oracle worlds answering them opposite to the
expected answer. Theorem 17 is the closest analogue to this loop's object: a
world with average-case hardness of a meta-complexity problem and no
(auxiliary-input) OWF. Their list of barriers is a list of *technique* barriers,
not a claim that the questions are unanswerable.

### 4. Baker-Gill-Solovay 1975 - the founding relativization

T. Baker, J. Gill, R. Solovay, "Relativizations of the P =? NP Question," SIAM J.
Comput. 4(4):431-442, 1975, DOI 10.1137/0204037. Opened: the SIAM abstract and the
original PDF.

> "We construct a recursive set A such that P^A = NP^A. On the other hand, we construct a recursive set B such that P^B ≠ NP^B."

> (1975 text) "It seems unlikely that ordinary diagonalization methods are adequate for producing an example of a language in NP but not in P; such diagonalizations, we would expect, would apply equally well to the relativized classes, implying a negative answer to all relativized P =? NP questions, a contradiction."

**What it establishes here.** The template: a technique that "relativizes" is one
whose every step survives adding any oracle, so it cannot settle a question whose
relativized answers differ. It is reported as the source states it, about
relativized classes; no claim about the unrelativized question is made or
implied.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading. Relativization
barriers are a known instance of the union-surplus pattern (Fig 8 :56-57), a
surplus between frames whose closures differ. A relativizing proof is
composition inside a single closure; a non-relativizing step is an import from a
differing frame (Fig 6 :21-23). A barrier is a coordinate mismatch, not an
information shortage (Fig 14 :163-165), and barriers are partial instances with
the composition cost-open (Fig 14 :216-217). One oracle suffices for a barrier
(asymmetry); a failed search for one proves nothing (Fig 8 :39; Fig 9 :44). No
figure decides whether *this* statement has a barrier.

**Corroborates.**

- *Wee's oracle is the "frame whose closure differs"* (Fig 6 :23): relative to
  it Pessiland exists, so the closure of the relativizing prover differs from the
  closure containing the answer. Corroborated by Wee 2006 Theorem 1 and HN26
  §1.3.
- *The barrier is a coordinate mismatch* (Fig 14 :163-165): the oracle hides
  exactly the coordinates (its own membership bits) that a uniform-in-`A` proof
  cannot read. Corroborated by Ren-Santhanam's oracle constructions and by
  BGS's differing relativized answers.
- *One oracle is asymmetric evidence* (Fig 6 :41-43, reach can fall): Wee's one
  oracle removes all relativizing proofs of "rule out Pessiland"; corroborated
  by HN26's "non-relativizing proofs are necessary for ruling out Pessiland".
- *Barriers are partial, not total* (Fig 14 :216-217): Ren-Santhanam say "new
  techniques will be required", not that the questions are closed; HN26 leave
  the σ1 question open.

**Silent.** No figure or source read says whether the σ1 improvement of Theorem
1.5 has a relativizing barrier. Wee's oracle is not built for `GapLearn`, and no
source opens the question of whether Cor 1.6 relativizes to it.

**Conflicts / strain (a conflict re-censuses).**

1. **HN26's "may be possible ... by relativizing proofs" vs Wee's oracle.**
   If Pessiland exists relative to Wee's oracle, and a relativizing proof
   improved Theorem 1.5 to σ1, then relative to that oracle `¬OWF` would give
   `GapLearn` easy at σ1 - while Pessiland (Cor 1.6, if relativized) says hard at
   σ1. *Re-census:* no contradiction is read, because Cor 1.6's hardness half
   rests on the non-relativizing Theorem 1.3. The two statements are kept apart;
   the resolution is exactly the open question, not an error in either source.
2. **Relativization as barrier vs relativization as tool.** HN26 use a
   non-relativizing hardness theorem *and* speculate about a relativizing proof of
   the upper side. *Re-census:* they are different statements - hardness is a
   lower bound (non-relativizing here), easiness under `¬OWF` is an algorithm
   (relativizing so far). Fig 6 :41-43 (two quantities, one monotone one not)
   matches: the hardness is the recorded side, the algorithm the reachable side.
3. **Ren-Santhanam "barrier applies" vs "not fundamental".** *Re-census:* they
   explicitly hold both - the barrier is to *current techniques*, not to the
   truth of the questions.

No surviving conflict with the figures. The world search corroborates the
*shape* (barriers are real, partial, coordinate-based) and decides nothing about
the specific statement.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) /
UNREACHABLE (reading named) / GAP.

### HELD (established; each a solid piece)

1. **The Pessiland oracle.** There is an oracle relative to which a language in
   NP ∩ coNP is strongly hard on average and no OWF exists. (Wee 2006, Theorem 1;
   first construction attributed by Wee to Impagliazzo-Rudich.)
2. **Therefore ruling out Pessiland is not relativizing.** Non-relativizing
   proofs are necessary for it. (HN26 §1.3, from Wee 2006.)
3. **The σ1 hardness theorem is non-relativizing.** Theorem 1.3 is non-relativizing.
   (HN26 §1.3, citing Ko91; Hir22.)
4. **The AGGM nonadaptive barrier.** Nonadaptive reductions to OWF-inversion are
   in coAM; Theorem 1.12 for `GapLearn` at `C·ℓ`. (HN26 §1.3, Theorem 1.12.)
5. **The coAM cap at `O(ℓ)`.** `GapCMMSA ∈ coAM` at `C·ℓ` (HN26 Theorem 1.9),
   which pairs with AGGM.
6. **The `O(ℓ)` approximator under `¬OWF`.** `GapLearn ∈ HeurBPP` at `C·ℓ`
   for every samplable `D` (HN26 Theorem 1.5; algorithm from HN23/IL90).
7. **Relativization is mixed for meta-complexity.** Many central questions have
   oracle worlds answering opposite to expectation; some theorems relativize.
   (Ren-Santhanam 2022.)
8. **BGS template.** Relativizing techniques cannot settle questions whose
   relativized answers differ. (Baker-Gill-Solovay 1975.)
9. **Tether: closure vs import; barriers as a surplus case; barrier as
   coordinate mismatch.** (Fig 6 :21-23; Fig 8 :56-57; Fig 14 :163-165, :216-217.)

### OWED (the mint is named)

1. **Decide whether Wee's oracle makes `GapLearn` hard at σ1** - i.e. whether
   Corollary 1.6 (or the σ1-half of it) relativizes to Wee's oracle. Mint named:
   a relativized Pessiland characterization at the Wee oracle. This is the
   smallest piece and, by this loop's reading, it decides HN26's open question:
   *hard* → relativizing barrier exists; *easy* → the oracle does not bar it and a
   relativizing proof is not excluded by this oracle.
2. **A relativizing proof of the improvement, if no barrier.** Mint named: a
   learner uniform in the oracle that reaches σ1 under `¬OWF^A` for every `A`
   (equivalently, a relativizing reduction `OWF^A ≤` hardness of `GapLearn^A` at
   σ1). It would have to relativize the non-relativizing step or avoid it.
3. **An oracle other than Wee's separating `¬OWF` from easiness at σ1,** if
   Wee's oracle turns out not to. Mint named: an oracle with `¬OWF` and
   `GapLearn ∈ HeurBPP` at σ1 - which would *not* be a barrier but would show the
   Pessiland oracle is not the witness.
4. **The exact formulation of "improving Theorem 1.5".** Whether it is the
   equivalence at σ1, the implication `hard at σ1 ⇒ OWF`, or the algorithm under
   `¬OWF`; they are not literally the same sentence. Owed by HN26.

### UNREACHABLE (under which reading)

1. **Ruling out Pessiland by relativizing techniques.** Barred by Wee's oracle
   (HN26 §1.3). Named as a route-ceiling, not attempted.
2. **Settling P vs NP by relativizing techniques.** Barred by BGS (as the source
   states the relativized classes differ). Context only; not this loop's object.
3. **Which world is actual.** No oracle decides it (Fig 6 :27; banked in
   `loop_average_case_gap.md`).
4. **A lower bound against a circuit class.** Not attempted (route-ceiling).

### GAP

1. **No figure line names relativization as a technique for the approximation
   factor.** Fig 8 :56-57 names the barrier as a surplus case but says the
   triangulation claim is "not tested forward"; the bridge from closure/import to
   proof-technique class is the reader's inference.
2. **Whether Cor 1.6 relativizes to Wee's oracle** is not decided by any source
   read. This loop's reading that HN26's open question is equivalent to it is an
   inference, not a quoted claim.
3. **The two horns are not symmetric, and no source states the asymmetry
   explicitly** - the figures do (one oracle suffices; a search that finds
   nothing proves nothing), the world sources do not.

**One sentence.** Relativization barriers are a confirmed surplus case between
frames whose closures differ (Fig 8 :56-57), a relativizing proof is
closure-internal while a barrier is an imported coordinate mismatch
(Fig 6 :21-23; Fig 14 :163-165), and Wee's Pessiland oracle already bars
relativizing proofs of ruling out Pessiland - so the live question is only
whether that oracle also bars the specific σ1 improvement, which turns on
whether the characterization relativizes to it.

---

## VERDICT

From the figures first, then the world.

**1. What would a relativizing proof of the polylog improvement look like?**
A proof of the sentence, quantified over every oracle `A`:
`¬OWF^A ⇒ GapLearn^A ∈ HeurBPP^A at σ1 for every poly-time samplable D^A`
(equivalently, its contrapositive `GapLearn^A hard at σ1 ⇒ OWF^A`), in which every
step is valid for an arbitrary `A` - no step may use a property of the example
oracle `E`, of the circuit encoding, or of any specific distribution that is not
available relative to `A`. Concretely it would be either (i) a learner uniform in
`A` that improves the known `O(ℓ)` no-OWF learner to σ1, or (ii) a reduction from
inverting a OWF^A to solving `GapLearn^A` at σ1 with a parametric-honest (and, to
pass AGGM, adaptive) reduction. In the figures' terms (Fig 6 :21) it is a
**mint inside one closure**: composition that adds no atom. That is exactly why it
is hard - the only step that adds the atom is the import (Fig 6 :22-23).

**2. Is there a relativizing barrier - an oracle where the improvement fails?
What does HN26 §1.3 say?**
HN26 §1.3 says three things, and only the first is settled:
(a) Wee's oracle has Pessiland, so **ruling out Pessiland is non-relativizing** -
a barrier to the *conclusion*;
(b) **Theorem 1.3 is non-relativizing**, so the σ1 improvement of Theorem 1.5 is
not known to be barred, and might be provable relativizingly;
(c) **whether there is a relativizing barrier for improving Theorem 1.5 is open.**
No source read exhibits an oracle where the σ1 improvement of Theorem 1.5 fails.
Wee's oracle is the natural candidate but was not built for `GapLearn`; whether
it makes `GapLearn` hard at σ1 depends on whether the (non-relativizing)
σ1-hardness relativizes to it. That is unread here and, per HN26, open.

**3. Status of relativization for meta-complexity in general.**
Mixed, and not settled. Ren-Santhanam show "a relativization barrier applies to
many important open questions in meta-complexity": oracle worlds where MCSP is
easy but search-MCSP is hard, where `MCSP[2^{n/2}]` and `MCSP[2^{n/4}]` differ,
where `Kt` is approximable, where natural proofs and auxiliary-input OWFs both
fail, and (Theorem 17) where `GapMCSP` is hard on average under a samplable
distribution while auxiliary-input OWFs do not exist. Some theorems do relativize.
They and HN26 both read these as technique barriers, not as unanswerability.
BGS is the founding case; Wee is the Pessiland-specific one.

**4. If the barrier is relativizing, what technique class remains? What does
that imply for the frontier?**
The remaining classes are the non-relativizing ones: (i) reductions that use the
*encoding* of the example oracle or the circuit representation rather than only
black-box access - the class Theorem 1.3 already lives in (HN26: non-relativizing,
citing Ko91; Hir22), which is PCP-based; (ii) **adaptive** reductions, which HN26
explicitly name as a way past the AGGM nonadaptive barrier ("adaptive reductions
could offer a viable path toward overcoming this barrier", via boosting); (iii)
the coAM side, where an improved protocol (coAM → P) is a separate open question
(HN26: "it remains unclear whether the upper bound of coAM in Theorem 1.9 can be
improved to P"). Implication for the frontier: if a relativizing barrier is
confirmed, the polylog piece is not closable by oracle-invariant learning or
black-box reduction, and effort should move to adaptive and encoding-aware
reductions - the same move HN26 already recommend for the *other* barrier. The
frontier does not move to a new world; it moves to a narrower technique class. In
the figures' terms, the import must come from a frame that reads the encoding,
not from the oracle-invariant frame (Fig 6 :23; Fig 14 :163-165).

**5. The smallest live piece.**
Whether the Pessiland characterization (Cor 1.6) relativizes to Wee's oracle -
equivalently, whether `GapLearn` is hard at σ1 relative to it. It is a single,
well-posed question about a single, already-constructed oracle, and it decides
HN26's open question:
- if **hard at σ1** relative to Wee's oracle: a relativizing barrier exists for
  the improvement; the proof must be non-relativizing;
- if **easy at σ1** relative to Wee's oracle: that oracle does not bar it, and a
  relativizing proof is not excluded by the only known Pessiland oracle.
A still smaller methodological piece is HN26's exact formulation of "improving
Theorem 1.5" (item OWED 4), since the three formulations are not literally the
same sentence.

**Cost if wrong.** Reading the barrier horn as settled when it is open would
prematurely abandon relativizing techniques (cost: a technique class given up);
reading the proof horn as available would waste effort minting inside a closure
that cannot contain the answer (Fig 6 :21). Both are recoverable by the oracle
test, which is why that test is the live piece. This loop gives up no new
hardness theorem and risks no false collapse claim.

**Undoable.** Yes. The record is additive: a refutation "adds a term that
refuses; it removes nothing" (Fig 6 :42-43). Every row is oracle-scoped and
re-readable.

**Reversed by.** (i) A proof that Wee's oracle makes `GapLearn` hard at σ1 -
confirms the relativizing barrier and reverses "a relativizing proof may be
possible". (ii) A proof that it makes `GapLearn` easy at σ1 - reverses the barrier
horn for that oracle. (iii) A relativizing proof of the σ1 improvement - would
settle the proof horn (and force a re-reading of Cor 1.6's relativization). (iv) A
non-relativizing proof of the improvement - leaves the barrier question moot for
the frontier while answering HN26. (v) An improved coAM → P protocol - moves the
worst-case side, a different interval. It is *not* reversed by an oracle
separation read as a verdict on the unrelativized statement, nor by any
finite-band census, nor by a P vs NP claim (none is made).

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or
OWF-does-not-exist claim is made. No Pessiland-holds or Pessiland-is-ruled-out
claim is made. No lower bound against any circuit class is attempted. Relativized
separations are reported as the sources state them, about oracle classes; the
unrelativized world conditions are reported as definitions and open
implications. P VS NP: OPEN.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 2, 6, 8, 9, 14 quoted at
  the governing lines; searched for relativiz, oracle, frame, closure, barrier,
  contact).
- `PvNP-Lean/papers/loop_approximator.md` - the banked approximator loop (the
  σ1/σ2 interval; OWED #5 = this question).

**World search (secondary; opened this run).**
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
  DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1 - ECCC full text Section 1.3,
  ACM PDF text, abstract.
- H. Wee, "Finding Pessiland," TCC 2006, LNCS 3876, pp. 429-442, DOI
  10.1007/11681878_22 - TCC 2006 full text (IACR archive), author's PDF.
- H. Ren, R. Santhanam, "A Relativization Perspective on Meta-Complexity,"
  STACS 2022, LIPIcs 219, 54:1-54:13, DOI 10.4230/LIPIcs.STACS.2022.54; ECCC
  TR21-089 - LIPIcs full text (via the Dagstuhl record), abstract and theorems.
- T. Baker, J. Gill, R. Solovay, "Relativizations of the P =? NP Question," SIAM J.
  Comput. 4(4):431-442, 1975, DOI 10.1137/0204037 - SIAM abstract, original PDF.

**Named within the sources but not opened this run (not cited for any claim).**
- R. Impagliazzo, S. Rudich - the first relativized Pessiland construction
  (attributed by Wee 2006; Impagliazzo-Rudich 1989).
- A. Akavia, O. Goldreich, S. Goldwasser, D. Moshkovitz, nonadaptive-reduction
  barrier (AGGM06).
- S. Hirahara, "NP-Hardness of Learning Programs and Partial MCSP," FOCS 2022;
  K. Ko, 1991 (as cited by HN26 for the non-relativizing hardness).
- R. Impagliazzo, L. Levin 1990; Hirahara-Nanashima, "Learning in Pessiland via
  Inductive Inference," FOCS 2023 (as cited by HN26 for the O(ℓ) learner).
