# WATSON loop - The average-case approximator at `ℓ^{1-o(1)}` under no OWF

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read in full for the
governing lines), the banked room-B record (`loop_gap_techniques.md`, and the
loops it banks), and the published sources opened this run (listed in SOURCES;
nothing is cited that was not reached).

No claim about P vs NP is made anywhere in this note. No lower bound against
any circuit class is attempted. Where a source states a collapse (`NP ⊆ coAM`,
`P = NP`) it is reported as a conditional stated by the source, never asserted.

---

## QUESTION

Room B (`loop_gap_techniques.md`) narrowed the Pessiland frontier to a
multiplicative approximation interval for the MDL quantity, read at two
factors. Its OWED piece #1 is this loop's question: **under no OWF, is there an
average-case approximator at the small factor `ℓ^{1-o(1)}`?**

Hirahara and Nanashima (STOC 2026 / ECCC TR26-052 rev.1) characterize the two
ends by the same quantity:

- NP hard on average `<=>` hard to approximate on average at `ℓ^{1-o(1)}`
  (ECCC rev.1; `ℓ/polylog ℓ` in the STOC/ACM abstract),
- no OWF `<=>` easy to approximate on average at `O(ℓ)`,
- Pessiland `<=>` both at once.

So the question is whether the `O(ℓ)` approximator that no-OWF supplies can be
improved to `ℓ^{1-o(1)}`. The prior record calls this the smallest live piece.
This loop states the two objects precisely, fixes what is known at each end and
under which assumption, and asks what changes under no OWF.

Sub-questions:

1. State CMMSA and the average-case approximator precisely.
2. What is known: the lower end `ℓ^{1-o(1)}`, the upper `O(ℓ)` in coAM - what
   exactly does each say, and under what assumption?
3. Under no OWF, what changes? Is the approximator known then?
4. Would closing the gap give a OWF, or only Pessiland's exclusion?
5. What is the smallest further piece?

The residual `R` is the interval between the two factors, read per endpoint and
per distribution, never averaged (Fig 1 :19, :28).

---

## DOMAIN CENSUS

**R's arity.** Five slots, read separately (Fig 1 :19):

| slot | the object | the quantifier |
|---|---|---|
| a | the quantity: MDL of agnostic-learning programs, carried by the CMMSA minimum weight | a number, min over programs / assignments |
| b | the factor `σ >= 1` | a positive real, read multiplicatively |
| c | the instance ensemble: a distribution `D` over examples, with advice complexity `ℓ` | `forall` poly-time samplable `D` |
| d | the side: an approximator (algorithm) or a hardness reduction | `exists` algorithm vs `forall` algorithms |
| e | the mode: worst case or average case | `forall` instances vs `forall` samplable `D` |

Slot (b) is the whole object: (a) and (c) are shared by both sides, and (d) is
what the factor decides. Slot (e) is the new slot this loop adds to the prior
record: the same factor interval exists twice, once worst-case and once
average-case, and they are not the same object.

**R's symmetry.** Asymmetric and ordered. The bond is the comparison `⋛`
(Fig 12 :85-89): "a threshold relation between two quantities ... is it about
which is larger, rather than both being present? Yes." The two endpoints are
not interchangeable: the small factor is a *hardness* demand, the large factor
is an *easiness* demand. Swapping them changes the statement.

**R's scale.** Class-scale: all polynomial-time algorithms, all polynomial-time
samplable distributions, `ℓ` polynomial in the input length. Against that, no
finite record can decide; every row here is band-scoped.

**Domains, by actors / currency / anchor.**

| | this question |
|---|---|
| **actors** | distributions `D`; example oracles `E`; programs `h`; monotone formulas; assignments; the approximator; the coAM prover/verifier; the secret-sharing scheme; the OWF (absent, as a condition) |
| **currency** | two, and they do not add (Fig 12 :125-127): *bits* (the description length `s` and the factor `σ` that multiplies it) and *actions* (samples from `E`, queries to the formula collection) |
| **anchor** | the true optimum `MDL(D)` - it does not update on what any approximator reports (Fig 2 :29-33) |

Dependency order (Fig 3): the quantity -> the factor -> the algorithm ->
the hardness reduction -> the world statement. Each link consumes what the one
above produces. The question lives at the algorithm link, under the world
condition `¬OWF`.

---

## TETHER

The governing quantities were searched in `FIGURES_TEXT.md` and are quoted
verbatim before any conclusion, then strain-tested. The figures never name OWF,
CMMSA, coAM or an approximation factor; what they govern is the *shape* of the
reading, and that is what is applied.

### Fig 12 - the comparison bond, and the two currencies

> Fig 12 :85-89 - "⋛ comparison a threshold relation between two quantities no is it about which is larger, rather than both being present? Yes."

> Fig 12 :99-102 - "A bond costs what it could have been, and nothing more. The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available. With one bond type the term is zero, and it rises as the vocabulary of bonds grows, and only then. A bond that costs nothing is a bond that carries nothing, which is the flat case. Which is the same bargain as the term itself, one level in: Rissanen's minimum description length applied to the relation rather than to the operands."

> Fig 12 :125-127 - "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

> Fig 12 :130 - "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

**Application.** The factor is a comparison bond: it relates two numbers (the
optimum and the approximant) by "which is larger". The second quote is the
loop's own subject: MDL "applied to the relation rather than to the operands"
is the description length of the *program*, and the price of the bond is
logarithmic in the number of bonds available - the factor is the price of the
comparison, charged in bits. The third and fourth quotes are the discipline for
reading the two endpoints: `σ` is a price in bits (it multiplies the hypothesis
length `s`), while the samples from `E` are a price in actions; the two are
never summed into one score.

**Strain test.** The comparison bond is binary ("which is larger"); a
multiplicative factor is a *ratio*, which is a comparison plus a scale. The
seven bonds have no ratio operator, so the factor is not an atom of the figure
set - it is the comparison composed with the budget reading (Fig 14 :21-25,
"reads the budget"). Recorded as strain, not conflict: the comparison is the
part the figures carry, the scale is the reader's addition.

### Fig 1 - per object slot, never averaged

> Fig 1 :19 - "The residual is indexed by object slot, not aggregated."

> Fig 1 :22 - "Aggregating across slots is how a live signal disappears into an average."

> Fig 1 :28 - "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."

**Application.** The two factors are two slots of one residual, and the
average-case quantifier is `forall D`: each distribution carries its own `ℓ`,
its own optimum and its own factor. Reading "the average approximation factor"
over a family of distributions, or averaging the two endpoints, is the error the
figure names. The interval is per-object.

**Strain test.** The figure's slot is an object tracked by an agent; here the
object is a distribution-instance. The transfer holds because `ℓ` is a property
of `D`, but the word "object" strains. Recorded as strain.

### Fig 6 - closure, import, and reach that can fall

> Fig 6 :14 - "the only operator that moves the wall"

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :27 - "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** A polylog improvement of the no-OWF learner must be an
*import* from a frame whose closure differs - composing the existing `O(ℓ)`
learning algorithm with itself cannot add the missing atom. The
monotone/non-monotone split is the shape of the two sides: a hardness proof is
a recorded lower bound (monotone), while an algorithm is reach (non-monotone,
refutable by a better one). And `:27` is the Pessiland reading exactly: from
inside, "the small-factor approximator is genuinely absent" and "it exists and
was not found" look the same.

**Strain test.** The figure's closure is over terms in a library; the factor
interval is over real numbers. The import reading transfers (a new learner or a
new reduction is an imported method). The "atom" language strains: a factor is
not an atom. Recorded as strain.

### Fig 4 - the gap is a measurement, not a defect

> Fig 4 :30-32 - "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked. The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

**Application.** The `ℓ^{o(1)}` interval is the measured loss between the
coarse description (factor `O(ℓ)`) and the fine one (factor `ℓ/polylog ℓ`). A
technique that narrows it is progress even if it never closes it; a claim that
it is already closed without a measurement is dead reckoning. The under-`¬OWF`
question is exactly a measurement: what factor does the no-OWF learner reach?

### Fig 8 - underivable vs unreachable at budget

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

**Application.** The loop must classify the polylog interval: is the
small-factor approximator under `¬OWF` **underivable** (no technique in the
current closure reaches it) or **unreachable at budget** (the techniques exist
and more search finds them)? The figures do not decide it. The prior record
made the same cut; this loop keeps it.

### Fig 5 - the MDL bargain

> Fig 5 :41 - "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting."

> Fig 5 :42-44 - "The acceptance test is a bargain, not a threshold. A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly."

**Application.** A proposed closing technique must pass the three guards
(mass: there is an actual interval; buildability: it composes from held pieces;
novelty: not already the coAM protocol) and then the bargain. An `O(ℓ)`
algorithm already exists, so a technique that merely restates `O(ℓ)` explains
everything by saying nothing and fails. The mint must state the *polylog
improvement* plus the residual after it at a lower cost than the residual
before.

### Fig 14 - the complementarity (the barrier shape)

> Fig 14 :136-141 - "a reader cheap to run and universal over the space / a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"

> Fig 14 :151 - "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."

**Application.** An approximator that is both *efficient* and approximates at
the *small* factor would be the "reader cheap to run and universal" - the very
object the complementarity says cannot co-occur in one property. This is the
Tether's statement of why the algorithm side is hard, and it is the
natural-proofs shape read as a reading-complementarity, not a circuit lower
bound. `:151` is the closing statement: a composition holding both readings
(hard at small, easy at large) in one pass would end the duality; its proven
non-existence would complete it.

**Strain test.** The complementarity is stated for readings of one web; the two
factors are readings of one MDL quantity. It transfers. But the figure says the
*complete* statement is open (Fig 14 :145-146), so it cannot be used as a proved
barrier - only as a shape. Recorded as strain.

### Per-domain reading (each verdict kept separate)

| domain | factor interval | figure verdict | status |
|---|---|---|---|
| D1 worst-case CMMSA | `[ℓ/polylog ℓ , O(ℓ)]` | comparison bond priced in bits (Fig 12); reach capped by coAM (Fig 6 :41-43, a recorded reach) | measured, capped |
| D2 average-case GapLearn, no world assumption | `[ℓ/polylog ℓ , O(ℓ)]` | per distribution, never averaged (Fig 1 :19, :28); gap is a measurement (Fig 4) | open interval |
| D3 average-case under `¬OWF` | `[ℓ/polylog ℓ , O(ℓ)]` | the known approximator is a reach at `O(ℓ)`; a small-factor one must be imported (Fig 6 :14, :23) | known only at `O(ℓ)` |
| D4 which world is actual | - | underivable vs at-budget look the same from inside (Fig 6 :27; Fig 8 :40-43) | not decidable here |

No figure line governs D3 more specifically than "an algorithm is a reach; a
better one is an import". That is the whole of the figure verdict, and it is
deliberately thin.

---

## WORLD

The field's state, from sources opened this run. Tether figures remain primary.
Only what was read is reported; each is attributed.

### 1. Hirahara-Nanashima 2026 - the characterization, CMMSA, and the two ends

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
DOI 10.1145/3798129.3800755; ECCC TR26-052, revision 1 (23 June 2026). Opened:
the ECCC report page and full text, the ACM PDF text, and the abstract. The
paper's own definitions are quoted because sub-question 1 asks for them
precisely.

**CMMSA** (the paper's prose):

> "Our characterization is based on an optimal NP-hardness result for the Collective Minimum Monotone Satisfying Assignment (CMMSA) Problem, whose task is, given as input a collection of monotone formulas with at most ℓ literals, to compute the minimum weight of an assignment that satisfies as many monotone formulas as possible."

**GapCMMSA** (Definition 1.7, verbatim in structure):

> "Given as input a collection Φ = {φ1, ..., φm} ⊆ C_n, a weight function w: [n] → [0,1], and a size parameter s ∈ [0,1], the task is to distinguish between the following two cases: (Yes Cases) There exists an assignment α ∈ {0,1}^n of w-weight at most s such that Pr_{φ∼Φ}[φ(α) = 1] ≥ 1 − ε(n) ... (No Cases) There exists no assignment α ∈ {0,1}^n of w-weight at most σ(n)·s such that Pr_{φ∼Φ}[φ(α) = 1] ≥ γ(n)."

Each `φi` is an `O(log n)`-junta, so it is given by its truth table. The weight
function and `s` are lower bounded by an inverse polynomial. `F[ℓ]` is the class
of monotone formulas with `ℓ` literals.

**GapLearn** (Definition 1.2, the average-case approximator's object):

> "Given parameters 1^n and 1^s and access to an example oracle E, where the oracle E returns random and independent samples drawn from a distribution over {0,1}^n × {0,1} that is promised to be samplable with advice complexity ℓ(n), distinguish the following two cases: (Yes Cases) There exists a linear-time program h of length s such that Pr_{(x,b)∼E}[h(x) = b] ≥ 1 − ε(n). (No Cases) For all programs h of length at most s·σ(n), Pr_{(x,b)∼E}[h(x) = b] < 1/2 + γ(n)/2."

**Advice complexity of sampling** (Definition 1.1, informal): a distribution is
samplable with advice `ℓ` if a (not necessarily efficient) sampler produces it
from a uniform string plus `ℓ` advice bits. The paper notes it is robust,
equivalent up to constants to domination by the universal distribution and to a
Kolmogorov-complexity coding theorem.

**The lower end** (Theorem 1.8 and abstract):

> "Theorem 1.8. Gap_{ε,γ,σ} F[ℓ]-CMMSA is NP-hard under randomized many-one reductions for some functions ℓ(n) = ω(1), γ(n) = o(1), ε(n) = ℓ(n)^{−ω(1)}, and σ(n) = ℓ(n)/polylog ℓ(n)."

> "We prove the NP-hardness of approximating the minimum weight within a factor of ℓ^{1−o(1)}, improving the previous inapproximability factor of ℓ^{Ω(1)} by Hirahara (FOCS 2022)."

And the average-case form (Corollary 1.4): for the induced samplable `D`,
`DistNP ⊄ HeurBPP` is equivalent to `(GapLearn at σ = ℓ/polylog ℓ, D) ∉ HeurBPP`
for some `D`.

**The upper end** (Theorem 1.9 and abstract):

> "Theorem 1.9. For every constant γ ∈ [0,1/4), there exists a constant C such that for every ℓ(n) = ω(1) and every ε(n) = o(1) ... Gap_{ε,γ,σ} F[ℓ]-CMMSA ∈ coAM, where σ(n) := C·ℓ(n)."

The proof goes through secret sharing: coAM holds at `C·σ` where `σ` bounds the
total share size of a secret-sharing scheme for the class; for monotone formulas
with `ℓ` literals the share size is `ℓ`.

> "This inapproximability factor is optimal up to the o(1) loss in the exponent, unless NP ⊆ coAM, because CMMSA admits a coAM protocol with approximation factor O(ℓ)."

**The two average-case correspondences** (abstract and Theorem 1.5):

> "NP is hard on average if and only if the minimum description length of programs in agnostic learning is hard to approximate on average with an approximation factor ℓ^{1−o(1)} [ℓ/polylog(ℓ) in the ACM abstract], where ℓ is a new parameter of a distribution called advice complexity of sampling."

> "A one-way function does not exist if and only if the minimum description length of programs in agnostic learning is easy to approximate on average, with respect to every polynomial-time samplable distribution over instances, with an approximation factor O(ℓ)."

> "Theorem 1.5. ... the following are equivalent. • There exists an infinitely-often one-way function. • (Gap_{ε,γ,σ}Learn[ℓ], D) ∉ HeurBPP for σ(n) := C·ℓ(n) and for some polynomial-time samplable distribution D. • (Gap_{ε,γ,σ}Learn[ℓ], D) ∉ HeurBPP for some σ(n) ≤ n^{O(1)} and for some polynomial-time samplable distribution D."

**The Pessiland equivalence** (Corollary 1.6):

> "Pessiland exists if and only if for some ℓ(n) = ω(1), ε(n) = o(1), γ ∈ (0,1), σ1(n) = ℓ(n)/polylog ℓ(n) and σ2(n) = O(ℓ(n)), • (Gap ... Learn[ℓ], D) ∉ HeurBPP and • (Gap ... Learn[ℓ], D) ∈ HeurBPP."

**The CMMSA average-case threshold** (Theorem 1.10):

> "• If Gap_{ε,γ,C·σ} C-CMMSA ∉ BPP, then DistNP ⊄ AvgBPP ... • If (Gap_{ε,γ,C·σ} C-CMMSA, D) ∉ AvgBPP for some polynomial-time samplable distribution D, then an infinitely-often one-way function exists."

**The barriers the paper names** (Section 1.3, reported as the source states
them):

> "The first barrier is the relativization barrier. Wee [Wee06] presented an oracle under which Pessiland exists, and thus non-relativizing proofs are necessary for ruling out Pessiland."

> "The second barrier is the nonadaptive (black-box) reduction barrier of Akavia, Goldreich, Goldwasser, and Moshkovitz [AGGM06]. They showed that any problem reducible to the task of inverting one-way functions via randomized nonadaptive reductions is in coAM ..."

And the open question the paper flags:

> "it may be possible that the inapproximability factor σ(n) = O(ℓ(n)) of Theorem 1.5 can be improved to σ(n) = ℓ(n)/polylog ℓ(n) by relativizing proofs, which is sufficient for ruling out Pessiland. Whether there is a relativizing barrier for improving Theorem 1.5 or not is left as an important open question."

> "it remains unclear whether the upper bound of coAM in Theorem 1.9 can be improved to P."

**Revision note** (ECCC rev.1, read): "We identified a technical flaw in the
original proof of Lemma 5.10. The revised version recovers the main result ...
using different PCP machinery and a simpler proof. In the revised version, the
theorem is established in the regime where ℓ is a sufficiently large constant,
rather than in the small-superconstant regime claimed in the previous version."

Read per object: the endpoints are `ℓ/polylog ℓ` (ACM abstract, ECCC rev.1
download text) and `ℓ^{1-o(1)}` (ECCC rev.1 abstract page). They agree up to the
polylog. The exact endpoint is a record-level difference, kept as an OWED piece,
not averaged.

### 2. Hirahara-Nanashima 2023 - the no-OWF learning algorithm

S. Hirahara, M. Nanashima, "Learning in Pessiland via Inductive Inference,"
FOCS 2023, DOI 10.1109/FOCS57990.2023.00033; ECCC TR23-100. Opened: the ECCC
download text.

> "Theorem 2.3 (informal) ... For any (multi-output) target class C that contains polynomial-size circuits, the following are equivalent. 1. There exists no infinitely-often one-way function. 2. C is efficiently agnostic learnable on average when samples are independently and identically drawn from an unknown sampling algorithm with s(n) = poly(n)-bit secret advice that is selected according to another unknown samplable distribution. Furthermore, the sample complexity is O(s(n)/ε²) ... and the description length of hypotheses output by the learner is O(n·s(n)/ε²)."

> "Theorem 4.2.2 (Universal agnostic learning on average, informal). If there exists no infinitely-often one-way function, then polynomial-length multi-output functions are efficiently agnostic learnable on average when samples are independently and ..."

This is the source of the `O(ℓ)` approximator under `¬OWF`: HN26 cites it as
"the average-case learning algorithms in Pessiland [IL90; HN23]".

### 3. The MMSA lineage (context only)

The search returned "Approximating Red-Blue Set Cover and Minimum Monotone
Satisfying Assignment" (arXiv:2302.00213), read at snippet level, noting that
`MMSA_2` is Set Cover and `MMSA_3` is Red-Blue Set Cover. This fixes the
quantity's genealogy; it is not used for any verdict. Hirahara FOCS 2022 is
reported only as HN26 reports it (`ℓ^{Ω(1)}` previous factor).

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading: the factor is a
comparison bond priced in bits (Fig 12 :85-89, :99-102), with two currencies
held apart (Fig 12 :125-130); the interval is per distribution, never averaged
(Fig 1 :19, :28); a closing technique must be an import (Fig 6 :14, :23);
hardness is monotone while an algorithm is reach that can fall (Fig 6 :41-43);
the interval is a measured gap and narrowing it is progress (Fig 4 :30-32);
underivable vs at-budget is the classification owed (Fig 8 :40-43); the
algorithm side has the complementarity shape (Fig 14 :136-141, :151); and the
mint must pass the MDL bargain (Fig 5 :42-44). Nothing in the figures decides
the interval.

**Corroborates.**
- Fig 12 :99-102 (MDL applied to the relation) matches the fact that the same
  MDL quantity carries both sides: the factor is the price of the comparison.
- Fig 1 :19, :28 matches the `forall D` quantifier and the per-distribution
  parameter `ℓ`.
- Fig 6 :41-43 matches the asymmetry: the hardness at `ℓ/polylog ℓ` is a
  recorded theorem, while the `O(ℓ)` algorithm is a reach that a better
  algorithm would refute.
- Fig 4 :30-32 matches HN26's own framing: the gap is "small quantitative" and
  Pessiland is ruled out *iff* it is closed - a measured quantity with two
  named ends.
- Fig 8 :40-43 matches the paper's own two barriers (relativization;
  nonadaptive reductions): the remaining interval is either closable by a
  better algorithm or genuinely out of reach.
- Fig 14 :136-141 matches the natural-proofs shape of the algorithm side.

**Silent.** The figures say nothing about: the value of `ℓ`, the truth of the
HN equivalences, whether `NP ⊆ coAM`, whether Pessiland holds, or which world is
actual. No figure names `ℓ/polylog ℓ`, `O(ℓ)`, CMMSA, agnostic learning, coAM,
or OWF.

**Conflicts / strain (a conflict re-censuses).**
1. **The endpoint normalization.** STOC/ACM abstract and ECCC rev.1 download:
   `ℓ/polylog ℓ`. ECCC rev.1 abstract page: `ℓ^{1-o(1)}`. *Re-census:* same
   quantity, two normalizations; the polylog is the honest uncertainty and is
   kept as an OWED piece, not resolved by picking one.
2. **"The gap is not an error" vs "Pessiland is ruled out iff closed."** Fig 4
   says the gap is a measurement to keep; HN26 say closing it is the goal.
   *Re-census:* they agree - the measurement is progress precisely because
   closing it is the verdict; Fig 4 forbids *assuming* it closed without
   measuring, not attempting to close it.
3. **Worst-case vs average-case interval.** There are two intervals over the
   same quantity: the worst-case one (NP-hard at `ℓ/polylog ℓ` vs coAM at
   `O(ℓ)`) and the average-case one (hard on average at the small factor iff NP
   hard on average; easy on average at `O(ℓ)` iff no OWF). They are not the same
   object. *Re-census:* the worst-case interval, if closed at the hard end,
   forces `NP ⊆ coAM` (a collapse); the average-case interval, under `¬OWF`, is
   exactly Pessiland. This distinction is the loop's main new reading and the
   reason sub-question 3 cannot be answered from the worst-case rows.
4. **The `O(ℓ)` under no OWF is a theorem, not an algorithm in P.** Theorem 1.5
   gives `HeurBPP` easiness at `O(ℓ)` under `¬OWF`; Theorem 1.9 gives coAM at
   `O(ℓ)` worst-case. They are different kinds of statement. *Re-census:* kept
   apart; a `HeurBPP` algorithm is the average-case object, coAM is the
   worst-case one.

No surviving conflict with the figures. The figure verdict and the world search
agree on the shape and disagree on nothing read.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) /
UNREACHABLE (reading named) / GAP.

### HELD (established; each is a solid piece)

1. **The quantity and its hardness route.** MDL of agnostic-learning programs,
   carried by CMMSA (minimum weight of an assignment satisfying as many
   monotone formulas as possible). (HN26 2026, Definitions 1.2, 1.7; Hirahara
   FOCS 2022 for the MMSA lineage as reported by HN26.)
2. **The parameter.** `ℓ` = advice complexity of sampling, a measure of a
   distribution (HN26, Definition 1.1), robust up to constants.
3. **The lower end (worst case).** `GapCMMSA` is NP-hard at
   `σ = ℓ/polylog ℓ` under randomized many-one reductions (HN26, Theorem 1.8).
4. **The lower end (average case).** The average-case analogue is
   DistNP-complete on the induced `D` at `σ = ℓ/polylog ℓ` (HN26, Corollary 1.4).
5. **The upper end (worst case).** `GapCMMSA ∈ coAM` at `σ = C·ℓ` (HN26,
   Theorem 1.9), via secret sharing; optimal up to polylog unless `NP ⊆ coAM`.
6. **The average-case correspondences.** NP hard on average `<=>` hard at
   `σ1 = ℓ/polylog ℓ`; (io-)OWF exists `<=>` hard at `σ2 = C·ℓ` (HN26,
   Theorem 1.5 and abstract).
7. **The under-`¬OWF` approximator.** No (io-)OWF `=>` `GapLearn ∈ HeurBPP` at
   `σ = C·ℓ` for every polynomial-time samplable `D` (HN26, Theorem 1.5
   contrapositive; algorithm from HN23/IL90).
8. **The Pessiland equivalence.** Pessiland `<=>` hard at `σ1` and easy at
   `σ2` (HN26, Corollary 1.6).
9. **The CMMSA average-case threshold.** Worst-case hardness at `C·σ` implies
   errorless average-case hardness of NP; average-case hardness at `C·σ` implies
   an (io-)OWF (HN26, Theorem 1.10).
10. **The barriers.** Relativization (Wee's oracle where Pessiland exists);
    nonadaptive-reduction barrier (AGGM06); the coAM cap. (HN26 Section 1.3,
    reported as stated; the underlying papers were not opened this run.)
11. **Tether: per-object reading, the comparison bond, the measured gap,
    reach that can fall.** (Fig 1 :19, :28; Fig 12 :85-89, :99-102; Fig 4
    :30-32; Fig 6 :41-43.)

### OWED (the mint is named)

1. **An average-case approximator at `σ1 = ℓ/polylog ℓ` under `¬OWF`.** The
   smallest live piece. Under `¬OWF`, it is equivalent to excluding Pessiland
   (because easy at `σ2` already holds, so Pessiland `<=>` hard at `σ1`). Mint
   named: a polylog-factor improvement of the no-OWF agnostic learner.
2. **Equivalently: a proof that no-OWF implies easy at the small factor.**
   The contrapositive form: a hardness amplification from `σ1` to `σ2` that
   stays average-case.
3. **The exact endpoint.** Whether the lower end is `ℓ/polylog ℓ` or
   `ℓ^{1-o(1)}` - a normalization owed by the two records (ECCC abstract page
   vs ECCC download/ACM).
4. **The `ℓ`-regime.** HN26 rev.1 establishes the theorem for "ℓ sufficiently
   large constant"; the abstract states `ℓ(n) = ω(1)`. The exact regime is owed
   by the revision note and the abstract.
5. **Whether the improvement can be relativizing.** HN26 explicitly asks
   whether a relativizing proof could improve Theorem 1.5 to `ℓ/polylog ℓ`, and
   whether a relativizing barrier exists for that. Open per the source.

### UNREACHABLE (under which reading)

1. **Closing the worst-case interval at the hard end (`O(ℓ)` NP-hardness).**
   Would force `NP ⊆ coAM` because `O(ℓ)`-approximation is in coAM. Named as a
   route-ceiling, not attempted.
2. **Improving Theorem 1.9 from coAM to P.** HN26: "it remains unclear whether
   the upper bound of coAM in Theorem 1.9 can be improved to P." Not decided
   here.
3. **Which world is actual**, under any relativizing or finite-band census
   reading (banked in `loop_average_case_gap.md`).
4. **A circuit lower bound via magnification.** Not attempted (route-ceiling).

### GAP

1. **No figure line names the approximation factor, CMMSA, coAM or OWF.** The
   bridge from the comparison bond (Fig 12) to a multiplicative factor is the
   reader's inference.
2. **Whether the interval is underivable or merely at-budget** is undecided
   (Fig 8 :40-43), and no source read here decides it.
3. **No theorem separates "the `O(ℓ)` under `¬OWF` is optimal" from "it can be
   improved to `σ1`".** The paper's optimality statement is about the
   *worst-case* CMMSA factor (Theorem 1.8 vs 1.9), not about the average-case
   learner under `¬OWF`. The two must not be conflated.

**One sentence.** The factor is a comparison bond priced in bits (Fig 12), the
interval is measured per distribution (Fig 1) and is a measurement, not an
error (Fig 4), a closing technique must be imported (Fig 6), and the hardness
side is capped by coAM while the algorithm side has the complementarity shape
(Fig 14) - so under no OWF the known approximator is `O(ℓ)`, and an `ℓ^{1-o(1)}`
one is exactly Pessiland's exclusion.

---

## VERDICT

From the figures first, then the world.

**1. CMMSA and the average-case approximator, precisely.**
CMMSA is the collective monotone minimum-weight problem: given a collection
`Φ` of monotone `ℓ`-literal formulas over `n` variables, a weight function `w`
summing to 1, and a size parameter `s`, find the minimum `w`-weight of an
assignment satisfying as many formulas as possible. Its gap version
`GapCMMSA` asks to distinguish a Yes case (some `α` of weight `<= s` satisfies a
`1-ε` fraction) from a No case (no `α` of weight `<= σ·s` satisfies a `γ`
fraction). The average-case approximator is `GapLearn ∈ HeurBPP` at factor
`σ`: given samples from an unknown example oracle `E` samplable with advice `ℓ`,
output a hypothesis `h` of length `<= s·σ` whose error is within `γ` on a
`1-poly` fraction of instances, for every polynomial-time samplable `D`. It is
the algorithmic side of the same MDL quantity.

**2. What is known at each end, and under what assumption.**
- *Lower end `ℓ^{1-o(1)}` (ECCC) / `ℓ/polylog ℓ` (ACM abstract):* `GapCMMSA`
  is NP-hard at that factor (worst case, randomized many-one reductions); on
  the induced distribution the average-case analogue is DistNP-complete. This
  is unconditional hardness of the problem (it assumes nothing beyond the
  reduction).
- *Upper end `O(ℓ)` in coAM:* `GapCMMSA` has a coAM protocol at `C·ℓ`
  (worst case). This assumes nothing; it is a protocol. It implies the hardness
  is optimal up to polylog *unless* `NP ⊆ coAM` - a conditional, not a claim.
- *Average case:* hard at `σ1` iff NP is hard on average; easy at `σ2 = C·ℓ`
  iff no (io-)OWF. Both directions are theorems.

**3. Under no OWF, what changes - is the approximator known then?**
The worst-case hardness is unchanged (it is unconditional). What changes is the
average-case reading: under `¬OWF`, `GapLearn` is *known to be easy on average
at `O(ℓ)`*, for every samplable `D` (Theorem 1.5, algorithm from HN23/IL90).
At the small factor `σ1 = ℓ/polylog ℓ`, under `¬OWF`, *no approximator is
known*: since easy at `σ2` already holds, Pessiland is equivalent to hard at
`σ1`, so a `σ1` approximator under `¬OWF` exists exactly when Pessiland is
excluded. The question "is there an average-case approximator at `ℓ^{1-o(1)}`
under no OWF?" is therefore *exactly* the open Pessiland question in its
algorithmic form - not a smaller, easier question. The quantitative distance is
one polylog factor in the hypothesis length.

**4. Would closing the gap give a OWF, or only Pessiland's exclusion.**
Only Pessiland's exclusion. Closing proves "NP hard on average `=>` OWF
exists", which is a conditional OWF, not an unconditional one: in Algorithmica
or Heuristica the premise is false and the implication is vacuous, and no OWF
need exist there. It does not construct a OWF and does not touch
Minicrypt/Cryptomania. HN26 state it exactly: "Pessiland is ruled out if and
only if the small quantitative gap ... is closed."

**5. The smallest further piece.**
The polylog improvement of the no-OWF learner: from `O(ℓ)` to
`ℓ/polylog ℓ` (equivalently `GapLearn ∈ HeurBPP` at `σ1` under `¬OWF`). It is
an algorithm improvement on one side, not a new hardness theorem, and it does
not contradict the worst-case hardness (it is average-case only). A still
smaller, more methodological piece is the question HN26 itself leaves open:
whether the improvement can be obtained by a *relativizing* proof, or whether a
relativizing barrier exists for it. The exact endpoint normalization is a
record-level piece owed by the ECCC abstract page vs the download.

**Cost if wrong.** If the algorithm side cannot move, the interval stands and
Pessiland is consistent - the cost is one open world, not a false theorem. If
the worst-case squeeze is read as a closure, the cost is a false `NP ⊆ coAM`
claim, which is why the two intervals are kept apart.

**Undoable.** Yes. The record is additive: a refutation "adds a term that
refuses; it removes nothing" (Fig 6 :42-43). Every row is band-scoped and
re-readable.

**Reversed by.** (i) An average-case approximator at `σ1` under `¬OWF` (closes
the interval; rules out Pessiland). (ii) A proof that average-case hardness at
`σ1` implies average-case hardness at `σ2` (the contrapositive; same effect).
(iii) A proof that the `O(ℓ)` coAM protocol can be averaged or derandomized to
`σ1` (would move the worst-case side, with a collapse only if pushed to
`NP ⊆ coAM`). (iv) An exact-factor theorem fixing the endpoint. (v) A
relativizing barrier for the improvement, which would push the piece toward
UNREACHABLE rather than reverse the verdict. It is *not* reversed by a
worst-case `NP ⊆ coAM` collapse (that closes a different interval), nor by an
oracle separation read as a verdict, nor by any finite-band census.

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or
OWF-does-not-exist claim is made. No Pessiland-holds or Pessiland-is-ruled-out
claim is made. No lower bound against any circuit class is attempted. The world
conditions are reported as definitions; the implications as proven edges; the
converses as open. P VS NP: OPEN.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 4, 5, 6, 8, 12, 14
  quoted at the governing lines; searched for comparison, threshold, measure,
  average, distribution, settle, reach).
- `PvNP-Lean/papers/loop_gap_techniques.md` - the prior room-B loop (the
  multiplicative interval; the two intervals; OWED #1 as this question).
- `PvNP-Lean/papers/loop_average_case_gap.md`, `loop_five_worlds.md`,
  `owf_watson_loop.md` - banked prior loops referenced by the record (not
  re-opened this run).

**World search (secondary; opened this run).**
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC
  2026, DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1 (23 June 2026) - ECCC
  report page, ECCC full text, ACM PDF text, abstract opened.
- S. Hirahara, M. Nanashima, "Learning in Pessiland via Inductive Inference,"
  FOCS 2023, DOI 10.1109/FOCS57990.2023.00033; ECCC TR23-100 - ECCC full text
  excerpt opened (Theorem 2.3).
- "Approximating Red-Blue Set Cover and Minimum Monotone Satisfying
  Assignment," arXiv:2302.00213 - snippet only (MMSA_2 = Set Cover).

**Named within HN26 but not opened this run (not cited for any claim).**
- R. Wee, oracle where Pessiland exists (Wee06).
- A. Akavia, O. Goldreich, S. Goldwasser, D. Moshkovitz, nonadaptive-reduction
  barrier (AGGM06).
- S. Hirahara, "NP-Hardness of Learning Programs and Partial MCSP," FOCS 2022.
- R. Impagliazzo, D. Levin, FOCS 1990; Blum-Furst-Kearns-Lipton, Crypto 1993;
  Naor-Rothblum, ICML 2006.

**Banked (not re-opened this run).**
- R. Impagliazzo, "A Personal View of Average-Case Complexity," SCT 1995.
- A. Bogdanov, L. Trevisan, "Average-Case Complexity," FnT TCS 2(1), 2006.
