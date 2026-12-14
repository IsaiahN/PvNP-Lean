# WATSON loop - The approximation gap's technique space: what closes the interval between "NP hard on average" and "no OWF"

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read in full for the
governing lines), the banked prior loops (`loop_average_case_gap.md`,
`loop_five_worlds.md`, `owf_watson_loop.md`), and the published sources opened
this run (listed in SOURCES; nothing is cited that was not reached).

No claim about P vs NP is made anywhere in this note. No lower bound against
any circuit class is attempted. Where a source's statement contains a collapse
(`NP ⊆ coAM`, `P = NP`) it is reported as a conditional stated by the source,
never asserted.

---

## QUESTION

The prior loop (`loop_average_case_gap.md`) found that the frontier difference
between "NP hard on average" and "no OWF" is a **multiplicative approximation
gap**. Hirahara and Nanashima (STOC 2026 / ECCC TR26-052) characterize both
sides by the *same* quantity read at two approximation factors:

- NP hard on average  <=>  hard to approximate at a small factor
  (`ℓ/polylog ℓ` in the STOC abstract; `ℓ^{1-o(1)}` in ECCC rev.1),
- no OWF               <=>  easy to approximate at a large factor (`O(ℓ)`),

where `ℓ` is the "advice complexity of sampling" of the instance distribution.
Pessiland is exactly the world where both readings hold at once.

This loop asks about the **technique space**: what would close the interval,
what has been tried, and what each attempt got.

1. What exactly is the gap: which quantity is approximated, at which factors,
   in which direction?
2. What techniques exist for closing a multiplicative approximation gap in
   this area (derandomization, code-based reductions, amplification, hardness
   magnification)?
3. Which have been tried, and what did they get?
4. Would closing it give a OWF - or only Pessiland's exclusion?
5. What is the smallest live piece?

The residual `R` is the polylog-wide interval between the two factors, read per
endpoint and per distribution, never averaged (Fig 1 :19, :28).

---

## DOMAIN CENSUS

**R's arity.** Four slots, read separately (Fig 1 :19):

| slot | the object | the quantifier |
|---|---|---|
| a | the quantity: MDL of agnostic-learning programs (routed through CMMSA) | a number, min over programs/assignments |
| b | the factor `α >= 1` | a positive real, read multiplicatively |
| c | the instance ensemble: a distribution `D` over examples, with parameter `ℓ` | `forall` poly-time samplable `D` |
| d | the side: an approximator (algorithm/protocol) or a hardness reduction | `exists` algorithm vs `forall` algorithms |

Slot (b) is the whole object: (a) and (c) are shared by both sides, and (d) is
what the factor decides.

**R's symmetry.** Asymmetric and ordered. The bond is the comparison `⋛`
(Fig 12 :85-89): "a threshold relation between two quantities ... is it about
which is larger, rather than both being present? Yes." The two endpoints are
not interchangeable: the small factor is a *hardness* claim, the large factor
is an *easiness* claim. Swapping them changes the statement.

**R's scale.** Class-scale: all polynomial-time algorithms, all polynomial-time
samplable distributions, an `ℓ` that can be polynomial in the input length.
Against that, the finite record (the corridor's censuses at `n <= 25`) cannot
decide. Every row here is band-scoped.

**Domains, by actors / currency / anchor.**

| | this question |
|---|---|
| **actors** | distributions `D`; programs `M`; assignments; monotone formulas; the approximation algorithm; the PCP verifier; the coAM prover/verifier; the agnostic learner; the OWF (absent) |
| **currency** | two, and they do not add (Fig 12 :125-127): *bits* (description length, the exponent of the factor) and *actions* (samples from `D`, queries to the formula collection) |
| **anchor** | the true optimum `MDL(D)` - it does not update on what any approximator reports (Fig 2 :29-30, :33) |

Dependency order (Fig 3): the quantity -> the factor -> the algorithm/protocol
-> the hardness reduction -> the world statement. Each link consumes what the
one above produces.

---

## TETHER

The governing quantities were searched in `FIGURES_TEXT.md` and are quoted
verbatim before any conclusion, then strain-tested. The figures never name OWF,
approximation factor or polynomial time; what they govern is the *shape* of the
reading, and that is what is applied.

### Fig 12 - the comparison bond (the governing figure for a factor)

> Fig 12 :85-89 - "⋛ comparison a threshold relation between two quantities no is it about which is larger, rather than both being present? Yes."

> Fig 12 :99-102 - "A bond costs what it could have been, and nothing more. The price of an arrangement is the choice it records, so it is logarithmic in the number of bonds available. With one bond type the term is zero, and it rises as the vocabulary of bonds grows, and only then. A bond that costs nothing is a bond that carries nothing, which is the flat case. Which is the same bargain as the term itself, one level in: Rissanen's minimum description length applied to the relation rather than to the operands."

**Application.** The gap is a comparison bond, not a quantity: it relates two
numbers (the optimum and the approximant) by "which is larger". That is exactly
an approximation factor - an output `A` with `MDL <= A <= α·MDL`. The second
quote is the loop's own subject: MDL applied "to the relation rather than to
the operands" is the description length of the *program*, and the price of the
bond is logarithmic in the number of bonds available. The factor is the price
of the comparison, and it is charged in bits.

**Strain test.** The comparison bond is binary ("which is larger"); a
multiplicative factor is a *ratio*, which is a comparison plus a scale. The
seven bonds have no ratio operator, so the factor is not an atom of the figure
set - it is the comparison composed with the energy/budget reading (Fig 14 :21-25
"energy ... reads the budget"). Recorded as strain, not conflict: the comparison
is the part the figures carry, the scale is the reader's addition.

### Fig 4 - the gap is a measurement, not a defect

> Fig 4 :30-32 - "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked. The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

> Fig 14 :114 - "The gap shrinking is the dissolution's progress measure (Fig 4 :31-32)."

**Application.** The `ℓ^{o(1)}` interval is not a mistake in the theorem; it is
the measured loss between the coarse description (factor `O(ℓ)`) and the fine
one (factor `ℓ/polylog ℓ`). Fig 4 forbids treating it as an error to be
eliminated by fiat, and Fig 14 makes its *shrinking* the progress measure. So a
technique that narrows the interval is progress even if it never closes it, and
a claim that it is already closed without a measurement is "dead reckoning".

**Strain test.** The figure's round trip is abstraction-then-concretisation; the
approximation interval is optimise-then-approximate. The reading that survives:
the interval is a measured quantity. The reading that does not: that either
endpoint is "the truth". Recorded as strain.

### Fig 6 - closure, import, depth vs absence

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

> Fig 6 :14 - "the only operator that moves the wall"

> Fig 6 :27 - "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

> Fig 6 :41-43 - "AMENDMENT · the wall moves outward on import. It also moves inward, and this figure is silent on that. What is recorded only grows. What is reachable is derived, and it can fall. A refutation adds a term that refuses; it removes nothing, and the reach falls because something was added rather than because anything was deleted. So the closure and the reach are two quantities: one monotone, one not."

**Application.** A technique that closes the factor must be an *import* from a
frame whose closure differs - composing inside the existing tools cannot add
the missing atom. The monotone/non-monotone split is the shape of the two
sides: a **hardness proof is a recorded lower bound** (monotone: once proved it
cannot be un-proved), while **an algorithm is reach** (non-monotone: it can be
refuted by a better one). And `:27` is the Pessiland reading exactly: from
inside, "the factor is genuinely open" and "the factor is closed but un-found"
look the same.

**Strain test.** The figure's closure is over terms in a library; the factor
interval is over real numbers. The import reading transfers (a new reduction or
a new learner is an imported method). The "atom" language strains: a factor is
not an atom. Recorded as strain.

### Fig 8 - underivable vs unreachable at budget

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

**Application.** This is the classification the loop must make for the
polylog interval: is it **underivable** (no technique in the current closure can
close it) or **unreachable at budget** (the techniques exist and more search
finds them)? The figures do not decide it, and the answer is the loop's
`UNREACHABLE` line. The absence of a closing technique so far is a failed
search, not a proof.

### Fig 14 - the complementarity (the barrier shape)

> Fig 14 :136-141 - "a reader cheap to run and universal over the space / a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"

> Fig 14 :151 - "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."

**Application.** An approximator that is both *efficient* and *approximates at
the small factor* would be the "reader cheap to run and universal" - the very
object the complementarity says cannot co-occur in one property. This is the
Tether's statement of why the algorithm side is hard, and it is the
natural-proofs shape read as a reading-complementarity, not a circuit lower
bound. `:151` is the closing statement itself: a composition holding both
readings (hard at small, easy at large) in one pass would end the duality; its
proven non-existence would complete it. Closing the gap is exactly "the proven
non-existence" of Pessiland.

**Strain test.** The complementarity is stated for readings of one web; the two
factors are readings of one MDL quantity. It transfers. But the figure says the
*complete* statement is open (Fig 14 :145-146), so it cannot be used as a proved
barrier - only as a shape. Recorded as strain.

### Fig 1 - per object slot, never averaged

> Fig 1 :19 - "The residual is indexed by object slot, not aggregated."

> Fig 1 :22 - "Aggregating across slots is how a live signal disappears into an average."

> Fig 1 :28 - "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."

**Application.** The two factors are two slots of one residual. Reading "the
average approximation factor" over a family of distributions, or averaging the
two endpoints, is the error: each distribution `D` carries its own `ℓ` and its
own MDL, and the quantifier is `forall D`. The interval is per-object.

### Fig 5 - the guards and the MDL bargain

> Fig 5 :41 - "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting."

> Fig 5 :42-44 - "The acceptance test is a bargain, not a threshold. A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before. A term that explains everything by saying nothing fails this, and so does a term that explains one occasion perfectly."

**Application.** A proposed closing technique must pass the three guards (mass:
there is an actual interval; buildability: it composes from held pieces;
novelty: not already the coAM protocol) and then the bargain: does the new
technique plus the residual after it cost less than the residual before? An
`O(ℓ)` algorithm already exists (a threshold), so a technique that merely
restates `O(ℓ)` explains everything by saying nothing and fails.

### Fig 2 - the anchor and independence

> Fig 2 :29-30 - "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor."

> Fig 2 :33 - "The anchor must not update."

> Fig 2 :31-32 - "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

**Application.** The true optimum is the anchor: an approximator's report cannot move it. And the two endpoints are read from the same evidence pool (one MDL quantity), so hardness at one and easiness at the other are not independent confirmations - they are one quantity read twice. That is why the interval is the whole object and not two separate facts.

### Fig 9 - filters vs verdicts

> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

**Application.** An approximation algorithm is a filter: it returns a number in an interval. It never certifies the hardness of its own endpoint. A hardness reduction is a witness. The two are kept apart.

---

## WORLD

The field's state, from sources opened this run. Tether figures remain primary.
Only what was read is reported; each is attributed.

### 1. Hirahara-Nanashima 2026 - the characterization and the optimal hardness

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026,
DOI 10.1145/3798129.3800755; ECCC TR26-052 (revision 1, 23 June 2026). Opened:
the ECCC abstract/introduction and the ECCC feed text.

> "NP is hard on average if and only if the minimum description length of programs in agnostic learning is hard to approximate on average with an approximation factor ℓ/polylog(ℓ), where ℓ is a new complexity measure of a distribution called advice complexity of sampling."

> "A one-way function does not exist if and only if the minimum description length of programs in agnostic learning is easy to approximate on average with an approximation factor O(ℓ)."

> "In particular, Pessiland is ruled out if and only if the small quantitative gap in approximation factors ℓ/polylog(ℓ) and O(ℓ) is closed."

The quantity and the reduction:

> "Our characterization is based on an optimal NP-hardness result for the Collective Minimum Monotone Satisfying Assignment (CMMSA) Problem, whose task is, given as input a collection of monotone formulas with at most ℓ literals, to compute the minimum weight of an assignment that satisfies as many monotone formulas as possible."

> "We prove the NP-hardness of approximating the minimum weight within a factor of ℓ^{1−o(1)}, improving the previous inapproximability factor of ℓ^{Ω(1)} by Hirahara (FOCS 2022). This inapproximability factor is optimal up to the o(1) loss in the exponent, unless NP ⊆ coAM, because CMMSA admits a coAM protocol with approximation factor O(ℓ)."

Read per object: the ECCC revision states the lower end as `ℓ^{1-o(1)}`; the
STOC/ACM abstract states it as `ℓ/polylog ℓ`. They agree up to the polylog
factor. The exact endpoint is a record-level difference and is kept as an OWED
piece below, not averaged.

### 2. Hirahara 2022 - the previous hardness end and the Heuristica observation

S. Hirahara, "NP-Hardness of Learning Programs and Partial MCSP," FOCS 2022;
ECCC TR22-119. Opened: abstract and introduction.

- Reduces from MMSA (minimum monotone satisfying assignment - a monotone
  formula, find a satisfying assignment of minimum Hamming weight; "This
  problem generalizes set cover (which is the CNF version of the problem), and
  strong PCP-based inapproximability results are known for it" - as stated by
  the Simons Institute note on the paper).
- Proves NP-hardness of MINLT (learning efficient programs) and of the partial
  MCSP variant under randomized polynomial-time reductions.
- "Our result is provably nonrelativizing ... We observe that mildly improving our inapproximability factor is sufficient to exclude Heuristica, i.e., show the equivalence between average-case and worst-case complexities of NP."

This is the exact place the *factor* is tied to a *world*: a mild improvement
would exclude Heuristica. The Hirahara-Nanashima result is the sharpening that
instead reads the Pessiland interval.

### 3. Moshkovitz 2023 - regularizing the PCP behind the reduction

D. Moshkovitz, "Regularization of Low Error PCPs and an Application to MCSP,"
ISAAC 2023 (LIPIcs 283). Opened: abstract.

> "In this work we show how to regularize and reduce degree of PCPs with a possibly large number of queries and low soundness error. As an application, we prove NP-hardness of an unweighted variant of the collective minimum monotone satisfying assignment problem, which was introduced by Hirahara (FOCS'22) to prove NP-hardness of MCSP* ... under randomized reductions."

Read per object: the PCP-regularization technique is a *code-side* move - it
turns a low-error PCP into a regular, low-degree one so the reduction's gap is
clean. It is the same family as the code-based reductions below, applied to the
MDL/CMMSA side.

### 4. Dumer-Micciancio-Sudan 1999/2003 - the minimum distance problem

I. Dumer, D. Micciancio, M. Sudan, "Hardness of Approximating the Minimum
Distance of a Linear Code," FOCS 1999 / IEEE Trans. Inform. Theory 49(1), 2003.
Opened: the paper's own text at people.csail.mit.edu.

> "The main result of this paper ... is that approximating the minimum distance problem within any constant factor is hard for NP under polynomial reverse unfaithful random reductions (RUR-reductions), and approximating it within 2^{log^{1−ε} n} is hard under quasi-polynomial RUR-reductions."

> "... we use direct product constructions to amplify the inapproximability factor to any constant and to any factor 2^{log^{1−ε} n}"

Read per object: MDP is the closest structural sibling of the MDL quantity
(minimum distance vs minimum description length - both minima over a
combinatorial object, both approximated multiplicatively). The two techniques
it demonstrates are (i) a randomized reduction from a gap problem and (ii)
*direct-product amplification* to widen the factor.

### 5. Hirahara-Ogitsuka 2026 - one-sided-error and derandomized reductions

S. Hirahara, K. Ogitsuka, "One-Sided-Error Parameterized Reductions for the
Minimum Distance and Shortest Vector Problems," APPROX/RANDOM 2026 (LIPIcs
392, article 46). Opened: abstract and theorem snippets.

- Deterministic reductions for MDP/SVP are "notoriously difficult".
- Gives randomized FPT many-one reductions with *one-sided error* (NO maps to
  NO always), for constant factors.
- Derandomizes them under an assumption about nondeterministic circuits (as
  reported by the 2026 arXiv paper below).
- Lineage stated in the paper: Dumer-Micciancio-Sudan (randomized NP-hardness,
  every constant factor); Cheng-Wan (derandomized); Austrin-Khot and
  Micciancio (simpler deterministic reductions).

### 6. Deterministic parameterized inapproximability 2026

"Deterministic Parameterized Inapproximability of the Shortest Vector and
Minimum Distance Problems," arXiv:2611.26273 (2026). Opened: introduction.

> "we deterministically construct a locally dense code, the coding analogue of a locally dense lattice."

Read per object: the *code-based* technique at its current frontier - locally
dense codes make the reduction deterministic. This is the strongest form the
MDP lineage has, and it is not yet available for the MDL/CMMSA quantity.

### 7. Hirahara 2018 - non-black-box worst-case to average-case

S. Hirahara, "Non-Black-Box Worst-Case to Average-Case Reductions within NP,"
FOCS 2018 / SIAM J. Comput. 2023. Opened: abstract snippet.

> "There are significant obstacles to establishing an equivalence between the worst-case and average-case hardness of NP: Several results suggest that black-box worst-case to average-case reductions are not likely to be used ... This paper overcomes the barrier. We present the first non-black-box worst-case to average-case reduction from a problem outside coNP ... to a distributional NP problem."

The technique is hitting-set-generator / reconstructive-PRG based, and is
inherently non-black-box (as argued by Watanabe, APPROX/RANDOM 2020, who shows
it cannot be black-box without unproven assumptions). This is the technique
that links a *worst-case* hardness proof to the *average-case* statement - i.e.
the bridge between the two rows of the Hirahara-Nanashima characterization.

### 8. Hardness magnification

L. Chen, C. Jin, R. Williams, "Hardness Magnification for all Sparse NP
Languages," FOCS 2019 (ECCC TR19-118). Opened: abstract and slides.

> "... minor (n^{1+ε}-style) lower bounds for MCSP[2^{o(m)}] or MKtP[2^{o(m)}] would imply breakthrough circuit lower bounds such as NP is not in P/poly, NP is not in NC^1, or EXP is not in P/poly."

(It attributes the discovery of magnification to Oliveira-Santhanam, FOCS 2018,
which this run did not open.) Read per object: magnification turns a *small*
lower bound into a *large* one. It is a hardness-side technique, and it lands
in circuit lower bounds - which this loop does not attempt (route-ceiling). It
is reported, not pursued.

### 9. The average-case / worst-case gap, 2026 (snippet level)

"The Gap Between Average-Case and Worst-Case Complexity" (GHLLO26, PDF at
dcs.warwick.ac.uk). Opened: introduction snippet only.

> "Most recently, Liu and Pass [LP26] eliminated the compression gap entirely in the large threshold regime, where the description length threshold is close to the input length, obtaining a worst-case to average-case reduction for the exact problem under a standard derandomization assumption."

Read per object: even on the average-case-to-worst-case side, the last compression
gap was closed only in a *regime* (large threshold) and only under a
derandomization assumption. This is the closest thing to a successful "close the
gap" and it is partial. Cited at snippet level, plainly.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the reading: the factor is a
comparison bond priced in bits (Fig 12 :85-89, :99-102); the interval is a
measured gap, and narrowing it is progress (Fig 4 :30-32; Fig 14 :114); a closing
technique must be an import (Fig 6 :23), and hardness is monotone while an
algorithm is reach that can fall (Fig 6 :41-43); underivable vs unreachable is
the classification the loop owes (Fig 8 :40-43); the algorithm side has the
complementarity shape (Fig 14 :136-141, :151); and the interval is per
distribution (Fig 1 :19, :28). Nothing in the figures decides the interval.

**Corroborates.**
- Fig 4 :30-32 (the gap is a measurement, not an error) matches Hirahara-
  Nanashima's own framing: the gap is "small quantitative", and Pessiland is
  ruled out *iff* it is closed - the interval is a measured quantity with two
  named ends.
- Fig 12 :99-102 (a bond costs what it could have been; MDL applied to the
  relation) matches the fact that the *same* MDL quantity carries both sides:
  the factor is the price of the comparison, and the quantity is the description
  length of the program.
- Fig 6 :41-43 (closure monotone, reach not) matches the asymmetry of the
  techniques: hardness results are recorded and cannot be un-recorded, while the
  `O(ℓ)` algorithm is a reach that a better algorithm would refute.
- Fig 8 :40-43 (underivable vs at-budget) matches the paper's own `NP ⊆ coAM`
  caveat: the hardness side is capped by a protocol, so the remaining interval is
  either closable by a better algorithm (at-budget) or not (underivable).
- Fig 14 :136-141 (the complementarity) matches the fact that the algorithm side
  has the natural-proofs shape: an efficient small-factor approximator is the
  "universal reader" the complementarity excludes.

**Silent.** The figures say nothing about: the value of `ℓ`, the truth of the
Hirahara-Nanashima equivalences, whether `NP ⊆ coAM`, or which world is actual.
No figure names `ℓ/polylog ℓ`, `O(ℓ)`, CMMSA, agnostic learning, or coAM.

**Conflicts / strain (a conflict re-censuses).**
1. **The endpoint normalization.** STOC abstract: `ℓ/polylog ℓ`. ECCC rev.1:
   `ℓ^{1-o(1)}`. *Re-census:* same quantity, two normalizations; the polylog is
   the honest uncertainty and is kept as an OWED piece, not resolved by picking
   one.
2. **"The gap is not an error" vs "Pessiland is ruled out iff closed."** Fig 4
   says the gap is a measurement to keep; Hirahara-Nanashima say closing it is
   the goal. *Re-census:* they agree - the measurement is progress precisely
   because closing it is the verdict; Fig 4 forbids *assuming* it closed
   without measuring, not attempting to close it.
3. **Worst-case vs average-case "gap".** There are two intervals over the same
   quantity: the *worst-case* one (NP-hard at `ℓ^{1-o(1)}` vs coAM at `O(ℓ)`)
   and the *average-case* one (hard on average at small factor vs easy on
   average at `O(ℓ)` if no OWF). They are not the same object. *Re-census:* the
   worst-case interval, if closed at the hard end, forces `NP ⊆ coAM` (a
   collapse), not a OWF; the average-case interval, if closed, rules out
   Pessiland. This distinction is the loop's main new reading.

No surviving conflict with the figures. The figure verdict and the world search
agree on the shape and disagree on nothing read.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) /
UNREACHABLE (reading named) / GAP.

### HELD (established; each is a solid piece)

1. **The quantity.** MDL of agnostic-learning programs, with the hardness routed
   through CMMSA (minimum weight of an assignment satisfying as many monotone
   formulas as possible). (Hirahara-Nanashima 2026; Hirahara FOCS 2022 for the
   MMSA lineage.)
2. **The parameter.** `ℓ` = advice complexity of sampling, a new measure of a
   distribution. (Hirahara-Nanashima 2026.)
3. **The lower end.** NP-hard to approximate the minimum weight within
   `ℓ^{1-o(1)}` (ECCC) / `ℓ/polylog ℓ` (STOC). (Hirahara-Nanashima 2026,
   improving Hirahara FOCS 2022's `ℓ^{Ω(1)}`.)
4. **The upper end.** CMMSA at `O(ℓ)` is in coAM. (Hirahara-Nanashima 2026.)
5. **The squeeze.** The hardness end is optimal up to `o(1)` in the exponent
   *unless* `NP ⊆ coAM`. (Hirahara-Nanashima 2026, stated conditionally.)
6. **The average-case correspondences.** NP hard on average <=> hard at the
   small factor; no OWF <=> easy at `O(ℓ)`. (Hirahara-Nanashima 2026.)
7. **The equivalence of the goal.** Pessiland is ruled out <=> the factor gap is
   closed. (Hirahara-Nanashima 2026.)
8. **The `K^t` invariant.** OWF exists <=> `K^t` is mildly hard-on-average.
   (Liu-Pass FOCS 2020; banked in `loop_average_case_gap.md`.)
9. **The reduction barrier.** No non-adaptive black-box worst-case-to-average-
   case reduction for NP unless the polynomial hierarchy collapses.
   (Feigenbaum-Fortnow 1993; Bogdanov-Trevisan 2006; banked.)
10. **Tether: per-object reading, the comparison bond, the measured gap.**
    (Fig 1 :19, :28; Fig 12 :85-89; Fig 4 :30-32.)

### OWED (the mint is named)

1. **An average-case approximator at `ℓ^{1-o(1)}` under no OWF.** If no OWF
   gives an algorithm at the small factor (instead of `O(ℓ)`), then NP is not
   hard on average, and Pessiland is excluded. This is the smallest live piece:
   it is an *algorithm* improvement on one side, not a new hardness theorem, and
   it does not contradict the worst-case NP-hardness (it is average-case only).
2. **A hardness amplification from the small factor to `O(ℓ)` that stays
   average-case.** Equivalent to (1) contrapositive. It must *not* be a
   worst-case reduction to `O(ℓ)`, because that would put `NP ⊆ coAM`.
3. **The exact endpoint.** Whether the lower end is `ℓ/polylog ℓ` or
   `ℓ^{1-o(1)}` - a normalization, owed by the two records.
4. **A deterministic or one-sided-error reduction for the MDL quantity.** The
   MDP sibling has them (Cheng-Wan; Hirahara-Ogitsuka; arXiv 2611.26273);
   MDL/CMMSA does not yet.
5. **A direct-product amplification for the MDL factor.** MDP amplified a
   constant factor to `2^{log^{1-ε} n}` by direct product (Dumer-Micciancio-
   Sudan); whether the same move widens the MDL factor is open.

### UNREACHABLE (under which reading)

1. **Closing the *worst-case* interval at the hard end (`O(ℓ)` NP-hardness).**
   Would give `NP ⊆ coAM` (because `O(ℓ)`-approximation is in coAM). Named as a
   route-ceiling, not attempted.
2. **Which world is actual**, under any relativizing or finite-band census
   reading (banked; `loop_average_case_gap.md`).
3. **A circuit lower bound via magnification.** Magnification is the hardness
   technique that lands here (Chen-Jin-Williams 2019), and this loop does not
   attempt circuit lower bounds.
4. **The all-distributions quantifier from a one-distribution record**
   (Fig 8 :40-43; banked).

### GAP

1. **No figure line names the approximation factor, CMMSA or coAM.** The bridge
   from the comparison bond (Fig 12) to a multiplicative factor is the reader's
   inference.
2. **The two intervals (worst-case and average-case) are not separated by any
   theorem read here.** They are separated by the definitions (one quantifies
   over all instances, the other over a distribution), and that separation is a
   reading, named not filled.
3. **Whether the interval is underivable or merely at-budget** is undecided
   (Fig 8 :40-43), and no source read here decides it.

**One sentence.** The factor is a comparison bond priced in bits (Fig 12), the
interval is a measured gap (Fig 4), a closing technique must be imported (Fig
6), and the hardness side is capped by coAM while the algorithm side has the
complementarity shape (Fig 14) - so the smallest live piece is an
average-case approximator at the small factor under no OWF, which is exactly
Pessiland's exclusion.

---

## VERDICT

From the figures first, then the world.

**1. What exactly is the gap.**
The approximated quantity is the minimum description length of programs that
predict labels from an unknown distribution in agnostic learning, carried by
the same hardness as the minimum weight of an assignment satisfying a
collection of monotone formulas (CMMSA). The parameter is `ℓ`, the advice
complexity of sampling of the distribution. The factors are multiplicative:
hardness at `ℓ/polylog ℓ` (STOC) or `ℓ^{1-o(1)}` (ECCC), and easiness at
`O(ℓ)`. The ratio of the endpoints is `ℓ^{o(1)}` (a polylog). The direction:
the *small* factor is the hardness claim (a stronger demand), the *large*
factor the easiness claim (a weaker demand). Pessiland is the world where the
answer flips inside the interval. The Tether's form: a comparison bond between
two quantities, priced in bits (Fig 12 :85-89, :99-102), measured per
distribution (Fig 1 :19, :28).

**2. What techniques exist.**
Five families, each mapped to its place:

- *PCP / gap-amplification reductions* (hardness side): build a gap-preserving
  reduction from a PCP; Moshkovitz's regularization (ISAAC 2023) is the
  instance on the CMMSA side. This is what produced `ℓ^{Ω(1)}` then `ℓ^{1-o(1)}`.
- *Proof-system upper bounds* (the coAM protocol): the `O(ℓ)` protocol is what
  caps the hardness side. It is a technique that "closes from above" and, if
  pushed to the small factor, would force `NP ⊆ coAM`.
- *Code-based reductions* (the MDP sibling): reverse-unfaithful random
  reductions (Dumer-Micciancio-Sudan), derandomization (Cheng-Wan), one-sided
  error (Hirahara-Ogitsuka), locally dense codes for deterministic parameterized
  reductions (arXiv 2611.26273).
- *Amplification*: direct products widen a factor (Dumer-Micciancio-Sudan);
  the MDL analogue is untried.
- *Non-black-box worst-case-to-average-case* (Hirahara FOCS 2018): the bridge
  from a worst-case hardness proof to the average-case statement.
- *Hardness magnification* (Chen-Jin-Williams FOCS 2019, after
  Oliveira-Santhanam 2018): turns a small lower bound into a circuit lower
  bound - reported, outside this loop's ceiling.

**3. What was tried and what it got.**
The hardness side was tried twice, and got essentially the whole interval:
`ℓ^{Ω(1)}` (Hirahara FOCS 2022, via MMSA and PCP inapproximability) then
`ℓ^{1-o(1)}` / `ℓ/polylog ℓ` (Hirahara-Nanashima 2026, via CMMSA), which is
optimal up to `o(1)` in the exponent unless `NP ⊆ coAM` because of the `O(ℓ)`
coAM protocol. The algorithm side was tried and got `O(ℓ)` (the coAM protocol,
and the no-OWF average-case learner of Hirahara-Nanashima's inductive-inference
line). The average-case-to-worst-case side got a non-black-box reduction (2018)
and, in 2026, eliminated a compression gap only in a large-threshold regime
under a derandomization assumption. The MDP sibling got constant-factor RUR
reductions, `2^{log^{1-ε} n}` by direct product, derandomization, one-sided
error, and deterministic parameterized hardness. So: the *hardness* half of the
interval is essentially done; the *algorithm* half is at `O(ℓ)` and has not
moved.

**4. Would closing it give a OWF - or only Pessiland's exclusion.**
Only Pessiland's exclusion. Hirahara-Nanashima state it exactly: "Pessiland is
ruled out if and only if the small quantitative gap ... is closed." That is
equivalent to proving "NP hard on average => OWF exists", which is a conditional
OWF, not an unconditional one: if NP is easy on average the implication is
vacuous, and the world could be Heuristica or Algorithmica. It does not
construct a OWF, and it does not touch Minicrypt/Cryptomania. It is the exact
exclusion of the one world between average-case hardness and cryptography.

**5. The smallest live piece.**
An average-case approximation algorithm for the MDL quantity at the small
factor (`ℓ^{1-o(1)}`) under the assumption that no OWF exists. It is the mint
that would close the interval from the algorithm side without forcing
`NP ⊆ coAM`: no-OWF would then imply NP is not hard on average, i.e. Pessiland
is empty. It is `OWED` and it is the piece whose failure is `UNREACHABLE` only
if a complementarity statement (Fig 14 :136-141) is completed.

**Cost if wrong.** If the algorithm side cannot move, the interval stands and
Pessiland is consistent - the cost is one open world, not a false theorem. If
the worst-case squeeze is read as a closure, the cost is a false `NP ⊆ coAM`
claim, which is why the two intervals are kept apart.

**Undoable.** Yes. The record is additive: a refutation "adds a term that
refuses; it removes nothing" (Fig 6 :42-43). Every row is band-scoped and
re-readable.

**Reversed by.** (i) An average-case approximator at the small factor under no
OWF (closes the interval; rules out Pessiland). (ii) A proof that average-case
hardness at the small factor implies average-case hardness at `O(ℓ)`. (iii) A
proof that the `O(ℓ)` coAM protocol can be averaged/derandomized to the small
factor. (iv) An exact-factor theorem fixing the endpoint. (v) A separation
showing the two average-case endpoints are genuinely distinct (would confirm
the interval is real, not reverse the verdict). It is *not* reversed by a
worst-case `NP ⊆ coAM` collapse (that closes a different interval), nor by an
oracle separation read as a verdict, nor by any finite-band census.

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or
OWF-does-not-exist claim is made. No Pessiland-holds or Pessiland-is-ruled-out
claim is made. No lower bound against any circuit class is attempted. The
world conditions are reported as definitions; the implications as proven edges;
the converses as open. P VS NP: OPEN.

---

## SOURCES

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 4, 5, 6, 8, 9, 12,
  13, 14 quoted at the governing lines; searched for gap, approximation,
  closure, comparison, threshold, import, instrument).
- `PvNP-Lean/papers/loop_average_case_gap.md` - the prior loop (the gap as a
  multiplicative interval; the `K^t` invariant; the reduction barrier).
- `PvNP-Lean/papers/loop_five_worlds.md` - the five-worlds loop (Pessiland =
  the gap).
- `PvNP-Lean/papers/owf_watson_loop.md` - the OWF-shape loop (the kernel, the
  import, the complementarity).

**World search (secondary; opened this run).**
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC
  2026, DOI 10.1145/3798129.3800755; ECCC TR26-052 rev.1 - abstract and
  introduction opened (ECCC download, ECCC feed, ACM abstract).
- S. Hirahara, "NP-Hardness of Learning Programs and Partial MCSP," FOCS 2022;
  ECCC TR22-119 - abstract and introduction opened; plus the Simons Institute
  note on it (MMSA generalizes set cover).
- D. Moshkovitz, "Regularization of Low Error PCPs and an Application to
  MCSP," ISAAC 2023 (LIPIcs 283) - abstract opened (Dagstuhl metadata and PDF).
- I. Dumer, D. Micciancio, M. Sudan, "Hardness of Approximating the Minimum
  Distance of a Linear Code," FOCS 1999 / IEEE Trans. IT 49(1), 2003 - the
  paper's own text opened (people.csail.mit.edu).
- S. Hirahara, K. Ogitsuka, "One-Sided-Error Parameterized Reductions for the
  Minimum Distance and Shortest Vector Problems," APPROX/RANDOM 2026 (LIPIcs
  392, 46) - abstract and theorem snippets opened.
- "Deterministic Parameterized Inapproximability of the Shortest Vector and
  Minimum Distance Problems," arXiv:2611.26273 (2026) - introduction opened.
- S. Hirahara, "Non-Black-Box Worst-Case to Average-Case Reductions within
  NP," FOCS 2018 / SIAM J. Comput. 2023 - abstract snippet opened; O. Watanabe,
  "On Nonadaptive Security Reductions of Hitting Set Generators," APPROX/
  RANDOM 2020, for the "inherently non-black-box" reading.
- L. Chen, C. Jin, R. Williams, "Hardness Magnification for all Sparse NP
  Languages," FOCS 2019 (ECCC TR19-118) - abstract and slides opened. It
  attributes magnification to Oliveira-Santhanam, FOCS 2018 (named, not
  opened).
- "The Gap Between Average-Case and Worst-Case Complexity" (GHLLO26) - PDF
  introduction snippet only; cited at snippet level, plainly.

**Banked from prior loops (not re-opened this run; used only as already
recorded).**
- R. Impagliazzo, "A Personal View of Average-Case Complexity," SCT 1995.
- A. Bogdanov, L. Trevisan, "Average-Case Complexity," FnT TCS 2(1), 2006.
- Y. Liu, R. Pass, "On One-way Functions and Kolmogorov Complexity," FOCS 2020.

**Named but not opened (not cited for any claim).**
- R. Oliveira, R. Santhanam, "Hardness Magnification for Natural Problems,"
  FOCS 2018.
- J. Feigenbaum, L. Fortnow, "Random-Self-Reducibility of Complete Sets," SIAM
  J. Comput. 22(5), 1993.
