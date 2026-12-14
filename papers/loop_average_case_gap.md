# WATSON loop - The average-case gap: what separates average-case hardness from worst-case hardness, and why OWF is not P != NP

Read-only loop. Grade: read-grade. No builds, no record edits, no commits.
Sources: the Tether figures (`watson/FIGURES_TEXT.md`, read in full for the
governing lines), the banked world rows (`watson_world_pessiland.md`,
`watson_world_heuristica.md`, `PvNP-Lean/papers/worlds/`, the prior loops
`loop_five_worlds.md`, `owf_watson_loop.md`), and the published sources opened
below. Every source cited was read; nothing is cited unread. No claim about
P vs NP is made anywhere in this note; where a world-definition contains
"P != NP" it is reported as a definition, never asserted.

---

## QUESTION

Stated in effect terms. Two hardness notions are usually run together and are
not the same object:

- **worst-case hardness**: no efficient algorithm is correct on every input
  (one hard instance is enough to witness hardness);
- **average-case hardness**: no efficient algorithm is correct on a
  non-negligible fraction of inputs drawn from a distribution `D`.

A one-way function (OWF) is a third thing again: an efficiently computable
`f` such that no efficient algorithm inverts `f(x)` on a random `x`. The
relation between the three is one-directional and known to be one-directional:

```
OWF  =>  DistNP not in AvgP  =>  P != NP
```

Each `=>` is proven; no converse is. The middle world - average-case hard NP
with no OWF - is Pessiland (Impagliazzo 1995). The question this loop runs:

1. What exactly is the average-case hardness definition, and how does it
   differ from worst-case?
2. Why does a hard-on-average distribution not give a OWF (the Pessiland
   obstruction)?
3. What extra structure does an OWF need beyond hard-on-average NP?
4. Is there a known invariant of the OWF class that the hard-on-average class
   lacks?
5. Where does the Tether place the difference - which figure governs "hard
   for a distribution" vs "hard for the worst case"?

The residual `R` is the gap between "hard for a distribution" and "hard for
the worst case", read with the OWF slot kept separate. It is indexed by slot,
never averaged (Fig 1 :19).

---

## DOMAIN CENSUS

**R's arity.** Three slots, read separately and never merged (Fig 1 :19):

| slot | the object | the quantifier |
|---|---|---|
| a | worst-case hardness of a language | `forall` algorithms, `exists` input wrong |
| b | average-case hardness of a distributional problem | `forall` algorithms, `forall` samplable `D`, error set has non-negligible `D`-measure |
| c | inversion hardness of an efficient map | `exists` efficient `f`, `forall` algorithms, `f(x)` invertible only with negligible probability over `x` |

Slot (c) is the OWF slot. The whole question is whether (b) forces (c). It is
not known that it does, and Pessiland is the name of the world where it does
not.

**R's symmetry.** Asymmetric and ordered. The implication tower is directed
(`Cryptomania => Minicrypt => Pessiland-hardness => not-Heuristica =>
not-Algorithmica`); swapping operands changes the claim. The bond is a
sequence (`=>`), not a conjunction (Fig 12 :46-47: "the typed relation between
two operands ... which one holds is not recoverable from the operands").

**R's scale.** Class-scale quantifiers (all algorithms, all samplable
distributions, all adversaries) against a finite record (the corridor's
censuses at n <= 25). A finite-band measurement cannot decide an all-N
question; every row here is band-scoped.

**Domains, by actors / currency / anchor.**

| | this question |
|---|---|
| **actors** | distributional problems `(L,D)`; efficient maps `f`; the five worlds read as frames; the actual computational world |
| **currency** | two, and they do not add (Fig 12 :125-126): *bits* (what a definition or characterization costs) and *actions* (what it costs to find out whether a hardness claim holds) |
| **anchor** | the actual complexity facts. It does not update on what any frame thinks (Fig 2 :29-30, :33). Whether it is reachable is the open part |

Dependency order: the definitions (domain 1) feed the world-frames (domain 2);
the frames range against the world (domain 3); the record cannot reach domain 3
directly.

---

## TETHER

The governing quantities were searched in `FIGURES_TEXT.md` and are quoted
verbatim before any conclusion, then strain-tested. The figures never name OWF,
average-case hardness or polynomial time (the gap banked in
`owf_watson_loop.md`); what they govern is the *shape* of the reading, and that
is what is applied here.

### Fig 1 - the residual per object slot (the governing figure)

> Fig 1 :19 - "The residual is indexed by object slot, not aggregated."

> Fig 1 :20 - "Support is satisfied when some slot carries positive mass, so a global residual near zero with one live slot is a legal state and not an inert one."

> Fig 1 :22 - "Aggregating across slots is how a live signal disappears into an average."

> Fig 1 :28 - "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look."

**Application.** This is the exact formal shape of the worst-case / average-case
distinction. Worst-case hardness is the existential over slots: *some* instance
carries positive mass (Fig 1 :20). Average-case hardness is the mass-weighted
aggregate over slots under `D`. The figure says the two are different readings
of the same residual vector and that aggregating is how the live slot
disappears: an algorithm can have a global residual near zero (small expected
error) with one live slot (a hard region of positive `D`-mass) - and that is a
*legal state*, which is precisely Heuristica's shape (worst-case hard,
average-easy) or, read the other way, the shape that makes a distributional
problem hard while every individual instance is "usually" fine. The figure
forbids reading the average as the worst case and the worst case as the
average.

**Strain test.** Maps cleanly, with one deformation: the figure speaks of a
residual vector indexed by object slot; a distribution is a weight over an
*unenumerated* population of objects, not a fixed vector of slots. The reading
that survives: per-object readings, never averaged (the record's A4). The
reading that does not survive: treating "the distribution's average" as one of
the slots. Recorded as strain, not conflict.

### Fig 2 - the ground and independence

> Fig 2 :29-30 - "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when you push on it, it is not an anchor."

> Fig 2 :33 - "The anchor must not update."

> Fig 2 :31-32 - "Independence, between two frames, is how little they draw on the same evidence. Two people reading the same report are not two frames; two instruments pointed at the same thing are. Independence is what makes agreement mean something."

**Application.** The distribution `D` is a *frame* over the instances; the
instance-level fact is the *ground*. A hardness claim "for distribution `D`"
is a frame-side statement and does not settle the world; the anchor (the
actual complexity facts) does not move because a particular `D` was chosen. The
Pessiland / Minicrypt pair are two frames reading overlapping evidence (the
same OWF-absence rows), so their agreement is close to worthless as a verdict -
Fig 2 :31-32 read exactly.

**Strain test.** The anchor here is real but unreachable by the frames doing
the arguing (the frames *are* the candidate worlds). Fig 2 governs in its weak
form: agreement is not verdict; only an independent instrument would be.

### Fig 6 - closure and the two kinds of unreachability

> Fig 6 :27 - "Which is why some unreachability is depth and some is genuine absence, and from inside the frame the two look the same."

> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

**Application.** This is the Pessiland/Minicrypt boundary's governing line,
already banked verbatim in `watson_world_pessiland.md`: from inside the
record, "the structure does not exist" (Pessiland) and "the structure exists
and is un-found" (Minicrypt/Cryptomania) are indistinguishable. The gap between
hard-on-average and OWF is exactly a place where depth and absence look the
same from inside.

### Fig 8 - independence read twice, and the scope line

> Fig 8 :47 - "Independence is one quantity read twice."

> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."

> Fig 8 :40-43 - "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

**Application.** "Hard for a distribution" and "hard for the worst case" draw
on the same evidence pool (the same instances) - independence is one quantity
read twice - so their difference is a difference in the *reading*, not in the
evidence. And the absence of a OWF instrument is a search that found nothing:
never a proof of absence (Fig 8 :39). The all-distributions quantifier is
underivable from a one-distribution record, not merely unreachable at budget
(Fig 8 :40-43).

### Fig 13 - the narrowing law

> Fig 13 :136-138 - "What it can do is narrow. It can say the question is not one question and must be split before it is searched again. It can characterise what is missing in effect terms, which is the description that travels to a frame that may hold it. And it can say the answer is out of reach with the library as it stands, so something has to be imported before it is asked again."

**Application.** The average-case gap is not one question: it is (i) worst-case
to average-case, (ii) average-case to OWF, (iii) OWF to the other crypto
primitives. Each is split and read separately. The missing piece is
characterised in effect terms below.

### Fig 5 - one guard at zero stops the mint

> Fig 5 :41 - "Any one of them at zero stops the mint entirely. Which is why a system that is minting nothing may have nothing wrong with its minting."

**Application.** Pessiland's own Tether form (banked in `watson_world_pessiland.md`):
hardness is present, the structural guard (the keying bond) is at zero, so no
manufacture and no cryptography - and nothing is wrong with the minting. This
is why "no OWF" is not a defect of a proof attempt; it is a world-level
condition.

---

## WORLD

The field's state, from sources opened this run (Tether figures remain
primary).

### 1. Impagliazzo 1995 - the five worlds

R. Impagliazzo, "A Personal View of Average-Case Complexity," Proc. 10th IEEE
Conf. on Structure in Complexity Theory, 1995, pp. 134-147. (The text below was
read from the paper's own text as returned by search; the PDF itself was not
retrievable by the fetch tool - stated plainly.)

> "Pessiland is, to my mind, the worst of all possible worlds, the world in which there are hard average-case problems, but no one-way functions. By the non-existence of one-way functions, we mean that any process f(x) that is easy to compute is also easy to invert in the sense that, for almost all values of x, given f(x), it is possible to find some x' with f(x') = f(x) in roughly the same amount of time it took to compute f(x). ... In Pessiland, it is easy to generate many hard instances of NP-problems. For any such process of generating problems, consider the function which takes the random bits used by the generator as input and outputs the problem."

This is the Pessiland obstruction in Impagliazzo's own words: the generator
`G(r) = problem` is easy to compute, so (no OWF) it is easy to invert - the
random bits are recoverable from the problem. Generating a hard instance does
not manufacture a secret. The world is consistent: hardness without
unpredictability.

### 2. Levin 1986 - average-case complexity and DistNP

L. Levin, "Average Case Complete Problems," SIAM J. Comput. 15(1):285-286,
1986. (Read here through the opened accounts below; Levin's paper itself was
not opened.)

The definitions, as stated in the opened sources:

- *distributional problem*: a pair `(L,D)`, `L` a decision problem, `D` a
  distribution over inputs.
- *DistNP*: `L` is in NP and `D` is polynomial-time computable (or, in the
  samplable variant, polynomial-time samplable).
- *AvgP*: the distributional problems with an efficient-on-average algorithm.

A. Bogdanov, L. Trevisan, "Average-Case Complexity," Foundations and Trends in
Theoretical Computer Science 2(1):1-106, 2006 (revised 2021), opened as the
arXiv HTML version, states the tractability definition:

> "In (an equivalent formulation of) Levin's definition [Lev86], an algorithm is polynomial-time-on-average if there is a constant c > 0 such that the probability, over inputs of length n, that the algorithm takes more than time T is at most poly(n)/T^c."

And the reduction's domination condition:

> "we say that (L,D) reduces to (L',D') if there is a polynomial time computable function f such that x in L if and only if f(x) in L' and, in addition, for every input y, the probability of generating y by picking x at random according to D and then computing f(x) is at most poly(|x|) larger than the probability of sampling y at random from D'."

**The difference from worst case, in the sources' terms.** Worst-case
tractability is a statement about every input; average-case tractability is a
statement about the *probability mass* of bad inputs. Bogdanov-Trevisan:

> "All the definitions of average-case tractability have a characteristic in common: than an algorithm A is efficient for (L,D) if a certain set of 'bad' inputs has low probability under D."

The quantifier order is the invariant: worst case is `exists` an input (over
the complement of the good set); average case is `forall` algorithms,
`forall` samplable `D`, the bad set has non-negligible `D`-mass. A single hard
instance witnesses worst-case hardness; it says nothing about average-case,
because a hard set of measure zero is invisible to `D`.

### 3. The Pessiland obstruction and the reduction barrier

Bogdanov-Trevisan, Section 1.2.4 ("Worst-Case versus Average Case within NP"),
opened:

> "The existence of one-way permutations implies the existence of one-way functions, which implies the existence of hard-on-average distributional problems in (NP, PSamp) which implies that P is different from NP. We do not know how to prove the inverse of any of those implications, even though we believe that all the statements are true, and so they all imply each other vacously."

And on the reduction barrier:

> "Feigenbaum and Fortnow [FF93] show that (under standard assumptions) such a result cannot be proved via a non-adaptive random self-reduction ... Bogdanov and Trevisan [BT06] show that the same impossibility result holds even if R is allowed to make arbitrary non-adaptive queries, provided that R works for arbitrary oracles. It remains possible that a worst-case-to-average-case reduction in NP exists which makes adaptive access to the oracle, or that uses the code of the algorithm A (and, hence, does not work for arbitrary oracles)."

So the field's answer to "why doesn't hard-on-average give a OWF" is not a
proof that it can't - it is: the implication is unproven, and the natural
reduction routes are ruled out by a barrier, leaving adaptive or code-using
reductions as the only unblocked shapes.

### 4. Liu-Pass 2020 - the Kt invariant

Y. Liu, R. Pass, "On One-way Functions and Kolmogorov Complexity," FOCS 2020;
Cryptology ePrint Archive 2020/423, opened:

> "For every polynomial t(n) >= (1+epsilon)n, epsilon > 0, the following are equivalent: - One-way functions exists (which in turn is equivalent to the existence of secure private-key encryption schemes, digital signatures, pseudorandom generators, pseudorandom functions, commitment schemes, and more); - t-time bounded Kolmogorov Complexity, K^t, is mildly hard-on-average (i.e., there exists a polynomial p(n) > 0 such that no PPT algorithm can compute K^t, for more than a 1 - 1/p(n) fraction of n-bit strings)."

This is the known invariant of the OWF class: OWF is *equivalent* to mild
average-case hardness of one fixed function, `K^t`, over the uniform
distribution. It is a statement about the program space, internal to the
statement - not a statement about an arbitrary NP language.

### 5. Hirahara-Nanashima 2026 - the sharp Pessiland characterization

S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026
(ACM Symposium on Theory of Computing), DOI 10.1145/3798129.3800755; the record's
read is ECCC TR26-052 Revision 1, 23 June 2026. Abstract, as returned by the
search result from the ACM Digital Library:

> "the first 'sharp' characterization of Pessiland: (i) NP is hard on average if and only if the minimum description length of programs in agnostic learning is hard to approximate on average with an approximation factor l/polylog(l), where l is a new complexity measure of a distribution called advice complexity of sampling; and (ii) a one-way function does not exist if and only if the minimum description length of programs in agnostic learning is easy to approximate on average with an approximation factor O(l)."

This is the sharpest current statement of the gap. The *same* meta-complexity
quantity (the minimum description length of programs in agnostic learning)
carries both sides, read at two approximation factors:

- NP hard on average  <=> hard at factor `l/polylog(l)`  (the smaller factor: a stronger demand),
- no OWF              <=> easy at factor `O(l)`          (the larger factor: a weaker demand).

Pessiland is exactly a world that is hard at `l/polylog(l)` and easy at
`O(l)`: the multiplicative gap between the factors is the entire distance
between "hard on average" and "has a OWF". Closing the gap would rule out
Pessiland. It is open.

### 6. Textbook / tertiary accounts (read, labelled)

- Wikipedia, "Average-case complexity" (opened): definitional statements for
  `AvgP`, `distNP`, `sampNP`, and the domination condition; it reports
  Ben-David et al.: "cryptographic one-way functions can exist only if there
  are distNP problems over the uniform distribution that are hard on average
  for decision algorithms." Also reports the worst-case/average-case
  equivalence for complete problems in EXP and PSPACE, and the Feigenbaum-
  Fortnow / Bogdanov-Trevisan negative results for NP. Tertiary; used only for
  definitions already corroborated by the survey.
- F. P. Zeng, "Impagliazzo's Five Worlds, or The Computational (Im)Possibilities
  of The World That We Live In," blog, August 2022 (opened): exposition of the
  five worlds and of Levin's "all problems we encounter are generated by
  something like a polytime Turing machine" argument for restricting to
  samplable distributions. Secondary exposition; labelled.

---

## TRIANGULATE

**Figures' verdict (first).** The Tether governs the *reading*, not the math:
the worst-case and average-case residuals are the same vector read two ways
(Fig 1 :19-22, :28); agreement between world-frames on shared evidence is not
a verdict (Fig 2 :31-32, :40); from inside a frame, depth and absence look the
same (Fig 6 :27); a failed search is never a proof of absence, and the
all-distribution quantifier is underivable from a one-distribution record
(Fig 8 :39-43). Nothing in the figures selects a world.

**Corroborates.**
- Fig 1 :19/:22 (per-slot, never aggregate) matches Levin's definition: average
  hardness is a statement about the `D`-mass of the bad set, not about the
  existence of one bad instance. The quantifier order is the invariant.
- Fig 1 :20 ("some slot carries positive mass ... a legal state") matches
  Impagliazzo's Heuristica: worst-case hard, average-easy is a consistent
  world, not a contradiction. The Tether says the mixed state is legal *before*
  the world says it.
- Fig 2 :31-32 (independence) matches the fact that the proven tower
  `OWF => avg-hard => P != NP` is one evidence pool read three times, and each
  converse is open.
- Fig 6 :27 (depth vs absence) matches the banked Pessiland row: "the record's
  banked evidence is CONSISTENT with Pessiland AND equally consistent with
  Minicrypt and Cryptomania holding un-found objects" (`watson_world_pessiland.md`,
  the status row).
- Fig 8 :39 (no proof of absence from a failed search) matches
  Bogdanov-Trevisan's own stance: the implications are believed but unproven,
  and the negative results are about *techniques*, not about the world.

**Silent.** The figures say nothing about the truth value of
`DistNP subset AvgP`, about OWF existence, or about which world is actual.
They are silent on the ground by construction (the ground is not in the
library). Also silent: the exact approximation-factor thresholds of
Hirahara-Nanashima - no figure names `l/polylog(l)` or `O(l)`.

**Conflicts / strain (a conflict re-censuses).**
1. The word "partition" strains: the five worlds are a case analysis, not a
   proved partition. Impagliazzo's paper itself calls them "five possible
   worlds"; the opened exposition notes "Weirdland" scenarios. *Re-census:*
   read them as a decision tree over the standard definitions, not a partition.
2. "Average-case easy" has multiple inequivalent formalizations (errorless vs
   error-prone; heuristic vs average polynomial time). Bogdanov-Trevisan devote
   Chapter 2 to this. *Re-census:* the results quoted here are stated for
   Levin's average-polynomial-time definition, and the completeness/reduction
   theory is independent of which tractability notion is used (their own
   statement).
3. Worst-case and average-case are *equivalent* in EXP and PSPACE
   (Bogdanov-Trevisan, Section 1.2.3) but the equivalence is *not known* in NP
   - and this is the whole Pessiland question. *Re-census:* the EXP/PSPACE
   equivalence is not evidence for NP; the domains have different
   self-reducibility structure, and the survey says the reductions used there
   are exactly the ones FF93/BT06 rule out for NP.
4. Impagliazzo's Pessiland text says the no-OWF half is "any process f(x) that
   is easy to compute is also easy to invert"; OWF definitions in the modern
   literature require inversion with *any* preimage (search) on a *random*
   input. These agree once read carefully (the modern definition quantifies
   over ppt adversaries and the uniform input distribution), but the older
   phrasing is informal. *Re-census:* use the modern definition as the formal
   one, the 1995 text as the intuition.

No surviving conflict with the figures. The figure verdict and the world
search agree on the shape and disagree on nothing read.

---

## THE LEGO LIST

Narrowed to the smallest pieces, each tagged HELD / OWED (mint named) /
UNREACHABLE (reading named) / GAP.

### HELD (proven or established; each is a solid piece)

1. **The definitional split.** Distributional problem `(L,D)`; `AvgP`;
   `DistNP`; `sampNP`; the domination condition on reductions. (Levin 1986;
   Bogdanov-Trevisan 2006, Ch. 1-2; Wikipedia for the restatement.)
2. **Worst-case hardness is the existential, average-case is the measure.**
   One hard instance witnesses worst case; average case requires the bad set
   to have non-negligible `D`-mass. (Bogdanov-Trevisan: "a certain set of 'bad'
   inputs has low probability under D".)
3. **The tower.** `OWF => DistNP not in AvgP => P != NP` (as a chain of
   implications, each proven). (Impagliazzo 1995; Bogdanov-Trevisan 2006.)
   Stated as implications, never as a claim about which holds.
4. **The reduction barrier.** No non-adaptive worst-case-to-average-case
   reduction for NP unless the polynomial hierarchy collapses / NP/poly =
   coNP/poly (Feigenbaum-Fortnow 1993; Bogdanov-Trevisan 2006, SIAM J. Comput.
   36(4)). No OWF from NP-completeness via non-adaptive reductions unless
   AM = coAM (Akavia-Goldreich-Goldwasser-Micali 2006, as reported by the
   survey).
5. **Pessiland is consistent with the record's instruments.** Banked:
   "HARD HALF ... CONFIRMED AT THE BAND ONLY"; "NO-OWF HALF ... UNMEASURED";
   "THE TRAPDOOR HUNT'S CONSTRAINT ON THE WORLD ... NON-DISCRIMINATING"
   (`watson_world_pessiland.md`).
6. **The K^t invariant.** OWF exists <=> `K^t` is mildly hard-on-average for
   every polynomial `t(n) >= (1+epsilon)n`. (Liu-Pass 2020.)
7. **The sharp Pessiland characterization.** NP hard on average <=> MDL of
   agnostic-learning programs hard at `l/polylog(l)`; no OWF <=> easy at
   `O(l)`. (Hirahara-Nanashima, STOC 2026 / ECCC TR26-052 rev.1.)
8. **Tether: per-object readings.** The residual is indexed by slot, never
   aggregated (Fig 1 :19, :22, :28); from inside, depth and absence look the
   same (Fig 6 :27); a failed search is not absence (Fig 8 :39).

### OWED (the mint is named - what would settle each)

1. **`DistNP not in AvgP => OWF`** - i.e. Pessiland is ruled out. The mint
   named: close the `l/polylog(l)` vs `O(l)` gap (Hirahara-Nanashima), or prove
   `pK^t` NP-hard at polynomial `t` (Lu-Santhanam, ICALP 2024, as banked in the
   record), or exhibit a worst-case-to-average-case reduction that is adaptive
   or uses the algorithm's code (the only unblocked shapes left by
   Bogdanov-Trevisan). This is the smallest live piece.
2. **`P != NP => hard on average`** - i.e. Heuristica is ruled out. The mint
   named: the same non-adaptive barrier blocks the natural route; a
   non-relativizing distributional reduction or a proof none exists.
3. **A OWF-existence instrument for the record.** Fig 3 :27: "A link with no
   instrument is not a link that works. It is a link nobody has looked at."
   Minted as a named gap in `watson_world_pessiland.md`.
4. **An exact identity for the approximation factor.** The Hirahara-Nanashima
   gap is a multiplicative interval; its endpoints are not known to coincide
   with any named class boundary. Owed: a proof that the interval is empty,
   or a construction separating its ends.

### UNREACHABLE (under which reading)

1. **Which world is actual**, under any relativizing reading (oracles go both
   ways; Baker-Gill-Solovay 1975, as reported by the survey) and under any
   finite-band census reading (a finite-band measurement cannot decide an
   all-N question).
2. **The all-distributions quantifier from a one-distribution record.**
   Underivable in principle, not merely unreachable at budget (Fig 8 :40-43;
   `watson_world_heuristica.md`'s scope line: "Heuristica quantifies over all
   samplable distributions; the corridor's population is ONE distribution").
3. **A world verdict from the trapdoor hunt's absence rows.** From inside the
   frame, Pessiland's genuine absence and Minicrypt's un-found object look
   the same (Fig 6 :27); the absence never proves either.

### GAP

1. **No figure line names OWF, average-case hardness or polynomial time
   directly.** The bridge from "per object slot" to "per distribution" to
   "inversion of a map" is the reader's inference, banked as a gap (also gap 1
   of `owf_watson_loop.md`). Named, not filled.
2. **No known theorem turns a hard-on-average NP problem into a OWF.** This
   is not a gap in the record; it is a gap in the field, and it is exactly
   Pessiland's existence. Named, with the mints above.
3. **No figure line prices the hand-off from a per-distribution status row to
   an all-distribution world reading** (`watson_world_heuristica.md`, final
   named gap). The boundary is record-side convention.

---

## VERDICT

From the figures first, then the world.

**1. The average-case definition and its difference from worst case.**
A distributional problem is a pair `(L,D)`. An algorithm is efficient on
average (Levin) if for some constant `c`, the probability over inputs of length
`n` that it takes more than `T` steps is at most `poly(n)/T^c` - a smooth
trade-off between how long it runs and how rare the slow inputs are. `AvgP` is
the class of such problems; `DistNP` is `L` in NP with `D` computable (or
samplable). The difference from worst case is the **quantifier over the input
and the weighting**: worst-case hardness is "some input defeats every
algorithm"; average-case hardness is "for every algorithm, the inputs that
defeat it carry non-negligible `D`-mass". A hard set of measure zero is
invisible to `D`. The Tether states the same thing structurally: the residual
is per slot, and the aggregate is a different reading (Fig 1 :19, :22, :28).

**2. Why hard-on-average does not give a OWF (the Pessiland obstruction).**
A OWF needs a *fixed, efficiently computable map* `f` whose inversion is hard
on the *image distribution* `f(x)`, `x` uniform, against *every* efficient
algorithm, with the solution efficiently checkable (`f(x') = y`). Hard-on-
average NP gives only that *some* distributional problem `(L,D)` defeats every
efficient algorithm - and `D` is an arbitrary samplable distribution with no
tie to a map whose preimages are the witnesses. Impagliazzo's argument is the
intuition: the generator `G(r) = instance` is itself efficiently computable; if
no OWF exists, `G` is invertible, so the random bits (the "how it was made")
are recoverable, and hard instances cannot be turned into hidden keys. There is
no way to generate hard *solved* instances. Formally, the missing step is a
reduction from average-case hardness of `(L,D)` to inversion of some efficient
`f`; the survey states it as "we do not know how to prove the inverse of any of
those implications", and the non-adaptive reduction routes are barred
(Feigenbaum-Fortnow 1993; Bogdanov-Trevisan 2006). **This is the Pessiland
obstruction: hardness can be present and still not be invertible-to-a-key.**

**3. The extra structure a OWF needs.** Beyond hard-on-average NP, a OWF
needs (a) a *search* task whose relation is total on the range and efficiently
verifiable - the witness is a preimage, and success is checkable; (b) the
distribution over instances to be *self-generated*, the image of `f`, not an
arbitrary `D`; (c) the hard object to be *one fixed function* hard for all
algorithms, not an existential pair `(L,D)`; (d) only *mild* hardness, which
suffices because it can be amplified. Liu-Pass make (c)-(d) exact: OWF exists
iff `K^t` is mildly hard-on-average - a single universal function of the
program space, under the uniform distribution.

**4. The known invariant of the OWF class the average-case class lacks.**
Two are established, and they are the same shape read two ways:
- **Liu-Pass:** OWF <=> mild average-case hardness of `K^t` (a *fixed,
  distribution-independent* function). The hard-on-average class `DistNP` has
  no such fixed universal function: its hardness is carried by an arbitrary
  `(L,D)` and accessed only through reductions.
- **Hirahara-Nanashima:** the *same* MDL quantity separates the two at two
  approximation factors - NP-hard-on-average is hardness at `l/polylog(l)`,
  no-OWF is easiness at `O(l)`. Pessiland is the open multiplicative gap
  between them. That gap *is* the invariant: it is the extra factor of
  `polylog(l)` that a OWF has and mere average-case hardness does not.
The invariant is therefore not a new complexity class but a **factor**: OWF
requires hardness that survives the larger approximation allowance `O(l)`,
where average-case NP only forces `l/polylog(l)`.

**5. Where the Tether places the difference.** Fig 1 governs it: "hard for a
distribution" vs "hard for the worst case" is the aggregate reading vs the
per-slot reading of the same residual (`Fig 1 :19`, `:20`, `:22`, `:28`).
Worst case is the live slot; average case is the mass-weighted sum. The figure
says the mixed state is legal (`:20`) and that aggregating erases the signal
(`:22`). Fig 2 adds that the distribution is a frame and the instance-level
fact is the ground that does not update (`:29-30`, `:33`); Fig 6 :27 says the
Pessiland/Minicrypt difference is invisible from inside; Fig 8 :47 says
independence is one quantity read twice - the two hardness notions share their
evidence and differ in the reading.

**Cost if wrong.** The deductive tower is robust (its edges are proven), so
the cost is concentrated in the world-specific consequences. If Pessiland is
ruled out (the `l`-gap closed), the "hardness need not be invertible" reading
is superseded and the crypto landscape shifts up; if `OWF => PKC` is proven,
Minicrypt collapses into Cryptomania. The record's band rows would be
re-graded, not destroyed.

**Undoable.** Yes. The record is additive: a refutation "adds a term that
refuses; it removes nothing" (Fig 6 :42-43). Every row here is band-scoped and
re-readable.

**Reversed by.** (i) An OWF-existence instrument that reads existence rather
than shape; (ii) a closed `l/polylog(l)` vs `O(l)` gap (rules out Pessiland);
(iii) a proof that `pK^t` is NP-hard at polynomial `t` (rules out Pessiland);
(iv) an adaptive or code-using worst-case-to-average-case reduction (the
unblocked shapes); (v) a proof that the MDL factor interval is empty. It is
*not* reversed by an oracle separation read as a verdict, nor by any finite-band
census.

**No-claim check.** No P=NP or P!=NP claim is made. No OWF-exists or
OWF-does-not-exist claim is made. No Pessiland-holds or Pessiland-is-ruled-out
claim is made. No lower bound against any circuit class is attempted. The
world-conditions are reported as definitions; the implications as proven edges;
the converses as open. P VS NP: OPEN.

---

## SOURCES

Read during this loop (only these are cited; nothing is cited unread):

**Tether / record (primary).**
- `watson/FIGURES_TEXT.md` - the figures as text (Fig 1, 2, 5, 6, 8, 12, 13
  quoted at the governing lines; searched for ground, independence,
  distribution, average, residual, settle).
- `watson_world_pessiland.md` - the Pessiland world-loop row (status table,
  Tether census, verdict).
- `watson_world_heuristica.md` - the Heuristica world-loop row (scope line,
  all-distribution quantifier, status row).
- `PvNP-Lean/papers/worlds/sec_worlds.tex` - the local worlds record
  (read-grade; selects no world).
- `PvNP-Lean/papers/loop_five_worlds.md` - the prior five-worlds loop.
- `PvNP-Lean/papers/owf_watson_loop.md` - the prior OWF-shape loop (gap 1: the
  figures never name OWF).

**World search (secondary; opened this run).**
- R. Impagliazzo, "A Personal View of Average-Case Complexity," Proc. 10th
  IEEE Conf. on Structure in Complexity Theory, 1995, pp. 134-147. (Text
  excerpt read; the PDF was not retrievable by the fetch tool.)
- A. Bogdanov, L. Trevisan, "Average-Case Complexity," Foundations and Trends
  in Theoretical Computer Science 2(1):1-106, 2006 (rev. 2021), arXiv:cs/0606037
  - the HTML full text opened (definitions, Section 1.1.6, 1.2.4, 7).
- Y. Liu, R. Pass, "On One-way Functions and Kolmogorov Complexity," FOCS
  2020; Cryptology ePrint Archive 2020/423 - abstract opened.
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC
  2026, DOI 10.1145/3798129.3800755 (ECCC TR26-052 rev.1) - abstract read.
- Wikipedia, "Average-case complexity" - opened; definitions and the reported
  Ben-David et al., Feigenbaum-Fortnow and Bogdanov-Trevisan statements.
- F. P. Zeng, "Impagliazzo's Five Worlds, or The Computational
  (Im)Possibilities of The World That We Live In," blog, August 2022 - opened;
  secondary exposition.

**Named but not opened (not cited for any claim).** L. Levin, "Average Case
Complete Problems," SIAM J. Comput. 15(1), 1986; Feigenbaum-Fortnow, SIAM J.
Comput. 22(5), 1993; Baker-Gill-Solovay, SIAM J. Comput. 4, 1975; Lu-Santhanam,
ICALP 2024 (cited only as the record's banked row).
