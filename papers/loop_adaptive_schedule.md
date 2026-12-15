# LOOP - ONE ADAPTIVE, CODE-AWARE SCHEDULE AT sigma = ell/polylog ell

*Mode: grounded (Tether primary, world secondary). Lane: transfer only. Read-only
pass: no record edits, no commits, no builds, no lower bound attempted. One output
file, this one. Every reading is per object; nothing is averaged.*

---

## QUESTION

The adaptive-reductions room (`loop_adaptive_reductions.md`, Run 1472) left O1 and
O2 owed: one concrete adaptive code-aware reduction at `sigma = ell/polylog ell`
in the GapLearn setting, and the definition of adaptive honesty that its evasion
clause needs. O2 is answered below by a definition; O1 is worked as a construction
and ends in a refusal and a named obstruction.

Precisely: *what is the one concrete adaptive, code-aware query schedule at
`sigma = ell/polylog ell`, and does it evade (a) HN26 Theorem 1.12, (b) Bogdanov-
Trevisan's nonadaptive barrier, (c) HMX10's `O(1)`-round adaptive barrier - or
where does any such schedule hit the coAM cap?*

Why `sigma = ell/polylog ell` is the point to test: HN26 prove NP-hardness of
GapLearn at `sigma = ell^{1-o(1)}` by *nonadaptive* many-one reductions
(W1 :174-179), and the coAM cap of Theorem 1.12 holds at `sigma = C·ell`
(W1 :403-406). Because the No class `{h : |h| <= sigma·s}` shrinks as `sigma`
grows, a reduction to `GapLearn_sigma` is also a reduction to `GapLearn_{sigma'}`
for every `sigma' <= sigma`. So `sigma = ell/polylog ell` sits strictly inside the
open window `(ell^{1-o(1)}, C·ell)`, and it is the *largest* window point at which
NP-hardness is already in hand by that monotonicity. It is therefore the only
point in the window where a schedule can be checked against a known ground: if a
schedule at `ell/polylog ell` were certified, the certificate cannot be the coAM
argument (coAM there plus the known hardness would put NP in coAM), so it would
have to be a *new* certification - which is exactly what would then be pushed to
`sigma = C·ell`, where HN26 Theorem 1.5 says a hardness proof would rule out
Pessiland (W1 :203-232). A reading, not a property of the chain (Fig 3 :18).

---

## DOMAIN CENSUS

**R, described first, frame second** (Fig 8 :53; Fig 9 :21-22 "R, described /
arity · symmetry · scale"):

**R = the survival of the coAM cap, as a function of the query schedule, at
`sigma = ell/polylog ell`** - equivalently, whether the evasion clause of an
adaptive reduction can be stated, built and certified.

- **arity.** Not binary. The places are: the reduction `R`; the oracle `O` (a
  GapLearn solver); the auxiliary index `z`; the query tuple `(1^n, 1^s, E)` with
  `n` the sample length, `s` the hypothesis-size parameter, `E` the sampler; the
  leaf size `ell`; the factor `sigma`; the round index `j`; the path `pi` of
  oracle answers. A statement about one place is not a statement about another
  (Fig 2 :31). Indexed per query slot, never aggregated (Fig 1 :19 "The residual
  is indexed by object slot, not aggregated."; :22 "Aggregating across slots is
  how a live signal disappears into an average.").
- **symmetry.** ORDERED. An adaptive reduction is a sequence: the `j`-th query is
  a function of the first `j-1` answers, so permuting rounds changes the object.
  This is the ordered bond, not the symmetric one (Fig 12 :72-74: under a
  symmetric bond `k` operands have `k!` spellings and one term; under an ordered
  bond different orders are different terms). The nonadaptive barrier reads the
  reduction as its query *set* - the order is exactly the coordinate it drops,
  and the random-permutation trick is how it drops it (W1 :2860-2862).
- **scale.** Four scales, not averaged: the instance scale `(n, z)`; the
  hypothesis-size scale `s` (and the No-class scale `sigma·s`); the leaf-size
  scale `ell` (with `sigma = ell/polylog ell`); the round scale `T` (and the path
  count `P = prod_j |A_j|`, `A_j` the `j`-th answer alphabet). The barrier's
  absorption compares the first two to the third; the adaptivity question lives
  entirely in the fourth.

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| the reduction | `R`, its random tape, its schedule | oracle queries (actions) | the answers it receives |
| GapLearn oracle | `O`; `E`; `h` of length `<= sigma s` | hypothesis bits `|h|` | the error `Pr[h(x) != b]` |
| the sampler | advice function `alpha`, random string `r` | advice bits `ell` | `U(alpha(r), r, n+1)` |
| the AM protocol | Arthur (verifier), Merlin (prover) | message bits | `|f_z^{-1}(y)|` (the true sizes) |
| the factor | `sigma = C·ell` vs `ell/polylog ell` | the No-class bound `sigma·s` | Theorem 1.12's hypothesis |

**Partition or union?** A UNION of overlapping conditions, read separately
(Fig 9 :57 "a case in two conditions is not a harder case of either. It stops
being a mixture and becomes a specific compound."): (i) the honesty of the
schedule, (ii) the round/path structure, (iii) the barrier's applicability clause
(nonadaptive? `sigma`? rounds?), (iv) the witness absorption, (v) the steering
hole. Each is decided on its own.

**Order by dependency.** Definitions (adaptive reduction, honesty, envelope) ->
the schedule -> barrier applicability -> the absorption -> the steering. Upstream
first (Fig 3: a step whose input never arrives cannot be diagnosed).

---

## TETHER

Quoted verbatim from `watson/FIGURES_TEXT.md` as `Fig N :line`, before the world
was consulted, then strain-tested against this question.

### Fig 6 - Closure and Reachability (the import and its price)

> Fig 6 :21 - "MINT composes inside the closure and can never add an atom."
> Fig 6 :22 - "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :24 - "Import from a live peer is debited against that frame’s independence. A wrong atom costs more than starting from primitives."

*Strain-test.* The adaptive schedule is an import (a technique from learning
theory: W1 :410-414 names boosting). :24 is the price clause and it is the one
this loop enforces: if the adaptivity is not load-bearing, the atom is wrong and
the import costs more than it returns. That is a testable property of a proposed
schedule, and it becomes the flattening lemma below.

> Fig 6 :32 - "An instrument is not built from a description. It is improved from a worse instrument already returning something."

*Strain-test.* The returning instrument is the nonadaptive reduction at
`ell^{1-o(1)}` (W1 :174-179) - it returns a hardness proof. The schedule must be
an improvement of *that* instrument, i.e. it must return a hardness proof at a
`sigma` where the old one cannot, which is above `ell^{1-o(1)}`. At
`ell/polylog ell` the old instrument already returns the answer, so a schedule
there can only return a *certificate*, not a new hardness.

> Fig 6 :40 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
> Fig 6 :50 - "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."
> Fig 6 :53 - "And it inherits Figure 8’s condition directly: searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."

*Strain-test.* This is the load-bearing line for the schedule. More rounds buy
more search only if the rounds are independent. If round `j`'s answer is a
deterministic function of the answers the schedule would have got anyway (as in a
size ladder over a fixed sampler), the rounds are "one searcher wearing many
names" and the adaptivity is spelling. Independence of rounds is the parameter,
not a caveat - so a schedule must be tested for it, not assumed to have it.

### Fig 12 - The Bond (two currencies, which do not add)

> Fig 12 :125 - "A composition costs in two currencies, and they do not add."
> Fig 12 :126 - "Bits price the description. Actions price finding out whether it holds."

*Strain-test.* This is the sharpest line in the loop. Adaptivity is a change of
which queries are *asked* - an action-currency object. The coAM absorption is a
debt in the description currency (the length of Merlin's witness). Two
currencies that do not add means no rearrangement of actions can retire a
description debt. This is the shape of the obstruction derived below, and it
predicts the obstruction is schedule-invariant before any arithmetic is done.

### Fig 10 - The Ground Maintainer (what the verifier may not be)

> Fig 10 :42 - "A verifier that can reconstruct the claim cannot verify it."
> Fig 10 :43 - "Soundness requires the checker to be unable to produce what it is checking. Never a player, never a proxy, never the author of a verdict or an atom. It transmits verdicts and issues none."
> Fig 10 :50 - "Looking inside the frame it grades is how the seat stops being outside."
> Fig 10 :52 - "Bring a characterised residual, never the source."

*Strain-test.* The code-aware coordinate is exactly the one that tempts the
verifier inside. If the AM protocol's Arthur is handed the code of the learner or
the inverter, he can reconstruct the answers, and by :42-43 that is not a
strengthening but a loss of soundness. Code-awareness is therefore admissible on
the *reduction's* side and inadmissible on the *verifier's* side, and the two must
be kept apart. :52 is the discipline: the reduction brings a characterised
residual (a query tuple), never the source (the oracle's code) into the protocol.

### Fig 9 - Leave, Arrive, Search

> Fig 9 :39 - "cheap because the new atom shrank the space"
> Fig 9 :40 - "a wrong cut removes the answer and speeds up"
> Fig 9 :41 - "so keep every cut ranked and reversible"
> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain-test.* The cuts (adaptive vs nonadaptive; poly envelope vs superpoly;
`O(1)` rounds vs `omega(1)`) stay ranked and reversible. A barrier theorem is a
filter on the budget (:60); it is not a verdict that the reduction exists or that
it does not. "No schedule found" is a search that found nothing (:44).

### Fig 5 - The Mint Pipeline (the guards)

> Fig 5 :19 - "the three guards, all of which must pass"
> Fig 5 :25 - "it is not already in the library"
> Fig 5 :33 - "The three guards are a product, not a checklist."
> Fig 5 :42 - "The acceptance test is a bargain, not a threshold."
> Fig 5 :43 - "A new term is worth having when stating it, plus what remains unexplained after it, costs less than what was unexplained before."

*Strain-test.* Support: the schedule is realisable. Reach: it composes from the corridor's terms (GapLearn, reduction, rounds). Novelty (:25): a schedule whose envelope is polynomial is *already in the library* as a nonadaptive reduction - so it does not mint. That is the flattening test in the figures' own language, and it is why CAND-1 below is refused.

### Fig 2 and Fig 14 - independence and coordinate mismatch

> Fig 2 :40 - "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
> Fig 14 :160 - "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."
> Fig 14 :164 - "And the barrier is a coordinate mismatch: the universal reader’s design excludes the target’s coordinates (its pretext, its subtext), not merely its information."

*Strain-test.* The barrier excludes a class by *coordinate* (nonadaptive, black-
box, `sigma = C·ell`), so "adaptive" is a genuine coordinate change and not an
information increase (:164). But a coordinate change is not a certificate: the
schedule's correctness is one evidence pool with whatever argues it, and the
ground (a proof) is the only closer (:160). Two barriers agreeing that adaptivity
is "not excluded" is one evidence pool, not a proof that it helps.

### Where the Tether is silent

No figure line names GapLearn, coAM, AM, a reduction, a round, a witness
absorption, or a polylog factor. The figures govern the *shape* (an import priced
by load-bearingness; two currencies that do not add; the verifier kept outside the
frame it grades; cuts kept reversible) and the *price*. Which schedule survives is
a gap for Isaiah; the world corroborates, it never decides.

---

## WORLD

Secondary, five accesses (two web searches, three fetches; the two PDF fetches
returned nothing usable and are counted as spent). Each read source is opened;
anything not opened is attributed only as a read source reports it.

**W1. S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC
2026, ECCC TR26-052 rev.1.** Local fetched text
(`banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`). Read this
session: :140-259 (GapLearn and its theorems), :380-529 (section 1.3 and the
technical overview), :2618-2697 (section 6.3, the AGGM/ABX protocol), :2826-3065
(section 6.4, Theorem 1.12 and its proof).

> Definition 1.2 (:152-169): "(Yes Cases) There exists a linear-time program h of length s such that Pr[h(x)=b] >= 1-eps. (No Cases) For all programs h of length at most sigma·s, Pr[h(x)=b] <= 1/2 + gamma/2."

> Theorem 1.12 (:403-406): "Suppose there is a randomized polynomial-time parametric-honest nonadaptive reduction from a paddable language L to Gap^{eps,gamma}_sigma Learn[ell] for sigma(ell) := C·ell. Then L in coAM."

> :407-408: "Here, a parametric-honest reduction is a reduction that produces a size parameter at least n^{Omega(1)} on inputs of length n."

> :410-414: "However, in the computational learning theory literature, adaptive reductions have been successfully employed in the context of boosting algorithms (e.g., [Sch90; Fel10; KK09; FS12]), and such techniques have been utilized in the literature of meta-complexity [HN21; GK23]. This suggests that adaptive reductions could offer a viable path toward overcoming this barrier."

> :730-735: "It is known that any promise problem Pi that can be reduced to inverting an auxiliary-input function via a fixed-auxiliary-input nonadaptive black-box reduction is contained in coAM [AGGM06; ABX08]. Our reduction above is nonadaptive but not black-box, since it embeds the description of the inverter for the auxiliary-input function into the learning algorithm. Nevertheless, it uses the inverter in an almost black-box manner, with the only non-black-box aspect being the bound on the description size. For this description-restricted setting, we adapt the technique of [AGGM06] to obtain the coAM upper bound."

> :2842-2846 (the definition): "...a polynomial-time randomized oracle machine that satisfies the standard properties of a nonadaptive reduction and, additionally, the following: there exists a constant xi > 0 such that for every instance x of Pi, every query (1^n,1^s,E) made by R(x) satisfies n >= |x|^xi and s >= |x|^xi."

> :2860-2862 (the nonadaptivity consumption): "Let z be an instance of Pi, and let R be a parametric-honest nonadaptive reduction. Without loss of generality, by randomly permuting the queries, we may assume that the marginal distribution of each query is identical and can be sampled given z simply by executing R."

> :2904-2910: "We present an efficient and nonadaptive oracle machine A such that for every total Turing machine M and for every long enough z, if M(-,z) inverts f_z, the algorithm A^M(-,z) solves GapLearn[ell] correctly for all z' satisfying the event in Equation (23). By the union bound, with probability at least 1 - q(|z|)/p(|z|) >= 3/4, it correctly answers all queries from R(z)..."

> :3041-3053 (the absorption): "Writing h* := h^M(S_{i*}, -, z), its description size is at most |h*| <= K(w*) + K(i*) + sum_j |a_j| + O(sum_j log(t_j+1) + m) + O(|z|) <= m·ell + O(B(m + log p(|z|))) + O(|z| + |M|) <= C'·s·ell,"

> :3056-3057: "by selecting large enough lambda and then taking ell sufficiently large; here s >= lambda(|z|) by parametric honesty and the fixed machine M is absorbed into the polynomial choice of lambda. Thus, these instances are not No instances for GapLearn[ell] ... for a sufficiently large constant C depending only on c and B."

This is the corridor's own text, read at line level. Two facts are consumed
directly: (i) nonadaptivity is used to make the marginal query distribution
answer-independent and hence samplable by the verifier (:2860-2862), and to make
`A` answer each query independently with a union bound (:2904-2910); (ii) the
absorption `m·ell <= C'·s·ell` is what converts a correct answer into "not a No
instance", and it needs `sigma·s >= C'·s·ell`, i.e. `sigma >= C'·ell`.

**W2. T. Holenstein, R. Künzler, "A New View on Worst-Case to Average-Case
Reductions for NP Problems," arXiv:1312.2490v2 (2014).** Read: abstract, section
1, 1.1, 1.2, 2.6, 3.1 (HTML). It reports earlier results; they are attributed to
it as a report.

> :"We say a reduction is non-adaptive if the algorithm R fixes all its queries to O in the beginning (see Section 2.6 for a formal definition)."
> Main result of [BT06b], informal: "If there exists a non-adaptive worst-case to average-case reduction from an NP-complete problem to a problem in distNP, then NP ⊆ coNP/poly."
> :"It is an important open question if the same or a similar result can be proved for adaptive reductions."
> :"Haitner et al. [HMX10] show that if constant-round statistically hiding commitment can be based on an NP-complete problem via O(1)-adaptive reductions (i.e. the reduction makes a constant number of query rounds), then coNP ⊆ AM, and the polynomial hierarchy collapses to the second level. In fact, they obtain the same conclusion for any cryptographic primitive that can be broken by a constant-depth collision finding oracle ... They also obtain non-trivial, but weaker consequences for poly(n)-adaptive reductions."
> :"Unlike in [FF93], [BT06b], where the reductions under consideration get black-box access to the average-case oracle, the reduction given by [GSTS07] is not black-box, i.e. it requires access to the code of an efficient average-case algorithm. Such reductions (even non-adaptive ones) are not ruled out by the results of [FF93], [BT06b]."
> :"Mahmoody and Xiao [MX10] show that if one-way functions can be based on NP-hardness via a randomized, possibly adaptive reduction, then SAT is checkable."
> Definition 2.11 + remark: a non-adaptive delta-worst-to-average reduction ... "We may assume that the queries y1,...,yk are identically (but not necessarily independently) distributed. If this is not the case for the original reduction R, we can easily obtain a reduction R' that satisfies this property: R' obtains the queries of R and outputs a random permutation of them."

**Named and NOT opened this session** (content cited only as W1/W2 report it):
AGGM06, ABX08, FF93, BT06b (SIAM J. Comput. 36(4), 2006), HMX10 (CCC 2010),
GSTS07, GTS07, MX10, HN21, GK23, MZ26, Hirahara FOCS 2018. The two PDF fetches
(BT06's SICOMP copy and the HK survey PDF) returned no extractable text.

### What the world says, coordinate by coordinate

1. **Nonadaptive is capped.** BT06b: nonadaptive w2a from NP-complete to distNP
   implies `NP ⊆ coNP/poly` (W2). AGGM: nonadaptive black-box to inverting an
   auxiliary-input OWF implies coAM (W2, W1 :395-399). HN26 Theorem 1.12: the
   same at GapLearn with parametric honesty and `sigma = C·ell` (W1).
2. **`O(1)`-round adaptive is capped.** HMX10: `O(1)`-round adaptive implies
   `coNP ⊆ AM` (W2). And there are "weaker consequences for poly(n)-adaptive
   reductions" (W2) - *unread here*, and the first thing that could still cap the
   candidate below.
3. **The fully adaptive case is open.** "It is an important open question ..."
   (W2). No barrier is read for `omega(1)`-round fully adaptive reductions.
4. **Code access is not the black-box class.** GSTS07's reduction reads the
   average-case algorithm's code, and "even non-adaptive ones are not ruled out
   by [FF93, BT06b]" (W2). But HN26's own reduction is non-black-box only up to
   the description-size bound, and it still re-enters coAM (W1 :730-735). So code
   access with a *bounded* description does not evade; only an unbounded one is
   outside the argument, and nothing read constructs that.
5. **Adaptivity has a positive face too.** MX10: a randomized possibly adaptive
   reduction from NP-hardness to OWFs would make SAT checkable (W2) - a
   consequence, not a barrier.
6. **`sigma = ell/polylog ell`.** No source read discusses that exact value.
   Theorem 1.12 needs `sigma = C·ell`; Theorem 1.3 achieves `ell^{1-o(1)}`; the
   window between them is what Corollary 1.6 names as Pessiland's boundary
   (W1 :214-232).

---

## THE CONSTRUCTION

### 0. Notation

`Pi` a promise problem; `O` an oracle for `Gap^{eps,gamma}_sigma Learn[ell]`;
`R^O(x)` a randomized poly-time oracle machine on input `x` (`N = |x|`); a
**path** `pi = (a_1,...,a_k)` a sequence of oracle answers; a **round** a maximal
batch of queries issued between two consecutive answers; `T(x)` the height of the
answer tree (rounds on the longest path); `A_j` the `j`-th answer alphabet;
`P(x) = prod_{j<=T} |A_j|` the path count; `U_R(x) = { q : q is a query on some path
of R(x) }` the **envelope**.

### 1. ADAPTIVE HONESTY (the definition O2 owed)

HN26's parametric honesty (W1 :2842-2846, :407-408) is defined only for
nonadaptive reductions. The adaptive form is the same condition stated per path:

> **Definition AH.** `R^O` is an *adaptive parametric-honest reduction* from `Pi`
> to `GapLearn[ell]` if
> **(AH-1) Correctness against every correct oracle.** For every `O` that is
> correct on every promised instance, and every `x in Pi_Y u Pi_N`,
> `Pr[R^O(x) = Pi(x)] >= 2/3`.
> **(AH-2) Per-path honesty.** There is `xi > 0` such that for every `x`, every
> path `pi` of `R(x)`, and every query `(1^n, 1^s, E)` issued on `pi`:
> `n >= |x|^xi` and `s >= |x|^xi`.
> **(AH-3) Promise-validity.** For every `x` and every query on every path, `E`
> has advice complexity at most `ell` (so the query is a legal input of
> `GapLearn[ell]`), and the tuple carries the parameters it is actually queried
> at.

Three points, each a reading and not an editorial choice:

- **Per path, not on average.** AH-2 is strictly stronger than "honest with
  probability `1-o(1)` over paths". The figures index per slot and forbid the
  average (Fig 1 :19-22), and the coAM proof consumes honesty at *each* query it
  checks (W1 :3020-3023, :3056-3057: `s >= lambda(|z|)` is used for the sample
  count and for the absorption). An honesty that holds only on average leaves
  paths on which the proof's estimates fail, so the per-path form is the one with
  a consumer.
- **AH-3 is the part the nonadaptive definition leaves implicit.** It is not
  redundant: an adaptive schedule can drop `s` along a path while the *average*
  `s` stays large, and then the query is outside the promise even though the
  reduction "looks honest".
- **AH-1 is against every correct oracle, not the intended one.** For adaptive
  reductions the path is controlled by the oracle, so correctness must be robust
  to all correct oracles; otherwise a schedule can be correct only on the oracle
  it was designed against. This is the same condition BT06's definition states
  for nonadaptive reductions ("for any oracle O for which ...", W2 Def. 2.11).
- **Nonadaptive is the special case** `T = 1`, `|A_1| = 1`, `U = ` the query set,
  and then AH is HN26's definition.

### 2. THE SCHEDULE - CAND-1 (the graded ladder) and its REFUSAL

**CAND-1.** Fix `x`, `N = |x|`, the base instance `(1^n, 1^s, E)` with advice
complexity `ell`, and `sigma = ell/log^2 ell`. Let `s_j := |x|^xi · 2^{j-1}` for
`j = 1..T`, `T := ceil(log_2( sigma·s / |x|^xi ))`.

- **Query pattern.** Round `j` asks the single query `(1^n, 1^{s_j}, E_j)`, where
  `E_j` is the conditional of `E` on the region where the best hypothesis of size
  `s_{j-1}` errs.
- **Code-access point.** `E_j`'s sampler is computed *exactly* by reading the code
  of `E` and of the formula collection (the instance's own code - the weak
  sense), instead of estimating the conditional by sampling.
- **Budget.** `T` queries, one per round; `s_T <= sigma·s`; `n` fixed.
- **Answers.** `a_j in {0,1}` (Yes/No). Binary search locates the threshold
  `s*(E) = min{s' : the instance at s' is Yes}`; output `x in L` iff `s* <= s`.
- **Envelope and path count.** `|U| <= T`, `P = 2^T = poly(s)` since `T = O(log s)`.

**Why it is refused: the flattening lemma (HELD).**

> *Lemma (flattening).* If `R` is adaptive and parametric-honest (AH) and its
> envelope `U_R(x)` is polynomial-size and poly-time listable, then there is a
> parametric-honest nonadaptive reduction `R'` with the same output on every path.
>
> *Proof.* `R'` queries every element of `U_R(x)` in one round and then simulates
> `R` for every path, using the answers it holds. Every query of `R` is in `U`,
> and every `q in U` is honest because it occurs on some path where AH-2 holds;
> so `R'` is honest. Its output distribution equals `R`'s on every path, so
> AH-1 transfers. `U` is listable in polynomial time whenever `P` is polynomial
> (enumerate the answer tree, `P` leaves). `[]`

Consequences, read one at a time:

- CAND-1's adaptivity is **not load-bearing**: all `T` answered sizes could be asked at once (`s_1..s_T` are determined by `x` alone). The rounds are "one searcher wearing many names" (Fig 6 :53), and the atom is a wrong atom (Fig 6 :24). REFUSED by the novelty guard (Fig 5 :25: "it is not already in the library" - it is, as the nonadaptive query set).
- HMX10's `O(1)`-round class is *inside* the flattenable class (`O(1)` rounds with poly answers means poly path count), so the flattening lemma is consistent with HMX10 and explains why HMX10 could prove a nonadaptive-style conclusion for it.
- Therefore **genuine adaptivity requires a superpolynomial path count** `P`. That is the first precise cut, and it is forced, not chosen.

### 3. THE SCHEDULE - CAND-2 (the MWU schedule, superpoly path count)

**CAND-2.** Same `x`, `sigma = ell/log^2 ell`, `ell` the leaf size, `s` the size
parameter, `gamma = o(1)` as in Theorem 1.3 (W1 :174).

- **Query pattern.** `T := ceil(log_2(1/gamma)) = omega(1)` rounds. Round `j`
  maintains a weight `w_j` over the example space; it asks
  `(1^n, 1^{s_j}, E_j)` with `s_j := ceil(s·(1+1/T)^j)` (so `sum_j s_j <= 3s`) and
  `E_j` the `w_j`-reweighted sampler. On answer `a_j`, `w_{j+1}(e) ∝
  w_j(e)·exp(-eta·loss_j(e))` with `loss_j` the error indicator of the `j`-th
  returned hypothesis, `eta := 1/T`.
- **Code-access point.** The code of `E` (and of the monotone formula collection)
  is read to make the reweighting exact; the *strong* code-access (the learner's
  code) is deliberately NOT used - see the tension below.
- **Budget.** `T = omega(1)` queries; `s_j <= 3s <= sigma·s` for `ell >= 3 log^2 ell`; path count `P = prod_j 2^{s_j} = 2^{O(s)}`, superpolynomial in `N` when `s = omega(log N)`.
- **Output.** `x in L` iff the accumulated advantage of the combined hypothesis is `>= gamma/2`.

Barrier check, per object (never averaged):

| Barrier | Its class | CAND-1 | CAND-2 |
|---|---|---|---|
| HN26 Thm 1.12 (W1) | parametric-honest NONADAPTIVE, `sigma = C·ell` | adaptive: not in the statement; and `sigma = ell/log^2 ell != C·ell`, so the absorption fails too | same: not in the statement (`P` superpoly, `sigma < C·ell`) |
| BT06b (W2) | NONADAPTIVE w2a to distNP | flattens (Lemma) to nonadaptive -> in scope | not nonadaptive -> not in scope |
| HMX10 (W2) | `O(1)`-round adaptive | `T = O(log s) = omega(1)` rounds, but flattens anyway | `T = omega(1)` -> not the `O(1)`-round class |
| HMX10's poly-round consequences (W2) | poly-round adaptive, "weaker" | UNREAD | UNREAD - the first cap that could still bite |

So both candidates are outside the three *statements*, and CAND-2 is outside the `O(1)`-round class. That is "not excluded", not "evades": the evasion is what the next two sections price.

### 4. THE TWO OBSTRUCTIONS

**OBS-1 (currency: the absorption is schedule-invariant).** In W1 :3045-3053 the
witness is `h* = h^M(S_{i*}, -, z)` and its description is
`K(w*) + K(i*) + sum_j |a_j| + O(sum_j log(t_j+1) + m) + O(|z|)`, hence
`|h*| <= m·ell + O(B(m + log p)) + O(|z| + |M|)` with `m = Theta(s + log|z|)`.
The `m·ell` term is `m` samples times `ell` advice bits, one per sample. This sum
is a function of the *witness* and the *hypothesis size*, not of the query
schedule: whatever `R` asks, Merlin's message for one query is `m` sample-sets
with `ell` bits each. Adaptivity changes which queries are asked (an action), not
how many bits one query's witness costs (a description). The two currencies do
not add (Fig 12 :125-126), so no schedule retires the debt. Concretely: to
conclude "not a No instance" at factor `sigma` one needs
`sigma·s >= C'·s·ell`, i.e. `sigma >= C'·ell`, and at `sigma = ell/log^2 ell`
this fails by the factor `C'·log^2 ell`, independent of `T`, of the path count,
and of code access. **The coAM cap's threshold is schedule-invariant.**

One repair is visible and it is the one that fails: replace the `m` advice
strings by one advice function `alpha` (`ell` bits) plus verifier-chosen
randomness, giving `|h*| <= ell + O(m log n)`. But then the verifier must check
that the sample set is the one on which `h^M` is good, and that check needs `M` -
whose code the verifier may not hold (Fig 10 :42-43, :52). This is the same
boundary W1 :730-735 names for the nonadaptive non-black-box case: "the only
non-black-box aspect being the bound on the description size". Bounded code
access re-enters the cap; unbounded code access makes the prover's message
unbounded and the conclusion empty.

**OBS-2 (steering: the superpoly path count has no AM certificate).** For the
protocol of W1 :2904-2933, `A` checks each query it is given. On an adaptive
schedule a prover who lies at round `j` changes the queries of rounds `> j`; to
guarantee soundness the verifier must check *every* element of the envelope, or
the prover chooses a path on which its answers are consistent and cheap. Checking
all paths costs `P`, so the AM protocol extends exactly when `P` is polynomial -
and `P` polynomial is exactly the flattenable class (Section 2). **Adaptive
evasion requires superpoly `P`; AM certification requires poly `P`; no schedule
holds both.** This is the complementarity shape of Fig 14 :145-152, with the
complementarity located in `P`.

**The tension inside "adaptive AND code-aware" (a reading).** Strong code access
(the learner's code) lets the reduction compute the answer, which removes the
reason to adapt - the ladder collapses to one round. Weak code access (the
instance's code) changes nothing about the answers, so it does not reduce rounds
either. Adaptivity and code access both buy information about the oracle, by
interaction and by reading; they are two currencies for one purchase and do not
add (Fig 12 :125-126). "Adaptive code-aware" is therefore not a conjunction that
doubles power; it is one purchase paid twice unless the code access supplies
something interaction cannot.

### 5. RECURSE - the smallest pieces

**HELD**
- **H1.** AH, the adaptive parametric-honesty definition (Section 1): per-path,
  promise-valid, against every correct oracle; HN26's is the `T = 1` case.
- **H2.** The flattening lemma: poly envelope + poly path count => the schedule is
  a parametric-honest nonadaptive reduction with the same output. Genuine
  adaptivity needs superpoly path count.
- **H3.** OBS-1: the absorption `m·ell` is schedule-invariant; the coAM threshold
  is `sigma >= C'·ell` regardless of `T` and of code access.
- **H4.** OBS-2: AM certification for a schedule requires poly path count.
- **H5.** HN26 Theorem 1.12, its proof's two nonadaptivity consumptions
  (:2860-2862, :2904-2910) and the absorption (:3041-3057).
- **H6.** BT06b nonadaptive -> `NP ⊆ coNP/poly`; HMX10 `O(1)`-round -> `coNP ⊆ AM`;
  the adaptive case is open (all as reported by W2).
- **H7.** GSTS07's code-accessing reduction is not excluded by FF93/BT06b (W2);
  HN26's is code-aware only up to the description bound and is still capped
  (W1 :730-735).

**OWED**
- **O1.** One concrete schedule whose adaptivity is load-bearing (superpoly path
  count) *and* whose correctness is proven without an AM certificate. CAND-2 is
  specified, not proven; the boosting error arithmetic (W1 :410-414 names HN21,
  GK23) is not read here and not reconstructed.
- **O2.** Whether HMX10's "weaker consequences for poly(n)-adaptive reductions"
  (W2) already caps CAND-2. UNREAD.
- **O3.** A description of one query's witness shorter than `m·ell` that the
  verifier can check without holding `M` (the only visible repair to OBS-1).
- **O4.** The MK^tP-to-GapLearn bridge (G1 of the previous loop: MK^tP and
  GapLearn are isomers, no direct reduction banked).

**UNREACHABLE (reading named)**
- **U1.** A lower bound against any circuit class - route ceiling, never
  attempted here.
- **U2.** Refuting adaptivity's usefulness from Theorem 1.12: it ranges over the
  nonadaptive class and is silent on adaptive ones (Fig 8 :40-41; Fig 9 :44).
- **U3.** A coAM cap at `sigma = ell/polylog ell` *together with* the known
  NP-hardness there: that pair would give `NP ⊆ coAM` and a collapse of the
  polynomial hierarchy (the standard consequence, as W2 notes for
  `coNP ⊆ AM`). Since NP-hardness at that `sigma` is held (W1 :174 plus the
  monotonicity of the No class), the cap *cannot* hold there under the usual
  belief - so no schedule at `ell/polylog ell` can be validated by re-entering
  coAM. That is a fact about the parameter, not about P vs NP.

**GAP**
- **G1.** No figure or source read states a barrier or a construction for
  `omega(1)`-round fully adaptive reductions. The window is empty in what was
  read: this is a search that found nothing, not an absence (Fig 8 :39).
- **G2.** "Code-aware" remains a non-standard label; the read notions are
  "non-black-box" and "access to the code" (W2).

---

## VERDICT

**OWED, with two banked facts.** The adaptive-honesty definition (AH) is given
and it is the `T = 1`-generalisation of HN26's, per path. One concrete schedule
(CAND-1, the graded ladder with exact sampler-code reweighting) is written out
with its parameters and then **REFUSED** by the flattening lemma: a schedule with
polynomial envelope and polynomial path count *is* a nonadaptive reduction, so
its adaptivity is not load-bearing (Fig 6 :24, :53; Fig 5 :25). That refusal is
the narrowing this loop produced: **the only genuinely adaptive class is the one
with superpolynomial path count**, and CAND-2 (the MWU schedule, `T = omega(1)`
rounds, `P = 2^{O(s)}`) is the concrete member of it.

Against the three barriers: CAND-2 is outside Theorem 1.12 (adaptive, and
`sigma = ell/log^2 ell < C·ell` so the absorption fails), outside BT06b
(adaptive), and outside HMX10's `O(1)`-round statement (it has `omega(1)` rounds).
**That is "not excluded", not "evaded".** The evasion is blocked at two named
steps: OBS-1, the witness absorption is paid in the description currency and is
schedule-invariant (`m·ell` bits per query, so `sigma >= C'·ell` whatever the
schedule), and OBS-2, the AM certificate for a superpoly-path schedule has a
steering hole that a poly-path schedule does not have but that a poly-path
schedule does not need, because it flattens.

**What remains to prove:** a correctness argument for a load-bearing adaptive
schedule that does not pass through an AM certificate of all paths (O1) - the
only known certification route is closed by OBS-2 and the only known cap is
schedule-invariant by OBS-1. The first thing to read is HMX10's poly-round
consequences (O2), which may already cap CAND-2 and which this loop did not open.

**Cost if wrong:** if a schedule were banked as evading while OBS-1 held, the
corridor would have imported an atom that is a nonadaptive reduction wearing
rounds - overpaying by the whole import price (Fig 6 :24). **Undoable:** yes - a
reading, not a record edit. **Reversed by any one of:** a schedule whose
correctness proof avoids AM and does not flatten (O1); a read of HMX10 showing
its poly-round consequences do not reach `omega(1)` rounds or do; a
witness description of one query checkable without the oracle's code (O3).

**No P = NP or P != NP claim is made anywhere in this document. P vs NP: OPEN.**
Route ceiling: this loop attempted no lower bound against any circuit class.

---

## SOURCES

Read this loop:
- `watson/FIGURES_TEXT.md` - Figures 1, 2, 3, 5, 6, 8, 9, 10, 12, 14 (primary).
- S. Hirahara, M. Nanashima, "A Sharp Characterization of Pessiland," STOC 2026, ECCC TR26-052 rev.1 - local fetched text `banks/tr26052_fetched/TR26-052_rev1_FETCHED_2026-12-11.txt`, lines 140-259, 380-529, 2618-2697, 2826-3065.
- T. Holenstein, R. Künzler, "A New View on Worst-Case to Average-Case Reductions for NP Problems," arXiv:1312.2490v2 - abstract, sections 1, 1.1, 1.2, 2.6, 3.1, read as HTML at <https://arxiv.org/html/1312.2490v2>.
- `PvNP-Lean/papers/loop_adaptive_reductions.md` (the prior room; carried, not re-derived).

Named but NOT opened this session (content cited only as W1/W2 report it):
AGGM06 (Akavia-Goldreich-Goldwasser-Moshkovitz); ABX08; FF93 (Feigenbaum-Fortnow);
BT06b (Bogdanov-Trevisan, SIAM J. Comput. 36(4):1119-1159, 2006); HMX10
(Haitner-Mahmoody-Xiao, CCC 2010); GSTS07; GTS07; MX10 (Mahmoody-Xiao); HN21
(Hirahara-Nanashima); GK23 (Goldberg-Kabanets); MZ26 (Minzer-Zheng); Hirahara
FOCS 2018. Two PDF fetches (BT06's SICOMP copy, the HK survey PDF) returned no
extractable text.
