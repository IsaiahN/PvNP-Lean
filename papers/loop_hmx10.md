# LOOP - HMX10'S POLY(n)-ADAPTIVE CONSEQUENCES vs CAND-2

*Mode: grounded (Tether primary, world secondary). Lane: transfer only. Read-only
pass: no record edits, no commits, no builds, no lower bound attempted. One output
file, this one. Every reading is per object; nothing is averaged.*

Subagent of the adaptive-schedule room (`papers/loop_adaptive_schedule.md`, Run
1475). Its O2 was: *whether HMX10's "weaker consequences for poly(n)-adaptive
reductions" already cap CAND-2*. This loop opens the source the prior room did not.

---

## QUESTION

HMX10's weaker consequences for poly(n)-adaptive reductions: do they already cap
the MWU schedule [CAND-2]?

CAND-2, as specified in `loop_adaptive_schedule.md` §3: `T := ceil(log_2(1/gamma))
= omega(1)` rounds, one GapLearn query per round, `s_j := ceil(s·(1+1/T)^j)` with
`sum_j s_j <= 3s`, `E_j` the `w_j`-reweighted sampler, `eta := 1/T`, path count
`P = prod_j 2^{s_j} = 2^{O(s)}` (superpolynomial), at `sigma = ell/log^2 ell`.

Sub-questions:
1. HMX10's exact statement [title, authors, venue, the `O(1)`-round result and any
   poly-round consequence]?
2. Does it cap CAND-2 [yes / no / not without further assumptions]?
3. If not, what exactly is left open for CAND-2?
4. Does the cap depend on the AM certificate, the honesty notion, or the path
   count?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R, described first, frame second** (Fig 8 :53 "Residual first, frame second.";
Fig 9 :21-22 "R, described / arity · symmetry · scale"):

**R = the reach of HMX10's `k`-adaptive consequence onto CAND-2** - equivalently,
whether the oracle class, the round count and the conclusion of HMX10's
`AM[k] ∩ coAM[k]` theorem are the same objects as CAND-2's oracle, rounds and
needed certificate.

- **arity.** Not binary. The places are: (i) the oracle class `O` (`Sam_{O(1)}` vs
  `GapLearn`); (ii) the adaptivity parameter `k` (rounds, not queries); (iii) the
  path count `P`; (iv) the answer alphabet `A_j` (a hypothesis of `s_j` bits for
  GapLearn; a collision pair for `Sam`); (v) the reduction target (a cryptographic
  primitive broken by `Sam` vs an NP-hard language reduced to GapLearn); (vi) the
  conclusion (`AM[k] ∩ coAM[k]` and the honest-prover class `BPP^NP`); (vii) the
  factor `sigma`; (viii) the honesty notion (none in HMX10; AH in CAND-2). A
  statement about one place is not a statement about another (Fig 2 :31).
- **symmetry.** ORDERED. The rounds are a sequence: round `j`'s queries are
  computable from earlier answers only (HMX10's own definition, quoted below). This
  is the ordered bond (Fig 12 :72-74), the same coordinate the nonadaptive barrier
  drops by random permutation.
- **scale.** `k` at three scales, not averaged: `O(1)`, `polylog(n)`, `poly(n)`;
  `P` at two: `poly` vs `2^{O(s)}`; `sigma` at two: `C·ell` vs `ell/polylog ell`.

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| HMX10 theorem | `k`-adaptive algorithm `A`; `Sam_{O(1)}` oracle; AM-Sam verifier and `BPP^NP` prover | adaptive rounds `k`; prover message bits | the emulated oracle distribution |
| CAND-2 | `R`; GapLearn oracle `O`; weights `w_j`; samplers `E_j` | queries (actions); paths `P`; advice bits `ell`; `sigma` | the error of the returned hypothesis |
| the AM conclusion | Arthur (verifier), Merlin (prover) | message bits | `AM[k] ∩ coAM[k]` |

**Partition or union?** A UNION of overlapping conditions, read separately (Fig 9
:57): (i) oracle-class applicability; (ii) the round regime `k = T`; (iii) the
honesty notion; (iv) the path count; (v) the strength of the conclusion (collapse
vs open question); (vi) `sigma`. Each is decided on its own.

**Order by dependency.** HMX10's statement → its parameters → oracle transfer →
the consequence at `k = T` → the interaction with OBS-1 and OBS-2 (from the prior
room). Upstream first (Fig 3: a step whose input never arrives cannot be
diagnosed).

---

## TETHER

Quoted verbatim from `watson/FIGURES_TEXT.md` as `Fig N :line`, before the world is
consulted, then strain-tested against this question.

### Fig 6 - Closure and Reachability (the import and its price)

> Fig 6 :21 - "MINT composes inside the closure and can never add an atom."
> Fig 6 :22 - "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure."
> Fig 6 :23 - "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
> Fig 6 :24 - "Import from a live peer is debited against that frame's independence. A wrong atom costs more than starting from primitives."

*Strain-test.* HMX10's poly-round consequence is an import from a live peer (the HMX10 frame). :24 is the price clause: it is load-bearing only if it returns something the corridor cannot derive. The transfer to a GapLearn oracle is exactly the load-bearing question, and nothing read supplies it. If the transfer is assumed and not built, the atom is wrong and costs more than primitives.

> Fig 6 :40 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
> Fig 6 :50 - "Fails by spending budget on a region already swept. Distribute the search, and keep the searchers independent."
> Fig 6 :53 - "And it inherits Figure 8's condition directly: searchers drawing on the same evidence are one searcher wearing many names. Independence decides whether more of them buy more search or only more spelling, which makes it the parameter rather than a caveat."

*Strain-test.* The two AM-based caps (HN26's coAM absorption and HMX10's `AM[k]`) both read the same evidence - the truth of a learning/collision statement certified by an interactive proof. Fig 6 :53 says that is one searcher wearing many names: their agreement that "adaptive is not excluded" is not independent confirmation. And the `k`-round cap and the `coAM` cap are different facts at different places (rounds vs absorption), so neither substitutes for the other.

### Fig 8 - The Union Surplus (closure, and what a search proves)

> Fig 8 :32 - "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
> Fig 8 :39 - "So a search that finds nothing is never a proof of absence."
> Fig 8 :40 - "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
> Fig 8 :53 - "Residual first, frame second."

*Strain-test.* Not finding a GapLearn-Sam transfer in HMX10 is a search that found nothing (:39), not a proof that no transfer exists. The distinction at :40 is the one that decides the verdict: the transfer may be underivable or merely unreached. CAND-2's rounds are within HMX10's `k <= poly` closure, so the round regime is not the issue; the oracle class is.

### Fig 9 - Leave, Arrive, Search (filters vs verdicts)

> Fig 9 :44 - "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
> Fig 9 :60 - "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

*Strain-test.* A barrier theorem is a filter on the budget (:60). HMX10's `AM[k] ∩ coAM[k]` is a filter that bites at `k = O(1)` and `k = polylog` (a collapse) but at `k = poly` only answers an open question - so the same theorem is a verdict at one scale and a filter at another. Reading it as a verdict on CAND-2 without the oracle transfer would be a filter handing a verdict.

### Fig 12 - The Bond (two currencies)

> Fig 12 :125 - "A composition costs in two currencies, and they do not add."
> Fig 12 :126 - "Bits price the description. Actions price finding out whether it holds."

*Strain-test.* HMX10's conclusion is paid in the description currency (AM messages, prover complexity). Its hypothesis - adaptivity rounds - is an action-currency object. The cap, if it applied, would be a description-currency cap that is *sensitive to the number of rounds*, unlike OBS-1's schedule-invariant absorption. Two currencies that do not add means the round count and the path count are not interchangeable readings: HMX10 prices rounds, the flattening lemma prices paths.

### Fig 2 and Fig 14 - independence and coordinate mismatch

> Fig 2 :40 - "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
> Fig 14 :152 - "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
> Fig 14 :164 - "And the barrier is a coordinate mismatch: the universal reader's design excludes the target's coordinates (its pretext, its subtext), not merely its information."

*Strain-test.* The HMX10 barrier excludes a class by *coordinate*: `k`-adaptive, black-box, oracle `Sam_{O(1)}`. The GapLearn oracle is a different coordinate (Fig 14 :164), so "HMX10 does not apply" is a coordinate statement, not an information statement. The witness that it *does* apply would have to be imported (:152) - there is no self-certification from inside the GapLearn frame that its oracle is or is not Sam-simulable.

### Fig 5 - The Mint Pipeline (the guards)

> Fig 5 :19 - "the three guards, all of which must pass"
> Fig 5 :25 - "it is not already in the library"
> Fig 5 :33 - "The three guards are a product, not a checklist."
> Fig 5 :42 - "The acceptance test is a bargain, not a threshold."

*Strain-test.* Support: HMX10's theorem exists and is read. Reach: does it compose with GapLearn? Novelty: the corridor already holds "HMX10 `O(1)`-round → coNP ⊆ AM"; the poly-round entry (`AM[k]`, `BPP^NP` prover) is new to the library but reaches no new verdict unless transferred. The product fails on Reach.

### Where the Tether is silent

No figure line names an oracle class, a round count, `AM[k]`, `Sam`, GapLearn, or a reduction. The figures govern the shape - an import priced by load-bearingness, two currencies that do not add, a filter kept apart from a verdict, a barrier read as coordinate mismatch - and the price. Which theorem transfers is a gap for Isaiah; the world corroborates, it never decides.

---

## WORLD

Secondary, within budget. Two web searches, then the HMX10 PDF opened by download
and text extraction (webfetch refuses `application/pdf`; the file was fetched to the
approved temp directory and read with `pypdf`, no build, no edit). The HK survey
was opened as ar5iv HTML.

**W1. I. Haitner, M. Mahmoody, D. Xiao, "A New Sampling Protocol and Applications
to Basing Cryptographic Primitives on the Hardness of NP," IEEE Conference on
Computational Complexity (CCC) 2010, pp. 76-87; ECCC Report 2010/001.** Opened:
the CCC PDF (`SampleWithSize_CCC.pdf`, 11 pages), text-extracted. Read: abstract,
Section I (Introduction), including the definition of `BPP^O[k]`, Theorem I.1,
Corollary I.2, Corollary I.3, Section I-D ("Sam_{O(1)} Vs. Sam_2") and Section I-E
("Contrast to previous work").

> :29-31 - "AM−Sam allows us to conclude that if L is decidable by a k-adaptive randomized oracle algorithm with access to a Sam_{O(1)} oracle, then L ∈ AM[k] ∩ coAM[k]."

> :38-40 - "We also obtain non-trivial (though weaker) consequences for k-adaptive reductions for any k = poly(n)."

> :114-120 - "We write L ∈ BPP^O[k] to mean that L can be decided by A^O, where A is a k-adaptive (randomized) oracle-aided algorithm using an oracle O: A makes k adaptive rounds of queries to its oracle; each round may consist of many queries, but all of the queries in one round can be computed without looking at the oracle responses to any of the other queries in the same or later rounds. We say A is non-adaptive if k = 1."

> Theorem I.1 (:121-130) - "For any d = O(1) and any efficient oracle-aided algorithm A, there exists an interactive protocol AM−Sam with the following guarantee: either the output of the efficient verifier is statistically close to the output of A^{Sam_d}, or (if the prover cheats) the verifier aborts with high probability. Furthermore, the round complexity of AM−Sam is the same as the adaptivity of the oracle queries of A, and the honest prover strategy has complexity BPP^NP (while the protocol remains sound against unbounded cheating provers)."

> Corollary I.2 (:139-149) - "It holds that BPP^{Sam_{O(1)}}[k] ⊆ AM[k] ∩ coAM[k]. In particular, every L ∈ BPP^{Sam_{O(1)}}[k] has a k-round interactive proof where the honest prover has complexity BPP^NP. Furthermore, if L is NP-complete, then the following consequences hold.
> k = poly(n): co-NP has a public-coin O(k)-round interactive proof with honest prover complexity BPP^NP.
> k = polylog(n): the quasipolynomial hierarchy collapses to its third level (by [55]).
> k = O(1): PH = Σ2 (by [10])."

> :154-166 - "For k = o(n) the consequence may not be implausible, but would nevertheless lead to surprising progress on the long-standing open question of reducing the round complexity of interactive proofs for co-NP [46]. Finally for k = poly(n), as pointed out to us by Holenstein [39], it would answer a long-standing open question of Babai et al. [5] about reducing the complexity of the prover in interactive proofs for co-NP from BPP^#P to BPP^NP (in fact this question is even open for multi-prover interactive proofs)."

> Corollary I.3 (:221-227) - "Let P be a cryptographic primitive whose security can be broken by Sam_{O(1)}. Let R be a k-adaptive reduction that bases the existence of P on NP-hardness. Then SAT ∈ AM[k]∩coAM[k], where the honest provers that realize this containment are in BPP^NP. The various consequences for different k given in Corollary I.2 also hold."

> Section I-E (:437-464) - "Sam_d is in a sense a 'canonical recursive collision finder'. Similarly, one could consider a 'canonical function inverter' that takes as input a circuit C and a value y and outputs a random element of C^{-1}(y). ... One could then ask whether it is possible to construct some kind of 'AM-Inv' that emulates this canonical inverter. Such a result would strengthen our main theorem, since an inverter can in particular find collisions. Unfortunately, it is not known how to build such an AM-Inv. The main difficulty is handling cheating provers, who claim that the given query is not invertible. ... In general, it is not known how to catch this kind of cheating, since proving that y is not in the image of C is a co-NP statement." And: "The main reason we are able to build AM−Sam whereas building 'AM-Inv' seems out of reach, is that in our setting, unlike the inverting oracle, Sam_d can never respond 'failure' to a query that passes the sanity checks (since these checks ensure that collisions always exist)."

**W2. T. Holenstein, R. Künzler, "A New View on Worst-Case to Average-Case
Reductions for NP Problems," arXiv:1312.2490v2 (2014).** Read: Section 1,
including 1.2 "Related Work" (ar5iv HTML, opened).

> §1.2 - "Haitner et al. [HMX10] show that if constant-round statistically hiding commitment can be based on an NP-complete problem via O(1)-adaptive reductions (i.e. the reduction makes a constant number of query rounds), then coNP ⊆ AM, and the polynomial hierarchy collapses to the second level. In fact, they obtain the same conclusion for any cryptographic primitive that can be broken by a constant-depth collision finding oracle (such as variants of collision resistant hash functions and oblivious transfer). They also obtain non-trivial, but weaker consequences for poly(n)-adaptive reductions."

The survey gives one sentence and no detail. The detail is W1's Corollary I.2, which is why opening W1 was necessary: the survey alone does not say what the weaker consequences *are*.

### What the world says, coordinate by coordinate

1. **The exact poly-round consequence.** `BPP^{Sam_{O(1)}}[k] ⊆ AM[k] ∩ coAM[k]` for every `k`; at `k = poly(n)`, `co-NP` has a public-coin `O(k)`-round interactive proof with honest prover complexity `BPP^NP` (W1 Cor. I.2).
2. **The parameter is rounds, not paths.** `k` counts adaptive rounds; "each round may consist of many queries" (W1 :114-120). Path count is not a parameter of the theorem.
3. **The oracle is `Sam_{O(1)}`.** The theorem is stated for the constant-depth recursive collision finder; the AM-Sam protocol emulates *that* oracle (W1 Thm I.1, Cor. I.2-I.3). No statement is made about a learning oracle.
4. **The technique is oracle-specific.** W1 itself says the analogous "AM-Inv" is not known, and names the obstacle: a cheating prover's "not in the image" claim is a co-NP statement; `Sam_d` differs because it always answers a well-formed query.
5. **At `k = poly` the consequence is not a contradiction.** It would answer an open question of Babai et al. (W1 :158-162); at `k = polylog` it is a quasipolynomial-hierarchy collapse; at `k = O(1)` it is `PH = Σ2` (W1 :147-149).
6. **CAND-2's round count is in range.** `T = ceil(log_2(1/gamma)) = omega(1)` and `T <= poly(n)` for `gamma >= 2^{-poly(n)}`; so `T` sits in the `polylog` or `poly` regime depending on `gamma`. If an HMX10-type theorem held for GapLearn, the `k = polylog` branch (quasipoly collapse) is the sharp one, and the `k = poly` branch the weak one.
7. **`sigma` is absent from HMX10.** HMX10 has no `sigma`, no parametric honesty, and no advice-`ell` leaf. Its cap, if transferred, would not be the absorption cap of OBS-1 (which needs `sigma >= C'·ell`).

---

## TRIANGULATE

| Reading | Tether | World | Status |
|---|---|---|---|
| A barrier is a filter on the budget, not a verdict | Fig 9 :60 | HMX10 gives a containment `AM[k] ∩ coAM[k]`; at `k = poly` it is an open question, not a contradiction (W1 :154-166) | **TRIANGULATED** |
| The import is load-bearing only if it reaches GapLearn | Fig 6 :24; Fig 5 :25 | HMX10's theorem is for `Sam_{O(1)}`; no GapLearn statement (W1 Cor. I.2) | **OWED** (the transfer is the gap) |
| Two AM-based barriers are one evidence pool | Fig 2 :40; Fig 6 :53 | HN26's coAM absorption and HMX10's `AM[k]` are both interactive-proof evidence | **TRIANGULATED** |
| The barrier excludes by coordinate, not information | Fig 14 :164 | oracle class `Sam_{O(1)}` vs `GapLearn`; adaptivity `k` | **TRIANGULATED** |
| AM certification needs poly path count | (prior room's OBS-2/H4) | HMX10 certifies `k`-adaptive algorithms with unlimited queries per round over `Sam_{O(1)}` - an AM certificate without enumerating paths (W1 :114-130) | **CONFLICT** - resolved: OBS-2 is a property of the HN26 absorption protocol, not a general law |
| The cap is round-sensitive | Fig 12 :125-126 (currencies do not add) | `AM[k]` depends on `k`; OBS-1's absorption does not (W1 Cor. I.2) | **TRIANGULATED** (two different caps) |
| Not finding a transfer proves nothing | Fig 8 :39-40; Fig 9 :44 | no source read states a GapLearn-Sam relation | **SILENT** (a GAP, not an absence) |

No row is averaged; the CONFLICT row is kept and resolved by scoping, not by discarding the prior room's OBS-2.

---

## THE LEGO LIST

**HELD**

- **H1. HMX10's exact statement.** `BPP^{Sam_{O(1)}}[k] ⊆ AM[k] ∩ coAM[k]`; `k = poly(n)` gives co-NP a public-coin `O(k)`-round IP with `BPP^NP` honest prover; `k = polylog(n)` gives a quasipolynomial-hierarchy collapse; `k = O(1)` gives `PH = Σ2` (W1 Cor. I.2). Corollary I.3 reads it for any primitive broken by `Sam_{O(1)}` (W1 :221-227).
- **H2. `k` is rounds, not paths.** "each round may consist of many queries" (W1 :114-120). HMX10's cap is round-sensitive and path-insensitive.
- **H3. The oracle is `Sam_{O(1)}`.** The theorem and the AM-Sam protocol are stated for the constant-depth recursive collision finder only (W1 Thm I.1, Cor. I.2).
- **H4. The technique is oracle-specific by the authors' own reading.** AM-Inv is not known; the obstacle is the co-NP "not in the image" statement (W1 :437-455); `Sam_d` always answers well-formed queries (:461-464).
- **H5. CAND-2 is `T`-adaptive with `T = omega(1) <= poly`.** Its `k` is `T`; its path count `P = 2^{O(s)}` is not an HMX10 parameter.
- **H6. HMX10 does not cap CAND-2 as stated.** No source read transfers the theorem from `Sam_{O(1)}` to GapLearn; the two are different oracle coordinates. "Not capped" is not "evaded".
- **H7. The HK survey's report is one sentence** - "non-trivial, but weaker consequences for poly(n)-adaptive reductions" (W2 §1.2) - and is not itself the statement; W1 is.
- **H8. OBS-2's general clause is too broad.** "AM certification requires poly path count" holds for the HN26 absorption protocol (W1 of the prior room); HMX10 is an AM certificate that does not enumerate paths (H2). Scoped, it reads: *the HN26-style GapLearn absorption needs poly `P`*.

**OWED**

- **O1. An HMX10-type AM-Sam analogue for a GapLearn oracle** (or a relation `GapLearn -> Sam_{O(1)}` / `Sam_{O(1)} -> GapLearn`). This is the prior room's O2, now narrowed to one question. It is the only piece that could convert H6 into a cap.
- **O2. If such an analogue exists, the consequence at `k = T`.** For `T = polylog` it is a quasipoly-hierarchy collapse; for `T = poly` it is the Babai et al. prover-complexity question (W1 :147-162). Which branch CAND-2 lands in depends on `gamma`, so `gamma`'s scale is a parameter of the cap.
- **O3. Whether the GapLearn analogue of AM-Sam must pay the OBS-1 absorption.** The HN26 certificate costs `m·ell` bits and needs `sigma >= C'·ell`; CAND-2 sits at `ell/polylog ell`. An AM-Sam analogue that is not the HN26 absorption might not pay it; one that is, does.
- **O4. The correctness argument for CAND-2 that avoids AM (the prior room's O1).** Still owed; this loop does not touch the boosting arithmetic.

**UNREACHABLE (reading named)**

- **U1. A lower bound against any circuit class** - route ceiling, never attempted here.
- **U2. A coAM cap at `sigma = ell/polylog ell` together with the known NP-hardness there** - would give `NP ⊆ coAM` and a collapse (the prior room's U3); a fact about the parameter, not about P vs NP.
- **U3. Refuting adaptivity's usefulness from Theorem 1.12** - it ranges over nonadaptive reductions and is silent on adaptive ones.

**GAP**

- **G1. No source read states an AM protocol for a GapLearn oracle at arbitrary `k`,** or any relation between GapLearn and `Sam_{O(1)}`. This is a search that found nothing, not an absence (Fig 8 :39).
- **G2. The strength of the `k = poly` conclusion is itself unsettled:** it would resolve an open question, so even a successful transfer may not be a "cap" in the sense of a contradiction.
- **G3. HMX10's `k` and the flattening lemma's `P` are not comparable readings.** A schedule can be `T`-adaptive with small `T` and huge `P` (CAND-2), or `T`-adaptive with poly `P` (CAND-1). HMX10 prices the first coordinate, the flattening lemma the second.

---

## VERDICT

**No - not as read. HMX10's poly(n)-adaptive consequences do not cap CAND-2 without a further assumption: an oracle transfer that no source read supplies.**

By sub-question:

1. **HMX10's exact statement.** I. Haitner, M. Mahmoody, D. Xiao, "A New Sampling Protocol and Applications to Basing Cryptographic Primitives on the Hardness of NP," CCC 2010, pp. 76-87; ECCC 2010/001. Corollary I.2: `BPP^{Sam_{O(1)}}[k] ⊆ AM[k] ∩ coAM[k]`; for `k = O(1)`, `PH = Σ2`; for `k = polylog(n)`, the quasipolynomial hierarchy collapses to its third level; for `k = poly(n)`, co-NP has a public-coin `O(k)`-round IP with `BPP^NP` honest prover (which would answer an open question of Babai et al.). Corollary I.3 applies it to any primitive broken by `Sam_{O(1)}`. The `O(1)`-round result is `coNP ⊆ AM` (equivalently `PH = Σ2`), as the HK survey reports (W2 §1.2).
2. **Does it cap CAND-2?** No, not without further assumptions. The theorem's oracle is `Sam_{O(1)}` (a constant-depth recursive collision finder); CAND-2's oracle is GapLearn. No transfer is read. The round count is in range (`T = omega(1) <= poly`), so rounds are not what blocks it - the oracle class is.
3. **What is left open for CAND-2?** Whether an AM-Sam analogue exists for GapLearn (or a GapLearn↔`Sam_{O(1)}` relation); if it does, whether the conclusion at `k = T` is a quasipoly collapse (`T = polylog`) or an open question (`T = poly`); whether such an analogue must pay the `m·ell` absorption that fails at `sigma = ell/polylog ell`; and the independent O1 correctness argument.
4. **Does the cap depend on the AM certificate, the honesty notion, or the path count?** The AM certificate is the *conclusion*, not a hypothesis. The cap depends on (i) the oracle class and (ii) the round count `k`. It does not depend on path count (`k` counts rounds; queries per round are unlimited) and it does not depend on the honesty notion (HMX10 has no parametric honesty; its reduction is black-box to `Sam`). `sigma` does not appear either.
5. **Smallest live piece.** One question: *does a GapLearn oracle admit an HMX10-style AM protocol?* It is well-formed, it is the prior room's O2, and W1's own AM-Inv discussion gives its shape - a reason for hope (GapLearn, like `Sam`, always answers a well-formed query) and a reason against (certifying the answer's quality is what costs `m·ell`, exactly OBS-1).

**Reversal conditions.** The verdict reverses to "capped" if any one of: (a) an opened source states `AM[k] ∩ coAM[k]` for reductions to GapLearn (or `GapLearn` decidable by `k`-adaptive `Sam_{O(1)}` access); (b) CAND-2's queries are shown simulable by `Sam_{O(1)}`; (c) the HN26 absorption is shown to be an instance of AM-Sam, carrying `k = T`. It hardens to "not cap, provably" if no such transfer exists is proved. It stays OWED otherwise.

**Cost if wrong.** If a cap is banked while the transfer is absent, the corridor has imported an atom that does not reach its object - overpaying by the whole import price (Fig 6 :24). If a cap is dismissed while the transfer exists, CAND-2 is pursued past a barrier that was already standing. **Undoable:** yes - a reading, not a record edit.

**No P = NP or P != NP claim is made anywhere in this document. P vs NP: OPEN.** Route ceiling: this loop attempted no lower bound against any circuit class.

---

## SOURCES

Read this loop:
- `watson/FIGURES_TEXT.md` - Figures 2, 3, 5, 6, 8, 9, 12, 14 (primary).
- `PvNP-Lean/papers/loop_adaptive_schedule.md` - the prior room (carried, not re-derived).
- I. Haitner, M. Mahmoody, D. Xiao, "A New Sampling Protocol and Applications to Basing Cryptographic Primitives on the Hardness of NP," CCC 2010, pp. 76-87; ECCC Report 2010/001. Opened as `SampleWithSize_CCC.pdf` (downloaded to the approved temp directory, text-extracted with `pypdf`): abstract, Section I, I-D, I-E.
- T. Holenstein, R. Künzler, "A New View on Worst-Case to Average-Case Reductions for NP Problems," arXiv:1312.2490v2 - Section 1 and 1.2, read as HTML at `https://ar5iv.labs.arxiv.org/html/1312.2490`.

Named but not opened this session (content cited only as the read sources report it):
- BT06b (Bogdanov-Trevisan); FF93 (Feigenbaum-Fortnow); AGGM06; ABX08; GSTS07; GTS07; MX10 (Mahmoody-Xiao); HN26 (Hirahara-Nanashima, ECCC TR26-052); Babai et al. [5]; Holenstein [39] as cited inside W1.
