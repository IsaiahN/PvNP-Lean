# LOOP: THE SHAPE OF A HARD FAMILY, PIPED TO CANDIDATES

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every candidate is marked as a *shape*, and every missing row is named as owed, never asserted impossible except under a named reading.

---

## QUESTION

What must a "fixed family with proven average-case hardness" satisfy, and does any candidate family in the literature satisfy it?

The corridor has assembled the cryptomania chain at spec grade but has never exhibited its **premise**: a fixed family whose average-case hardness is *proven*. Prior Tether loops constrained the shape: the hardness sits at a **record boundary**, is priced in **actions**, and is checked by a **verifier that cannot produce what it checks**, so the proof must be **non-relativizing** and **non-natural**. This loop turns those constraints into a checklist and runs candidate families through it.

What each outcome means:

- If some candidate meets every row, the premise is exhibited and the chain has a formal-grade base.
- If every candidate meets only the *testable* rows, then the shape is cheap and the proof is the whole problem, and the loop should say exactly which rows are unread.
- If a candidate is marked UNREACHABLE, that is a verdict about a named reading, not about the family.

---

## THE SPEC CHECKLIST

Each row is a real constraint, with the figure line that governs it and the world fact that gives it teeth. Rows 1, 3, 4, 6, 8, 9 are **testable** (the shape of a family can be checked against them without a hardness proof). Rows 2, 5, 7 are **unreadable** (only a proof closes them).

| # | Row | What it demands | Figure (verbatim) | World ground |
|---|---|---|---|---|
| 1 | **FIXED and EFFICIENT** | one poly-time computable family, not a distribution chosen per input | Fig 9 :27-28 "describe it before you go looking, or any frame you pick will seem to fit" | Liu-Pass use the *uniform* distribution on n-bit strings; SIS/LWE use a *stated* uniform/Gaussian distribution. A family is described first; parameters are stated, not tuned to the instance. |
| 2 | **AVERAGE-CASE** | hard on a random input, not merely worst-case | Fig 6 :49-50 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited." + Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget are different facts" | The standard HoA definition: for all PPT heuristics H, for all large n, Pr[H(x)=f(x)] < 1−α (Liu-Pass, Def. 2.4). Average-case is a *budget* fact over a fixed closure, not a *wall* fact. |
| 3 | **INVERTIBLE-ONLY-HARD** | the decision problem may be easy; the search is hard | Fig 14 :83-84 "The verifier is canonical; the search is not." | For a OWF the decision "does y have a preimage" is trivial and the search is the problem; for SIS a solution always exists for m > n log q, so the decision is trivial. The spec asks only that the search carry the hardness. |
| 4 | **ANY-PREIMAGE** | hardness against an inverter returning *any* preimage, not just the original | Fig 13 :121 "Different routes can arrive at the same substance." + Fig 12 :96 "Two entries can share every ingredient and be inverses of one another." | OWF inversion is any-preimage by definition; a proof against the original witness only would be a weaker object. |
| 5 | **ALL ALGORITHMS** | the universal quantifier over PPT adversaries | Fig 8 :39 "So a search that finds nothing is never a proof of absence." + Fig 14 :141 "the universal reader cannot read the protected target" | This is the quantifier no experiment tests. Every candidate's evidence is a finite list of failed attacks or a reduction carrying the quantifier elsewhere. |
| 6 | **NEGLIGIBLE** | the threshold convention, stated | Fig 5 :42 "The acceptance test is a bargain, not a threshold." + Fig 5 :21 "the gap has real mass somewhere" | Negligible success probability is the convention for OWF security; "mild" (1−1/p) is the convention for K^t; approximation ratios are the convention for CMMSA. The convention must be named, and they do not convert silently. |
| 7 | **NON-RELATIVIZING / NON-NATURAL** | the proof must dodge the barriers | Fig 14 :139-141 "constructivity and largeness are complementary; the universal reader cannot read the protected target" | Relativization (Baker-Gill-Solovay): any proof by oracle-simulation argument relativizes. Natural proofs (Razborov-Rudich): a property both constructive and large cannot be useful. The Tether states the same complementarity as a reading: constructivity and largeness cannot co-occur in one property. |
| 8 | **RECORD-BOUNDARY** | the cost sits where the record is dropped | Fig 12 :107-110 "Which boundary matters is the one the record does not cross. Inside a run the arrangement persists and nothing is re-earned; across a boundary that drops it, everything is." | In every inversion-shaped family the input is the record and the output drops it: the witness is exactly what the record does not cross. The cost is on the far side. |
| 9 | **ACTION CURRENCY** | the price is in finding-out, not in bits | Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. … Summing them into one figure is the error this names, not the fix for it." | An attack is priced in operations, a description in bits. A family whose output is a bit-count has both readings and must hold them apart. |

---

## DOMAIN CENSUS

**R (described before the search, Fig 9 :21-22):** "the premise is not exhibited".

- **Arity.** Three places, not two: the *sampler* (which distribution over inputs), the *function* (what is computed), and the *adversary* (who tries to invert it). A hardness claim relates all three. Two claims that differ only in the adversary are one claim read twice (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence.").
- **Symmetry.** Two witnesses of the same value are interchangeable: that is row 4 (any-preimage). Two adversaries that differ by relabelling outputs are one adversary. Two proofs that use the same barrier-dodging trick are one proof (Fig 2 :40-41).
- **Scale.** The seat is the *proof*; the level is the *family*; the game is the *distribution over inputs*; the lineage is the *reduction*. A statement at one scale does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| the family | family F, adversary A | actions to find a witness | the input distribution (fixed, not chosen) |
| the record | witness w, record r | bits dropped across the boundary | the verifier that checks w without producing it |
| the proof | prover of hardness, the barrier (relativization, naturalization) | non-relativizing bits | what the proof actually used (the record of the argument, Fig 10 :62-66) |
| the selection | the ground's vote on a candidate | success/failure of an attack | the outcome, not the reputation of the family |
| the lineage | assumption vs theorem | what is re-earned per lineage | the boundary the record does not cross |

**Partition or union?** The question splits. "Proven average-case hardness" is a union of overlapping conditions: a fixed family (row 1), a distribution (row 2), a quantifier (row 5), a proof route (row 7), a price (rows 8-9). A case in two conditions is not a harder case of either; it is a specific compound (Fig 9 :54-58). Unbundled: shape rows (testable) and proof rows (unreadable).

**Order by dependency (Fig 3):** family (what) → record boundary (where the cost sits) → adversary quantifier (who) → proof route (how) → price (currency). Upstream first: a family that has no record boundary cannot be tested for anything downstream.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### Row 1 - fixed and efficient

Fig 9 :27-28 "describe it before you go looking, or any frame you pick will seem to fit" → the family must be describable independently of the hardness you hope for. Fig 6 :21 "MINT composes inside the closure and can never add an atom." → a family is fixed: you do not get to add an atom per input to make it hard.

**Triangulated** (two figures, low overlap: Fig 9 about search, Fig 6 about closure). **Single-source** on the "distribution not chosen" half: no figure line governs *which* distribution, only that it is described first. That half rests on the world definition.

### Row 2 - average-case

Fig 6 :49-50 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited." → average-case hardness is the *third* reachability question: the wall does not move, only the fraction of the space visited. Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom." → a proof of average-case hardness is a statement about the budget, and it must not be confused with a wall statement.

**Triangulated** (Fig 6 and Fig 8, different quantities: closure vs budget). The figures warn here: Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average." Average-case hardness must be read per-input-distribution, not as a blended score - which is why the marks below are never averaged.

### Row 3 - invertible-only-hard

Fig 14 :83-84 "The verifier is canonical; the search is not." → the checking side may be cheap; the finding side is where the hardness lives. Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the narrowing: which one is it?" → verdict, lookup and narrowing are three different costs; the spec asks only that the third be hard.

**Triangulated** (Fig 14: reading; Fig 9: search stages).

### Row 4 - any-preimage

Fig 13 :121 "Different routes can arrive at the same substance." Fig 12 :96 "Two entries can share every ingredient and be inverses of one another." → a witness is a route, and the same value has many. Hardness against one route is a weaker claim than hardness against the substance.

**Triangulated** (Fig 12: bond/arrangement; Fig 13: minimum set).

### Row 5 - all algorithms

Fig 8 :39 "So a search that finds nothing is never a proof of absence." → the universal quantifier cannot be discharged by failing to find a counterexample. Fig 14 :141 "the universal reader cannot read the protected target" → a reader universal over the space is exactly the one that cannot read the target; the quantifier and the target are complementary. Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it." → the checker must be unable to produce what it checks.

**Triangulated** (Fig 8: absence; Fig 14: complementarity; Fig 10: verifier office). This is the row the prompt calls "the one nothing tests", and the figures agree that it is the one that cannot be tested from inside.

### Row 6 - negligible

Fig 5 :42 "The acceptance test is a bargain, not a threshold." Fig 5 :21 "the gap has real mass somewhere" → the convention is not a magic number; it is a bargain between what is stated and what is removed, and it must be stated. The Tether does not fix "negligible" as a constant; it requires the convention be named and paid.

**Triangulated** (both lines Fig 5, but on different claims - threshold vs mass; mark **single-source** on the threshold itself).

### Row 7 - non-relativizing / non-natural

Fig 14 :139-141 "constructivity and largeness are complementary; the universal reader cannot read the protected target" → the natural-proofs shape (constructive + large) is exactly the shape the Tether says cannot read the target. Fig 8 :32-38: "Closure is idempotent… A frame cannot reach its own metaframe… A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity." → a proof from inside the same closure cannot certify the limit; it needs an import. Fig 14 :145-146 "The complete statement is what is open" → the barrier is partial, not total.

**Triangulated** (Fig 8: self-limit; Fig 14: complementarity).

### Row 8 - record boundary

Fig 12 :107-110 "Settling compresses the description and not what it cost to establish. Whether that cost must be paid again depends on the substrate: where the arrangement is recorded, re-deriving it is a lookup and the actions were spent once. Where it is not, the result carries forward and the deriving does not, so every lineage pays again. Which boundary matters is the one the record does not cross. Inside a run the arrangement persists and nothing is re-earned; across a boundary that drops it, everything is."

→ The cost is on the far side of the boundary that drops the record. In an inversion problem the witness is exactly what is dropped, so the cost is exactly there.

**Single-source** (Fig 12).

### Row 9 - action currency

Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall. … Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

→ A family is priced in actions when the hardness is in finding out; if its output is itself a bit-count, the two readings must be reported separately and never summed.

**Single-source** (Fig 12).

### Where the Tether is silent

No figure line governs the *unconditional* average-case hardness of a specific family; the figures govern the *shape* of the claim (rows 1, 3, 4, 5, 7, 8, 9) and the *budget* reading (row 2), not the existence of such a family. That is a gap for Isaiah, and the world is used below only to corroborate, never to decide.

---

## WORLD

Each source read (opened through search), with author, venue, year. The table then marks each spec row per candidate. Marks:

- **HELD** - the row is met as the family is defined, with the reason.
- **OWED** - the missing piece is named.
- **UNREACHABLE** - under the named reading, no route from inside.
- **GAP** - the row does not apply cleanly, or the evidence sits between two readings that must be held apart.

### Sources read

- **Liu & Pass**, "On One-way Functions and Kolmogorov Complexity", FOCS 2020, pp. 1243-1254 (also IACR ePrint 2020/423; ECCC TR20-052). Read: "One-way functions exists … *if and only if* t-time bounded Kolmogorov Complexity, K^t, is mildly hard-on-average (i.e., there exists a polynomial p(n) > 0 such that no PPT algorithm can compute K^t, for more than a 1 − 1/p(n) fraction of n-bit strings)." And Theorem 3.1: "(a) The existence of one-way functions. (b) The existence of a polynomial t(n) > 0 such that K^t is mildly hard-on-average. (c) For all constants d > 0, ε > 0, and every polynomial t(n) ≥ (1+ε)n, K^t is mildly hard-on-average to (d log n)-approximate."
- **Hirahara & Nanashima**, "A Sharp Characterization of Pessiland", STOC '26, pp. 354-364 (ECCC TR26-052, 8 April 2026; revision 1, 23 June 2026). Read: "NP is hard on average if and only if the minimum description length of programs in agnostic learning is hard to approximate on average with an approximation factor ℓ/polylog(ℓ)… a one-way function does not exist if and only if the minimum description length of programs in agnostic learning is easy to approximate on average with an approximation factor O(ℓ). In particular, Pessiland is ruled out if and only if the small quantitative gap in approximation factors ℓ/polylog(ℓ) and O(ℓ) is closed." And: "We prove the NP-hardness of approximating the minimum weight within a factor of ℓ/polylog ℓ, improving the previous inapproximability factor of ℓ^Ω(1) by Hirahara (FOCS 2022). Our inapproximability factor is optimal up to the polylog ℓ factor unless NP ⊆ coAM because the CMMSA problem with an approximation factor O(ℓ) is in coAM."
- **Hirahara, Ilango, Lu, Nanashima, Oliveira**, "Robustness of average-case meta-complexity via pseudorandomness", STOC 2022. Read: "we give the first unconditional characterization of one-way functions based on the average-case hardness of the Minimum Circuit Size Problem. We also give a surprising and clean characterization of one-way functions based on the average-case hardness of (the worst-case uncomputable) Kolmogorov complexity."
- **Hirahara**, "Capturing One-Way Functions via NP-Hardness of Meta-Complexity", STOC 2023, pp. 1027-1038. Read: "a one-way function exists if and only if it is NP-hard to approximate the distributional Kolmogorov complexity under randomized polynomial-time reductions and NP is hard in the worst case."
- **Ajtai 1996; Micciancio-Regev 2004; Regev 2005; Peikert 2009**, as reported in Peikert, "A Decade of Lattice Cryptography" (2016) and Boudgoust, lecture notes (2025). Read (Peikert): "For any m = poly(n), any β > 0, and any sufficiently large q ≥ β · poly(n), solving SIS_{n,q,β,m} with non-negligible probability is at least as hard as solving the decisional approximate shortest vector problem GapSVP_γ and the approximate shortest independent vectors problems SIVP_γ (among others) on arbitrary n-dimensional lattices (i.e., in the worst case) with overwhelming probability, for some γ = β · poly(n)." And (lecture notes): "solving Decision-LWE … is at least as hard as solving γ-SVP on worst-case n-dimensional lattices with high probability for some approximation factor γ ≈ n/α" (Regev's reduction quantum; Peikert made it classical).
- **Chen, Guo, List, Shi, Zhang**, "Scrutinizing the Security of AES-based Hashing and One-way Functions", IACR ePrint 2025/792. Read: "the first classical one-block collision attack on 7-round AES-MMO/MP, marking the first round advancement in over a decade".
- **Baksi et al.**, "Improved Related-Key Differential Attacks against AES-256", IACR Communications in Cryptology 2(4), 2026. Read: "new attacks against 13-round AES-256 … time complexity between 2^189.9 and 2^233.9".
- **"The First Practical Collision for 31-Step SHA-256"**, Springer LNCS, 2024. Read: "we find the first practical colliding message pair for 31-step SHA-256 in only 1.2 h with 64 threads … the attack is still far from threatening the security of SHA-256 since it has 64 steps in total."
- **cipher.fail**, "Is SHA-256 broken yet? No", swept 2026-12-04. Read: "From the standard initial value, a preprint reports a colliding pair for 38 steps and another estimates the cost of a 39-step collision. Full SHA-256 uses 64 steps." (The preprints are reported, not read here.)
- **Santhanam**, "Recent Advances in Meta-Complexity", LAP 2024 slides. Read: "Liu and Pass [LP20] showed how to characterize OWFs using a natural average-case meta-complexity assumption … the first characterization of OWFs using average-case hardness of a natural problem".
- The corridor's own design: `PvNP-Lean/papers/witness_forward_v3_design.md` :64-67 "340/340 target coverage … The family is witness-balanced, 85/85/85/85." :18-19 "DESIGN ONLY. No yield column was measured in this pass" :22 "NO P=NP OR P!=NP CLAIM: the filters remain filters."

### A. K^t - the meta-complexity candidate (Liu-Pass 2020; sharpened by Hirahara-Nanashima 2026)

| Row | Mark | Reason |
|---|---|---|
| 1 | **HELD** | One fixed poly-time computable family K^t for each polynomial t ≥ (1+ε)n; the distribution is uniform on n-bit strings, not chosen. The only parameter is the time bound. |
| 2 | **OWED** | Liu-Pass prove OWF exists ⟺ K^t mildly HoA. The average-case hardness is *equivalent to the premise*, so proving it is proving the premise. Missing piece: an unconditional HoA lower bound for K^t (or a proof that the OWF side holds). |
| 3 | **HELD** | Hardness is stated for computing the function (a search/function task). The decision version is not required to be easy; the row asks only that the search carry the hardness. |
| 4 | **HELD** | Theorem 3.1(c): hardness holds even against (d log n)-approximation, i.e. against any program within d log n of optimal, not only the original. That is the any-preimage shape. |
| 5 | **OWED** | The universal quantifier is inherited from the OWF equivalence. The definition quantifies over all PPT heuristics, but nothing tests it; the equivalence is the only carrier. (Fig 8 :39) |
| 6 | **HELD** | The threshold is mild HoA (1−1/p), explicitly stated; negligible OWF security follows by standard amplification. The convention is named, not assumed. |
| 7 | **OWED** | No proof route is exhibited. Any proof must be non-relativizing (K^t is defined by a universal machine) and non-natural. The missing piece: a barrier-dodging argument, which does not exist in the sources. |
| 8 | **HELD** | The shortest program is exactly the record the input drops; K^t asks for it. The cost sits at the boundary. |
| 9 | **HELD** (with caveat) | The price of hardness is in finding out K^t(x) - an action. The value is a bit count, so the description reading exists too and must be held apart, never summed (Fig 12 :130). |

**State:** PROTOCOL GRADE on the testable rows. Formal grade OWED on rows 2, 5, 7.

### B. CMMSA / GapLearn - the approximation-gap candidate (Hirahara-Nanashima, STOC 2026)

| Row | Mark | Reason |
|---|---|---|
| 1 | **HELD** | CMMSA is a fixed family parameterized by ℓ (monotone formulas, ≤ ℓ literals); the MDL-of-agnostic-learning problem is fixed. The OWF direction quantifies over all poly-time samplable distributions, which is stronger than choosing one. |
| 2 | **OWED** | Pessiland is ruled out iff the factor gap between ℓ/polylog ℓ and O(ℓ) is closed. No average-case hardness is proven; the characterization is conditional on that closure. |
| 3 | **HELD** (buys nothing) | The minimum-weight assignment is a search. The decision/approximation version is also NP-hard, so the row is met but gives no relief from a worst-case lower bound. |
| 4 | **HELD** | The problem asks for the minimum weight; any minimum-weight satisfying assignment is the witness. |
| 5 | **OWED** | The universal quantifier appears in the characterization statements; nothing tests it. |
| 6 | **HELD** | The threshold is the approximation factor, and it is pinned from both sides: NP-hard at ℓ/polylog ℓ, in coAM at O(ℓ). That is a convention stated two-sidedly. |
| 7 | **OWED** | The NP-hardness reduction is worst-case; the average-case side uses non-black-box techniques. No non-natural proof. The coAM upper bound shows exactly where the barrier sits: a proof of the gap would have to separate NP from coAM on this problem, which no known technique does. |
| 8 | **HELD** | The assignment is the record the input drops. |
| 9 | **HELD** | The cost is finding an assignment (actions); the MDL of the hypothesis is the bit price, held apart. |

**State:** PROTOCOL GRADE on the testable rows. Formal grade OWED on rows 2, 5, 7. It is the candidate with the sharpest *two-sided* pin (a floor and a ceiling), which is why its row 6 is the strongest mark in the table.

### C. OWP / PRP / PRF - the cryptanalytic candidates (AES, SHA-256)

| Row | Mark | Reason |
|---|---|---|
| 1 | **HELD** | Fixed poly-time families; the distribution is uniform over keys/inputs. |
| 2 | **OWED** | Entirely cryptanalytic evidence. The only reductions are PRP→OWP under assumptions. Nothing here is a proof of average-case hardness. |
| 3 | **HELD** (buys nothing) | Key recovery / preimage is the hard search. Distinguishing is also conjectured hard in the standard model (full-round chosen-key distinguishers exist in non-standard models), so the decision is not known easy either; the row is met but gives no relief. |
| 4 | **HELD** | Any key or preimage is accepted. |
| 5 | **OWED** | Only known attacks are tested. Full AES and full SHA-256 are unbroken, but "no attack found" is not a proof of absence (Fig 8 :39). The evidence is a finite list of failures. |
| 6 | **HELD** | Negligible advantage is the stated convention for both PRP security and one-wayness. |
| 7 | **UNREACHABLE** (under the reading "prove it rather than assume it") | A proof that a concrete cipher is hard on average would be a lower bound against all circuits. The Tether's complementarity (Fig 14 :139-141) says a property both constructive and large cannot read the target; the natural-proofs literature is the world's agreement. The assumption reading is all the field has, and under it the row is not even asked. |
| 8 | **HELD** | The key is the record the ciphertext drops. |
| 9 | **HELD** | An attack is priced in operations. |

**Tested:** full AES and SHA-256 hold; best known: practical 31-step SHA-256 collision (2024), a reported 38-step colliding pair (preprint, not read), 7-round AES-MMO collision (2025), 13-round AES-256 related-key key recovery at 2^189.9 (2026).

**State:** PROTOCOL GRADE on the testable rows. Formal grade UNREACHABLE under the proof reading, OWED under the assumption reading.

### D. Lattice - the assumption-based candidates (LWE, SIS)

| Row | Mark | Reason |
|---|---|---|
| 1 | **HELD** (with qualifier) | A fixed family, poly-time computable. Qualifier: the distribution (uniform A, Gaussian χ) and the parameters (n, m, q, β) are part of the assumption's statement - described, but chosen. |
| 2 | **OWED** | Average-case SIS/LWE is *proven* hard relative to worst-case SIVP/GapSVP. The worst-case side is unproven, and the reduction is non-tight and asymptotic. Missing piece: a worst-case lattice lower bound (or a tight reduction to a proven base). |
| 3 | **HELD** | The cleanest fit: for m > n log q a solution always exists, so the decision is trivial and only the search is hard. |
| 4 | **HELD** | Any short vector / any error vector is accepted. |
| 5 | **OWED** | The reduction carries the universal quantifier perfectly: any algorithm solving SIS on average would solve SIVP worst-case. But the quantifier lands on a single unproven assumption, so it is relocated, not discharged. |
| 6 | **HELD** | "With non-negligible probability" is the reduction's threshold; negligible security is the convention on top. |
| 7 | **OWED** | The reduction is black-box; it does not dodge the barriers, it relocates the problem to an assumption. No non-natural proof of the base exists. |
| 8 | **HELD** | The short vector is the record the matrix drops. |
| 9 | **HELD** | The price is in finding the vector. |

**Tested:** BKZ and the exponential-time algorithm ladder for SVP; quantum algorithms do not break lattice problems (Shor does not apply); the reduction is the only actual worst-case→average-case theorem among the candidates.

**State:** PROTOCOL GRADE on the testable rows. Formal grade OWED on rows 2, 5, 7.

### E. The manufactured witness-forward candidate (the corridor's own)

Source: `witness_forward_v3_design.md` - 340/340 target coverage at toy scale, witness-balanced 85/85/85/85, design only, no yield measured.

| Row | Mark | Reason |
|---|---|---|
| 1 | **OWED** | No family is constructed: the design pass covers a toy carrier set and explicitly measures no yield (`:18-19`). |
| 2 | **OWED** | Nothing is proven; toy coverage is not average-case hardness. |
| 3 | **OWED** | It must be made so by construction: "finding-hard / checking-easy" is the design's asymmetry (`:16`). Not yet a theorem. |
| 4 | **OWED** | It must accept any witness; not yet stated as a requirement with a proof. |
| 5 | **OWED** | Nothing tests the quantifier. |
| 6 | **OWED** | The threshold convention is not fixed at toy scale. |
| 7 | **OWED** (by design, the one candidate where it could be HELD) | The design can exclude the target's coordinates and deny the verifier the maker's evidence (Fig 9 :51, Fig 14 :164), which is the barrier-dodging shape. But a prohibition nothing can satisfy is a prohibition stated wrong (Fig 10 :53): the design must be checkable before it counts. |
| 8 | **OWED** | This is the row it is named for: the record boundary is where the witness is dropped, and the family is engineered to sit exactly there. Not yet exhibited. |
| 9 | **OWED** | The price is claimed in actions; no yield column was measured. |

**State:** NOT PROTOCOL GRADE. A design, not a family. It is the only candidate whose row 7 could be HELD *by construction* rather than by luck, which is its whole point - and the only one with no evidence at all.

### F. Other families the sources surface

- **K (plain Kolmogorov complexity)** - Hirahara-Illango-Lu-Nanashima-Oliveira (STOC 2022) characterize OWFs by average-case hardness of K over *any* samplable distribution. Row 1 **GAP**: K is uncomputable, not a poly-time family. Rows 3,4,6,8,9 as for K^t; rows 2,5,7 OWED. It buys the strongest distribution-independence and loses efficiency.
- **pK^poly / rK^poly** (HILNO 2023; Hirahara-Lu-Nanashima 2024) - same marks as K^t; the randomized coding theorem moves the threshold, not the proof.
- **MCSP** - average-case hardness characterizes OWFs (STOC 2022); row 1 HELD (truth-table input is poly-time), rows 2,5,7 OWED. The NP-hardness of approximating MCSP is itself open, so row 6 is weaker than CMMSA's two-sided pin.
- **GapLearn** - folded into candidate B (it is the MDL-of-agnostic-learning problem in HN 2026).

---

## TRIANGULATE

Condensed table, per candidate, never averaged:

| family | rows met (HELD) | rows owed (OWED/UNREACHABLE) | tested | state |
|---|---|---|---|---|
| K^t (Liu-Pass; HN 2026) | 1, 3, 4, 6, 8, 9 | 2, 5, 7 | equivalence to OWF; approximate hardness; sharpened 2026 | protocol grade; formal grade owed |
| CMMSA / GapLearn (HN 2026) | 1, 3, 4, 6, 8, 9 | 2, 5, 7 | NP-hard approx at ℓ/polylog ℓ; coAM at O(ℓ); two-sided pin | protocol grade; formal grade owed |
| AES / SHA-256 | 1, 3, 4, 6, 8, 9 | 2, 5; 7 unreachable under the proof reading | full-round unbroken; 31-step practical collision; 38-step preprint; 13-round AES-256 | protocol grade; formal grade unreachable (proof reading) |
| Lattice (SIS/LWE) | 1, 3, 4, 6, 8, 9 | 2, 5, 7 | worst-case→average-case theorem; BKZ ladder | protocol grade; formal grade owed |
| Manufactured witness-forward | none | 1-9 | toy coverage 340/340; no yield | design only; not protocol grade |
| K / pK / rK | 3, 4, 6, 8, 9 (K: row 1 GAP) | K: 1, 2, 5, 7; pK/rK: 2, 5, 7 | K characterized over any samplable distribution | K not efficient; pK/rK as K^t |

**What is triangulated (two or more low-overlap sources agree):**

- The shape is cheap: every real candidate meets the six testable rows. That is four candidates agreeing, and their agreement is *one evidence pool* (Fig 2 :40-41), not four witnesses - they all use the same inversion shape.
- The three unreadable rows (2, 5, 7) are exactly the ones every candidate misses. No candidate misses a *testable* row except the one with no family at all. So the distinction between candidates is not the shape; it is the strength of the OWED on row 2.
- The world corroborates the Tether on row 5: the meta-complexity literature itself says the universal quantifier is the open one (Santhanam 2024: "the first characterization of OWFs using average-case hardness of a natural problem" - a characterization, not a proof).

**What is single-source:**

- Row 9 (action currency) - only Fig 12.
- Row 8 (record boundary) - only Fig 12.
- The "distribution not chosen" half of row 1 - no figure governs it.
- The two-sided pin on row 6 for CMMSA - one source (HN 2026).

**What conflicts:**

- Nothing directly. One tension is worth recording: the figures warn against averaging (Fig 1 :22), while the average-case requirement is an average over inputs. These are different quantities - a residual aggregated across object slots vs a success probability averaged over an input distribution - and the reading keeps them apart. No source contradicts a figure.

---

## VERDICT

**No candidate exhibits the premise.** Every candidate converts "proven average-case hardness" into another unproven statement: an assumption (lattice, AES/SHA), an equivalence to the target itself (K^t), or an open approximation gap (CMMSA). The premise has never been exhibited, and this loop does not exhibit it.

**The shape is not the problem; the proof is.** Four candidates are PROTOCOL GRADE - they pass every testable row - and all four fail the same three rows: 2 (average-case, proven), 5 (all algorithms), 7 (non-relativizing / non-natural). These are exactly the rows the Tether marks as unreadable from inside (Fig 8 :39-43, Fig 14 :139-141). A protocol-grade candidate is never a formal-grade one.

**Closest to the spec: K^t (Liu-Pass 2020).** It is the only candidate that is a single fixed natural problem on the uniform distribution, with no chosen parameters beyond a time bound (row 1 unqualified), priced in actions (row 9), sitting exactly at the record boundary (row 8), and hard against any near-optimal preimage (row 4). It fails **rows 2, 5, 7**: the average-case hardness is equivalent to the very premise, the universal quantifier is inherited rather than tested, and no barrier-dodging proof route exists.

**Runner-up: lattice SIS/LWE.** It is the only candidate that actually *moves* row 2 - a real worst-case→average-case theorem (Ajtai 1996; Regev 2005; Peikert 2009) - and the cleanest on row 3 (decision trivially easy, search hard). It fails the same rows 2 (in absolute form: the worst-case base is unproven), 5 and 7. It is not averaged against K^t: on row 1 K^t is stronger, on row 2 lattice is stronger, and the spec is named "proven average-case hardness", so row 2 would win if the tie were broken by the spec's own title. The ruling above breaks it on row 1 instead (the spec's first row, and the only row a candidate can meet without any assumption). **Both readings are recorded; neither is averaged.**

**What would reverse it:**

- A proof that K^t is mildly hard-on-average unconditionally, or a proof that OWFs exist.
- A worst-case lower bound for SIVP/GapSVP at the approximation factors used (making lattice formal grade).
- Closing the HN factor gap (ℓ/polylog ℓ vs O(ℓ)), which would settle Pessiland either way.
- A constructed witness-forward family with a measured yield and a checkable verifier-exclusion.

Any one of these makes a candidate formal grade. None is in the sources.

**Cost if wrong:** the corridor would keep building on a premise that is assumed rather than exhibited, and would not know which row failed. **Undoable:** yes - this document is a reading, not a record edit. **Reversed by:** any of the four proofs above.

This loop makes no claim about P vs NP and attempts no lower bound against any circuit class. Every "cannot" above is either a figure line or a named reading, and every absence is "not found in the sources searched", never "does not exist" (Fig 8 :39).

---

## SOURCES

- Liu, Y. and Pass, R., "On One-way Functions and Kolmogorov Complexity", FOCS 2020, 1243-1254. DOI 10.1109/FOCS46700.2020.00118. <https://eprint.iacr.org/2020/423> ; <https://eccc.weizmann.ac.il/report/2020/052/> ; <https://arxiv.org/abs/2009.11514>
- Hirahara, S. and Nanashima, M., "A Sharp Characterization of Pessiland", STOC '26, 354-364. DOI 10.1145/3798129.3800755. <https://eccc.weizmann.ac.il/report/2026/052>
- Hirahara, S., Ilango, R., Lu, Z., Nanashima, M., Oliveira, I., "Robustness of average-case meta-complexity via pseudorandomness", STOC 2022. <https://dl.acm.org/doi/10.1145/3519935.3520051>
- Hirahara, S., "Capturing One-Way Functions via NP-Hardness of Meta-Complexity", STOC 2023, 1027-1038. <https://dl.acm.org/doi/10.1145/3564246.3585130>
- Peikert, C., "A Decade of Lattice Cryptography", 2016. <https://web.eecs.umich.edu/~cpeikert/pubs/lattice-survey.pdf>
- Boudgoust, K., "Hardness Assumptions in Lattice-Based Cryptography", lecture notes, 2025. <https://katinkabou.github.io/Documents/LectureNotes_LatticeHardnessAssumptions.pdf>
- Chen, S., Guo, J., List, E., Shi, D., Zhang, T., "Scrutinizing the Security of AES-based Hashing and One-way Functions", IACR ePrint 2025/792. <https://eprint.iacr.org/2025/792>
- Baksi, A. et al., "Improved Related-Key Differential Attacks against AES-256", IACR Communications in Cryptology 2(4), 2026. <https://cic.iacr.org/p/2/4/39>
- "The First Practical Collision for 31-Step SHA-256", Springer LNCS, 2024. <https://link.springer.com/chapter/10.1007/978-981-96-0941-3_8>
- cipher.fail, "Is SHA-256 (SHA-2) broken yet? No", swept 2026-12-04. <https://cipher.fail/sha-256>
- Santhanam, R., "Recent Advances in Meta-Complexity", LAP 2024. <https://www.sylvyanscombe.com/LAP2024/Santhanam2.pdf>
- Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :31, :40-41; Fig 5 :21, :42; Fig 6 :21, :23, :42-43, :49-50; Fig 8 :32-41, :53; Fig 9 :6-8, :21-22, :27-28, :51, :54-58, :60; Fig 10 :42-44, :53, :62-66; Fig 12 :96, :107-110, :125-130; Fig 13 :118, :121, :134; Fig 14 :83-84, :139-141, :145-146, :160-161, :164).
- Corridor design: `PvNP-Lean/papers/witness_forward_v3_design.md` (:16, :18-19, :22, :64-67).
