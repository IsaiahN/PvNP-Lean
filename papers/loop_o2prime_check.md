# LOOP: O2' CHECKED - THE K^t COMPRESSION BOUND FOR BIASED STRINGS

Read-only check, one file written (this one). No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: the only lower bounds quoted are the source's own statements about KT/K^t of uniform strings and the definitional `K <= K^t`. Per-object readings are kept apart and never averaged: K^t, Kt, KT, K, and the strings with K ones are read one at a time.

---

## QUESTION

**O2' VERIFIED OR REFUSED.** Independently check the candidate bound derived at Run 1470 (`loop_kt_compression.md`, O2'), which was DERIVED there and not verified:

> with `b = min(N, floor(t/N))`, for `N <= t <= N^2`:
> `K^t(x) <= log2(C(N,K)) + O(N^2 log N / t)`,
> and for `t >= N^2`: `K^t(x) <= log2(C(N,K)) + O(log N)`,
> for strings x of length N with K ones, with bias condition `eps > Omega((N log N / t)^{1/2})`.

The question: **is that bound correct, and is it the same reading as the KT compression at the one t where they must agree?**

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "R, described / arity · symmetry · scale"; Fig 9 :27-28 "describe it before you go looking, or any frame you pick will seem to fit"):

**R = the excess of K^t over the optimal subset index at a fixed time bound t, as a function of t, read per string.**

- **Arity.** Five places, not two: the **measure** (K^t, t a parameter), the **string class** (N bits, K ones, bias eps), the **decoder** (a program and its runtime, printing the whole string), the **threshold** s of MK^tP, and the **circuit class** AC0[p]. A statement about one is not a statement about the others (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence.").
- **Symmetry.** Not symmetric. K^t is a min over programs, so every statement about it is an upper bound or a lower bound and the two run opposite ways: `K(x) <= K^t(x)`, and `K^t` is non-increasing in t. A compression is an upper bound; a uniform-string bound is a lower bound.
- **Scale.** The seat is the **decoder** (a program and its runtime); the level is the **measure** (one language per t); the game is **one string x**; the lineage is the **instrument** (the combinatorial number system and the block partition).

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| K^t / MK^tP | whole-string program p; time parameter t | bits `\|p\|` | U, whole-string model; `U(p) = x` in t steps |
| biased strings | N, K, bias eps | the gap `N - H(q)N = Theta(eps^2 N)` | the subset count `C(N,K)` |
| the decoder | combinatorial-number-system unranking; block size b | steps `T_dec = O(N b)` | `T_dec <= t` |
| the coin problem | two distributions (uniform, (1/2-eps)-biased) | the distinguishing advantage | Limaye et al. Theorem 2.6 (via W1) |
| the proof | the block encoding; the uniform-string lower bound | the gap below N at the threshold s | the threshold s |

**Partition or union?** A **union** of overlapping conditions (Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound"): the encoding, the decoder time, the extremes, the bias, and the t-regime are read separately.

**Order by dependency:** definitions and measure inequalities -> subset index -> block encoding -> decoder time -> the bound -> the bias condition -> the t-regime. Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - Two currencies, and they do not add

Fig 12 :125 "A composition costs in two currencies, and they do not add."
Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."

-> **Strain test.** KT prices bits **and** actions (`|d| + t`); K^t prices bits only (`|p|`), with t a parameter of the language. O2' is a statement wholly inside the description currency. So the compression may drop the action term KT's proof must pay - which is exactly what its local decoder was for. Verdict: the K^t reading is *cheaper*, not blocked. This is the point the check turns on: a bound that drops a currency must not silently claim the other.

### T2 - Time can be spent or it can order

Fig 14 :32-33 "Time is one indivisible term whose uses span both columns: it can both be spent and can order - the term is not the obstacle; the pass is (R14-1)."

-> **Strain test.** In KT time is *spent* (t enters the cost); in K^t time *orders* (t is a bound, a parameter of the threshold). Same term, different use. The check "is the decoding cost consistent with the time budget" is a question about which use is made, and O2' uses the ordering one.

### T3 - The instrument is improved from one already returning something

Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."

-> **Strain test.** The KT subset encoding already returns something (H1); O2' is the same instrument at the adjacent reading. A sharpening, not an import. The figure licenses sharpening from what returns; it does not license inventing.

### T4 - The membrane: a method crosses, a recording does not

Fig 4 :22 "Only methods cross up. Only head starts come down."
Fig 4 :27 "The transform between scales loses information, and that is the point."
Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
Fig 4 :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

-> **Strain test.** This check IS the round trip. The method crosses; the recording of KT's `O(N^{2/3})` overhead does not. The gap between the two readings is measured below and reported, not assumed zero.

### T5 - Per object, never averaged

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

-> K^t, Kt, KT and K are read separately; the bias thresholds at t = N, N^{4/3}, N^2 are read one at a time and never averaged.

### T6 - A search that found nothing is not a proof of absence

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

-> **Strain test.** "No source I read states O2'" is a search that found nothing. The verdict below must say which fact it is: a failed check, or an unchecked one.

### T7 - Agreement between two readings is one evidence pool

Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 14 :160 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."

-> **Strain test.** O2' obtained by replaying KT's proof is one evidence pool with KT, not a second witness. The check below is therefore an *arithmetic* check against must-hold facts, not an independent confirmation by authority.

### T8 - A filter for the budget, a witness for the verdict

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Fig 1 :25-27 "coverage, and compression achieved / predicates minted, and credibility accrued / They are frame-internal. A frame cannot score itself with a quantity it also produces."

-> A compression is not a score, and not a lower bound. The check settles the compression only; it does not touch MK^tP not in AC0[p].

### T9 - The cost-open two-reading composition

Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

-> **Strain test.** O2' does the opposite of the cost-open composition: it **drops** the action cost rather than preserving it. So it is a one-instrument reading, legitimate and weaker than the composition. Nothing here claims that composition.

### Where the Tether is silent

No figure line names a Kolmogorov measure, a subset encoding, a decoder, a bias or a coin problem. The figures govern the **shape** (a method crossing, a gap measured, two currencies kept apart, time spent vs ordering) and the **price**. Which compression reaches K^t at which t is a gap for Isaiah; the world corroborates, never decides.

---

## WORLD

Five sources were read this session (three web searches). Quotations are from the extracted text returned; where only the abstract was available I say so.

### W1 - The K^t definition is the global (whole-string) compression

Lu, Z., Oliveira, I. C., Zimand, M., "Optimal Coding Theorems in Time-Bounded Kolmogorov Complexity", ICALP 2022 (LIPIcs 229), 92:1-92:21, at the Dagstuhl PDF. Definitions appendix:

- "K^t_U(x) = min_{p in {0,1}*} {|p| | U(p) outputs x in at most t(|x|) steps}."

and in section 2.3 (same paper): "(Recall that here the time bound t is fixed, as opposed to rKt, where a log t term is added to the description length.)"

Reads: the K^t O2' talks about is the **global** measure (one program prints the whole string), t a parameter. This is the measure of H3, not the local/truth-table one.

### W2 - K^t vs KT is exactly a parameter vs a charged cost, and no locality

Goldberg, H., Kabanets, V., "Improved Learning from Kolmogorov Complexity", CCC 2023 (LIPIcs 264), 12:1-12:2x, at the Dagstuhl PDF. Section 2.2:

- Definition 8 (KT): "KT(x|y) := min_{d in {0,1}*, t in N} {|d| + t | for all 1 <= i <= N+1, U^{d,y}(i) = x_i in at most t steps}".
- "Note that, in contrast to KT, here the time t to reconstruct a given string x is a parameter rather than part of the complexity measure of x, and there is no requirement to compute x locally."

Reads: corroborates T2 directly. In KT the decoder is per-query and its time is charged; in K^t the decoder prints the whole string and t is a fixed budget. O2' is entitled to a whole-string decoder for exactly this reason.

### W3 - The optimal coding theorem is not available for K^t unconditionally

Hu, J., Lu, Z., Oliveira, I. C., "Equivalence Between Coding and Complexity Lower Bounds", ICALP 2026 (LIPIcs 374), 110, at the Dagstuhl HTML. Abstract and section 1:

- "Optimal Coding: kappa(x) <= log(1/D_n(x)) + O(log n). This is known for kappa in {K, pK^t}."
- "Antunes and Fortnow established that optimal coding holds for K^t under the assumption that exponential time is not infinitely often in subexponential space."

Reads: a full coding theorem for K^t is conditional; the probabilistic pK^t has one unconditionally. O2' is not a full coding theorem - it is a compression bound for one restricted family (strings with K ones) - so it does not contradict this. It sits in the same place as W1's rKt/Kt situation: at fixed t you get a bound, but its exactness is a separate question.

### W4 - The runtime of a global program cannot be below the output length

" Cryptography from Sublinear-Time Average-Case Hardness of Time-Bounded Kolmogorov Complexity", ECCC TR21-055, at the ECCC download. Introduction, footnote on global vs local compression:

- "A different version of (time-bounded) Kolmogorov complexity instead considers the size of the shortest program that outputs the whole string x. This other notion refers to a 'global compression' notion, but is less appealing from the point of view of truthtable compression, as the running-time of the program can never be smaller than the length of the truthtable x."

Reads: corroborates that `t >= N` is necessary for any non-trivial K^t statement about N-bit strings - exactly the lower end of O2's domain, and why `b = floor(t/N) >= 1` only for `t >= N`.

### W5 - The KT compression and the coin problem (source of H1/H2/H5)

Golovnev, A., Ilango, R., Impagliazzo, R., Kabanets, V., Kolokolova, A., Tal, A., "AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15. Abstract read this session:

- "our circuit lower bound proof shows that MCSP can solve the coin problem: distinguish uniformly random N-bit strings from those generated using independent samples from a biased random coin which is 1 with probability 1/2+N^{-0.49}, and 0 otherwise."

Reads: the abstract states the bias `N^{-0.49}`. The stronger section-7 threshold `N^{-1/6}` and the `O(N^{2/3})` overhead are **carried** from `loop_kt_compression.md` W1 (the earlier loop read section 7 in full); they are not re-opened here. This distinction matters below: the check compares O2' with section 7's `N^{-1/6}`, and marks it carried.

**Not found:** no source read states a K^t compression bound for strings of bounded Hamming weight (O2'). Three searches used; not found is not absent (Fig 8 :39-40).

---

## THE CHECK

Fixed notation for the whole section: x in {0,1}^N with exactly K ones; `U` a fixed universal machine; `K^t(x) = min{|p| : U(p) = x in <= t steps}` (W1); `OPT = log2 C(N,K)`; `b` the block size, `m = N/b` blocks, `K_j` the number of ones in block j (`sum_j K_j = K`).

**The construction being checked.** Encode x as: (the fixed decoder program, O(1)) + (`N`, `K`, `b`, O(log N)) + (`K_1,...,K_m`, each `log b` bits, one omitted) + (the concatenated optimal indices, `sum_j log2 C(b,K_j)` bits).

**Two elementary facts the check uses.**
- (E1) `sum_j log2 C(b,K_j) <= log2 C(N,K)`. Reason: a choice of a K_j-subset in each block gives a distinct K-subset of [N], so `prod_j C(b,K_j) <= C(N,K)`.
- (E2) `K(x) <= log2 C(N,K) + O(log N)`. Reason: the subset index, plus N and K in self-delimiting form.

Then the encoding length is `<= OPT + O(m log b)` = `OPT + O(N log N / b)` (since `m log b = (N/b) log b`), and the whole-string decode is `m` blocks at `O(b^2)` each = `O(N b)`.

---

### Item 1 - Sanity at the extremes

**(a) t = N^2.** `b = min(N, N^2/N) = N`, `m = 1`, overhead `O(log N)`, decode `O(N^2) = t`. The two branches agree at `t = N^2` (`N^2 log N / N^2 = log N`), so the family is continuous there. The bound is `OPT + O(log N)`, which by (E2) is `>= K(x)` and within `O(log N)` of the trivial full-index bound. **Consistent.**

**(b) t huge (t >= N^2, and on to exponential).** The bound stays `OPT + O(log N)`, i.e. `K^t(x) <= OPT + O(log N)` for all `t >= N^2`. Since `K^t` decreases to `K` and `K^t >= K`, an upper bound that is constant in t for `t >= N^2` is consistent with `K^t -> K`: it is a (non-tight) upper bound on K itself. It does **not** claim `K^t = K`, so it does not conflict with the must-hold `K^t >= K`. **Consistent.** (It also shows O2' adds nothing for `t >= N^2` over `K(x) <= OPT + O(log N)`.)

**(c) K = N (all-ones string), and K = 0.** `OPT = log2 C(N,N) = 0`, so O2' gives `K^t(all-ones) <= O(N^2 log N / t)` and `<= O(log N)` at `t >= N^2`. Indeed `K(all-ones) = O(log N)` (write N in binary, print N ones), so the bound holds and is tight at the top branch. **Consistent.** For `K = N/2`, `OPT = N - O(1)` and the bound is `~N`.

**(d) t = N (the bottom of the domain).** `b = 1`, `m = N`, overhead `O(N log N)`, decode `O(N) = t`. The bound `OPT + O(N log N)` is worse than the trivial `N + O(1)` - i.e. **vacuous**. That is correct and expected: by W4 the running time can never be below the output length, so at `t = N` there is nothing to gain. Note `b = floor(t/N) = 1 >= 1` exactly at `t = N`; for `t < N`, `b = 0` and the formula is undefined, which is why the domain is stated as `N <= t`. **Consistent, and the domain restriction is necessary, not cosmetic.**

**(e) Against the uniform bound.** For a uniformly random N-bit x, `K^t(x) >= K(x) >= N - O(1)` (H3, H2). O2' says something strictly below N only when `OPT + overhead < N`, i.e. `N - H(q)N > overhead` for a q=1/2-eps string - the bias condition. At `t = N^2` that is `Theta(eps^2 N) > O(log N)`, a genuine (non-vacuous) requirement. **Consistent, and exactly where the bound has content.**

**Item 1 result: PASS at t = N^2, PASS at large t, PASS at K = N, vacuous (correctly) at t = N.**

---

### Item 2 - Does it ever violate a must-hold fact?

The must-holds: (M1) `K(x) <= K^t(x)` for every x; (M2) `K^t` non-increasing in t; (M3) `K^t(x) <= N + O(1)` for `t >= (1+o(1)) N`.

- **(M1).** RHS `= OPT + overhead`. For `t <= N^2`, `overhead >= c log N` (since `N^2 log N / t >= log N`), and for `t >= N^2`, `overhead = O(log N)`. So in both regimes `RHS >= OPT + c' log N >= K(x)` by (E2). O2' therefore **never claims `K^t(x) < K(x)`**. No refusal.
- **(M2).** The RHS `OPT + O(N^2 log N / t)` is non-increasing in t, and constant for `t >= N^2`, matching `K^t`'s monotonicity. No violation. (A bound that *increased* with t would be suspect; it does not.)
- **(M3).** At `t >= N^2`, RHS `= OPT + O(log N) <= N + O(log N)`, which is M3's trivial bound `|x| + c` up to the constant. No violation.

**Item 2 result: PASS. The bound is never below a must-hold lower bound, so it is not REFUSED.**

---

### Item 3 - Is the decoding cost `O(N^2 log N / t)` consistent with the time budget t?

Separate the two quantities: the **overhead** `O(N log N / b)` is description length; the **decode** is `O(N b)` steps and must satisfy `O(N b) <= t`.

- With `b = floor(t/N)`: `N b <= t`. So `O(N b) <= c_dec t` for the constant `c_dec` of the unranking routine. **Strictly**, one needs `b = floor(t/(c_dec N))`, not `floor(t/N)`: the constant must be divided out. This is a constant-factor correction, not a structural error - it changes the overhead by a factor `c_dec` and the threshold `b = N` is reached at `t = c_dec N^2` instead of `N^2`. **GAP (small, fixable).**
- The decoder must also know `N, K, b`: `O(log N)` bits, absorbed in the overhead. Fine.
- The unranking of a K_j-subset of a b-set is `O(b^2)` (W5, W2 both state decoding is polynomial in the block size; the `O(N^2)` full decode is W1's "about O(N^2)"). `m` blocks gives `O(N b)`. Fine.
- Cross-check: at `t = N^{4/3}`, `b = N^{1/3}`, decode `O(N^{4/3}) = t` and overhead `O(N^{2/3} log N)` - the exact parameters of W5/H1's local-decode setting, with the per-query decode `O(b^2)` there replaced by a whole-string decode `O(N b)`. Both fit.

**Item 3 result: PASS up to the constant in b (GAP: `b = floor(t/(c_dec N))`).**

---

### Item 4 - The exact bias condition at the endpoints

The condition is `Theta(eps^2 N) > overhead` (from `H(q)N + overhead < N`, `H(1/2-eps) = 1 - Theta(eps^2)`), i.e. `eps > Omega(sqrt(overhead/N))`.

| t | b | overhead | threshold `eps >` |
|---|---|---|---|
| N | 1 | O(N log N) | `Omega(sqrt(log N))` - **vacuous** (eps <= 1/2) |
| N^{4/3} | N^{1/3} | O(N^{2/3} log N) | `Omega(N^{-1/6} (log N)^{1/2})` |
| N^2 | N | O(log N) | `Omega(N^{-1/2} (log N)^{1/2})` |

**Against Golovnev's `N^{-1/6}` at `t = N^{4/3}`.** At `t = N^{4/3}` the block size is `b = N^{1/3}` - *exactly* Golovnev's choice - so O2' at that t is literally H1's description bound `OPT + O(N log N/b)`. The threshold is `N^{-1/6}(log N)^{1/2}`, i.e. Golovnev's `N^{-1/6}` **up to the factor `(log N)^{1/2}`**. The factor is exactly the `log N` in `O(N log N / b)`: the source itself states the encoding as `OPT + O(N log N/b)` and then writes `OPT + O(N^{2/3})` at `b = N^{1/3}`, dropping that log. So O2' **inherits the source's log bookkeeping**; the `(log N)^{1/2}` discrepancy is not new to O2' and is not evidence against it in particular. **Partially matches: `N^{-1/6}` modulo the source's own log.**

**Item 4 result: GAP (the `(log N)^{1/2}` factor), inherited from W5's stated overhead.**

---

### Item 5 - Refute, confirm, or leave open

- **Refute?** No. No must-hold fact is violated (item 2); the extremes are consistent (item 1); the decode fits the budget (item 3). It cannot be refused.
- **Confirm?** The *bound* (the inequality) is correct: it is a valid upper bound for every x with K ones, at every `t >= N`, by the construction plus (E1)+(E2). The *threshold* is correct only up to the log factor at `t = N^{4/3}` (item 4), and the decode constant in `b` is off by `c_dec` (item 3).
- **Leave open?** The literature status: no source read states O2' (W1-W5), so its priority and whether a sharper version exists are open. This is a search that found nothing, not a proof of absence (Fig 8 :39-40).

---

## VERDICT

**O2' CHECKED: CONFIRMED at the extremes and as a valid upper bound; not REFUSED. Two small GAPs, neither structural: the bias threshold at t = N^{4/3} is N^{-1/6}(log N)^{1/2} rather than Golovnev's N^{-1/6} (the source's own log), and b should be floor(t/(c_dec N)) rather than floor(t/N). Literature status: OPEN (not found, not absent).**

Per item:

1. **Extremes: PASS.** t = N^2 continuous with the t >= N^2 branch and equal to the trivial index bound; large t consistent with `K^t -> K`; K = N gives `O(log N)` matching `K(all-ones) = O(log N)`; t = N is correctly vacuous; and the domain `t >= N` is necessary (W4: runtime is never below output length).
2. **Must-hold: PASS.** The RHS is always `>= K(x)` (by E2), so it never claims `K^t < K`; it is monotone non-increasing in t; and it respects `K^t <= N + O(1)`. No refusal.
3. **Decoding vs budget: PASS with a constant.** Total decode `O(N b) <= t` holds by construction; the constant in the unranking routine requires `b = floor(t/(c_dec N))`.
4. **Bias endpoints: GAP.** Vacuous at t = N; `Omega(N^{-1/2}(log N)^{1/2})` at t = N^2; `N^{-1/6}(log N)^{1/2}` at t = N^{4/3} - Golovnev's `N^{-1/6}` up to the `(log N)^{1/2}` that the source's own `O(N log N/b)` carries.
5. **Disposition: CONFIRMED with GAPs, OPEN in the literature.**

**What it means for O2'.** O2' survives the independent check as a derivation: it is a correct, per-string upper bound on K^t, non-trivial only for `t >= N` and genuinely useful only for `t >> N`, and it coincides at `t = N^{4/3}` with the KT compression's description bound at the same block size `N^{1/3}`. It is the same instrument (Fig 6 :32), read in one currency (Fig 12 :125-126), with time ordering rather than spent (Fig 14 :32-33) - a one-instrument reading, not the cost-open composition (Fig 14 :151-152). It does **not** establish a K^t gap below N unless eps exceeds the threshold, and it attempts no lower bound. Its remaining exposure is exactly three things: the `(log N)^{1/2}` in the threshold (a bookkeeping GAP shared with the source), the decode constant in b, and whether any source already states it (a search that found nothing, Fig 8 :39-40). None of the three is a refutation.

**Cost if wrong:** the corridor would bank a threshold `N^{-1/6}` where the derivation gives `N^{-1/6}(log N)^{1/2}` - an overstatement of the compression's strength by a `sqrt(log N)` factor - and would treat a one-instrument reading as an independent witness of KT's (Fig 14 :160). **Undoable:** yes - a reading, not a record edit. **Reversed by** any one of:
- a source stating (or refuting) the K^t compression for bounded-weight strings at fixed t;
- a sharper block encoding whose overhead is `O(N/b)` rather than `O(N log N/b)`, which would close the log GAP;
- a proof that the whole-string decode cannot fit polynomial t, or a measure separation showing K^t does not compress biased strings (a reversal of O2');
- a re-reading of W5 section 7 showing its `O(N^{2/3})` is exact (no hidden log), which would make the GAP O2'-specific rather than shared.

None is in the sources read. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

Read this session:

- Lu, Z., Oliveira, I. C., Zimand, M., "Optimal Coding Theorems in Time-Bounded Kolmogorov Complexity", ICALP 2022 (LIPIcs 229), 92:1-92:21. Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol229-icalp2022/LIPIcs.ICALP.2022.92/LIPIcs.ICALP.2022.92.pdf> (definition of K^t; section 2.3).
- Goldberg, H., Kabanets, V., "Improved Learning from Kolmogorov Complexity", CCC 2023 (LIPIcs 264), 12:1-12:2x. Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.12/LIPIcs.CCC.2023.12.pdf> (Definition 8, KT; the K^t-vs-KT remark; the combinatorial-number-system encode/decode in poly time).
- Hu, J., Lu, Z., Oliveira, I. C., "Equivalence Between Coding and Complexity Lower Bounds", ICALP 2026 (LIPIcs 374), 110. Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.110/LIPIcs.ICALP.2026.110.html> (abstract; the optimal-coding status for K, pK^t, K^t).
- " Cryptography from Sublinear-Time Average-Case Hardness of Time-Bounded Kolmogorov Complexity", ECCC TR21-055. Read at <https://eccc.weizmann.ac.il/report/2021/055/download/> (introduction, global-vs-local compression footnote; Fact 2.1).
- Golovnev, A., Ilango, R., Impagliazzo, R., Kabanets, V., Kolokolova, A., Tal, A., "AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15. Abstract read at <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2019.66>; section 7 is **carried** from `loop_kt_compression.md` W1, not re-opened.

Checked against, read in the previous loop (not re-opened here): `PvNP-Lean/papers/loop_kt_compression.md` (the O2' derivation, H1-H7, W1-W5). Limaye et al., arXiv:1809.04092, and Ronneburger are cited inside W1/W2 and were not opened directly.

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22, :25-27; Fig 2 :31, :40-41; Fig 4 :22, :27-31; Fig 5 :18; Fig 6 :32; Fig 8 :37, :39-40; Fig 9 :21-22, :27-28, :57, :60; Fig 12 :125-126, :130; Fig 13 :36; Fig 14 :32-33, :151-152, :160).
