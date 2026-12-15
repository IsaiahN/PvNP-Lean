# LOOP: THE K^t COMPRESSION BOUND FOR BIASED STRINGS

Read-only loop, one file written (this one). No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read, derived from definitions, or marked as owed. Every "cannot" is a figure line or a named reading. Per-object readings are kept apart and never averaged: KT, Kt, K^t, K, and the random-string sets R_KT, R_Kt, R_{K^t} are read one at a time.

---

## QUESTION

This is the smallest live piece (O2) of the AC0[p] room (`loop_mktp_ac0p.md`, Run 1469). That loop found the coin-problem mechanism is the one measure-structural route to MK^tP not in AC0[p], and named O2: **a K^t compression bound for biased strings** - the analogue of the KT result `KT <= H(q)N + O(N^{2/3})` [Golovnev et al., ICALP 2019, section 7], against `KT >= N` for uniform strings, at bias `N^{-1/6}`.

The question: **is there a K^t version of that compression bound?**

Sub-questions:
1. State the KT compression bound precisely and how it is proved (optimal subset encoding + local decoding).
2. What is the K^t analogue - what would "compression for biased strings" mean for K^t?
3. Does the proof mechanism survive the time bound (where does it break - the symmetry of information)?
4. If it held, what would it give (MK^tP not in AC0[p] via the coin problem)?
5. What is the smallest further piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"; Fig 9 :27-28 "describe it before you go looking, or any frame you pick will seem to fit"): *the excess of a biased string's K^t over its information-theoretic optimum, as a function of the fixed time parameter t.*

- **Arity.** Five places, not two: the **measure** (K^t, with t a parameter), the **string class** (N bits, K ones, bias ε), the **decoder** (the program that turns an optimal index into x, and the time it takes), the **threshold** s of the language MK^tP, and the **circuit class** AC0[p]. A statement about one is not a statement about the others (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence.").

- **Symmetry.** Not symmetric. Compression is an upper bound on a measure; the measure inequalities run one way: `K(x) <= K^t(x)`, and for a common time bound `K^t(x) <= Kt(x) <= K^t(x) + log t + O(1)` (carried, `loop_mktp_ac0p.md` H7), `Kt(x) <= KT(x)`. The language MK^tP **shrinks** as t grows (fewer strings have K^t <= s), which is the asymmetry that matters here: the same proof read at two t is two different objects.

- **Scale.** The seat is the **decoder** (a program and its runtime); the level is the **measure** (one language per time bound t); the game is **one string x** with its threshold; the lineage is the **instrument** (the combinatorial number system and the block partition).

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| K^t / MK^tP | whole-string program p; time parameter t | bits `\|p\|` | U, whole-string model; `U(p) = x` in t steps |
| biased strings | N, K, bias ε | the gap `N - H(q)N = Θ(ε²N)` | the subset count `(N choose K)` |
| the decoder | the combinatorial-number-system decoder; the block partition b | steps `T_dec = poly(N)` (≈ N² full decode) | `t >= T_dec` |
| the coin problem | two distributions (uniform, (1/2−ε)-biased) | the distinguishing advantage | Theorem 2.6 (Limaye et al.) |
| AC0[p] | AND/OR/NOT/MOD_p gates | size, depth | Razborov–Smolensky |
| the proof | the compression lemma; the uniform-string lower bound | the gap at the threshold s | the threshold s |

**Partition or union?** A **union** of overlapping conditions. By Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound" - unbundle before searching: the compression, the uniform lower bound, the transfer to MK^tP, the circuit class, and the t-regime are read separately.

**Order by dependency** (Fig 3): definitions and measure inequalities -> the subset encoding -> the decoder and its time -> the compression -> the uniform lower bound -> the transfer -> the circuit lower bound. Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - Two currencies, and they do not add

Fig 12 :125 "A composition costs in two currencies, and they do not add."
Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."
Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it."

-> **Strain test.** KT prices bits **and** actions (`|d| + t`); K^t prices bits only (`|p|`), with t a parameter of the language. The K^t compression is a statement wholly inside the description currency, so it may drop the action term that KT's proof must pay - and that is exactly what local decoding was for. Verdict: the K^t reading is *cheaper*, not blocked. Corroborated by T2.

### T2 - Time can be spent or it can order

Fig 14 :32-33 "Time is one indivisible term whose uses span both columns: it can both be spent and can order - the term is not the obstacle; the pass is (R14-1)."

-> **Strain test.** In KT, time is *spent* (t enters the cost). In K^t, time *orders* (t is a bound, a parameter of the threshold). Same term, different use - the figure says the term is not the obstacle, the pass is. So "does the mechanism survive the time bound" is a question about which use of time is being made, and the K^t reading uses the ordering one. Verdict: the figure licenses reading the same instrument under the other use of time.

### T3 - The instrument is improved from one already returning something

Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."

-> **Strain test.** The KT subset encoding *is* an instrument already returning something (W1). The K^t version is the same instrument at the adjacent reading, not a new instrument imported from another frame. Verdict: this is a sharpening, and the figure says sharpenings come from what already returns; it does not license inventing one.

### T4 - The membrane: a method crosses, a recording does not

Fig 4 :22 "Only methods cross up. Only head starts come down."
Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."
Fig 4 :27 "The transform between scales loses information, and that is the point."
Fig 4 :28 "Going up throws away detail; that is what makes the result reapplicable. But it means the trip is not reversible, and something carried up and brought back down will not match what was sent."
Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
Fig 4 :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

-> **Strain test.** The subset-encoding *method* crosses to K^t; the *recording* of KT's proof (its `O(N^{2/3})` overhead, which is the price of a per-query t) does not. The round-trip gap between the two readings is exactly `O(N^{2/3}) vs O(log N)` overhead. Verdict: a method crosses, and the gap must be reported, not assumed zero.

### T5 - Per object, never averaged

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

-> KT, Kt, K^t and K are read separately; the bias thresholds `N^{-1/6}` (KT) and the K^t thresholds below are per-measure and are never averaged.

### T6 - A search that found nothing is not a proof of absence

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
Fig 9 :18-20 "φ* out of reach: nothing inside can prove that / the witness is always imported / -> \"it is not in here\" cannot be proved from inside"

-> **Strain test.** "No source I read states the K^t compression" is a search that found nothing. It is not a proof that the compression is absent from the literature, and it is not a proof that it fails. The verdict below must say which one it is.

### T7 - Agreement between two readings is one evidence pool

Fig 2 :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 14 :160 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."
Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."

-> **Strain test.** A K^t compression obtained by replaying KT's would be one evidence pool, not a second witness. Since the K^t version reuses the *same* subset-encoding instrument, whatever it buys is a derived reading. Verdict: a warning about what the rung buys, not a prohibition.

### T8 - A filter for the budget, a witness for the verdict

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

-> AC0[p] non-membership is a rung, not a ceiling. The compression lemma is not the lower bound, and this loop stops at the compression.

### T9 - The cost-open two-reading composition, and why this is not it

Fig 14 :139-140 "constructivity and largeness are complementary; the universal reader cannot read the protected target"
Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

-> **Strain test.** A K^t argument that held the KT reading (local decoding, action cost paid) and the K^t reading (whole-string, action cost dropped) *in one pass at preserved cost* would be the R14-1 composition. What is derived below does the opposite: it **drops** the action cost rather than preserving it. So it is a one-instrument reading, not the duality-ending composition. Verdict: legitimate, and weaker than the composition the figure calls cost-open.

### Where the Tether is silent

No figure line names a Kolmogorov measure, a subset encoding, a decoder, a bias, or a coin problem. The figures govern the **shape** (a method crossing a membrane, a gap measured, two currencies kept apart, time spent vs time ordering) and the **price**. Which compression reaches K^t at which t is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Five sources were read this session (three web searches were used). Each with authors, venue, year; quotations are from the extracted text I read.

### W1 - Golovnev, Ilango, Impagliazzo, Kabanets, Kolokolova, Tal: the KT compression, in full

"AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15. Read at the LIPIcs PDF (text extracted), section 7 in full and section 2.3.

- The measure: "The KT complexity of a string x∈{0, 1}N is defined as the min{|d| + t|∀ 0 ≤i≤N + 1 Ud(i) = xi in at most t steps}".
- The optimal subset encoding: "As there are exactly (N K) such subsets, the minimal bit complexity to represent any one of such subsets is OPT = log2 (N K)." and "Such an information-theoretically optimal encoding of K-size subsets of the N-size universe is known, and is achieved by using the combinatorial number system".
- The decoder: "The running time of such a decoding algorithm is clearly poly(N), and can be shown to be about O(N2)."
- Why local decoding: "The problem with this is that the runtime to do a complete decoding of d into x is more than N, which is too much. However, the decoding we do is global, recovering all bits xi simultaneously, whereas we just need to give a local decoding algorithm: given i, recover xi."
- The block encoding: "Overall, the encoding size is OPT + O(N log N/b)."
- The block decode: "As discussed earlier, the decoding runs in time about O(b2)."
- The rate: "To keep the KT complexity of x low, we choose b to be N1/3. Then the KT complexity of x is at most OPT + O(N2/3)."
- Against uniform: "which is the lower bound on the KT complexity of a uniformly random N-bit string."
- The bias arithmetic: "We get that for such a biased string, its KT complexity is at most log2 (N K) + O(N2/3) ≈H(q) ·N + O(N2/3)" and "Thus, to have the KT complexity of a typical q-biased N-bit string to be strictly less than N, we need N ·O(ϵ2) −O(N2/3) > 0, which implies that we need ϵ> Ω(N−1/6)."
- The coin problem: "Let A be a boolean function that distinguishes, with constant distinguishing probability, between n-bit uniformly random strings, and n-bit strings sampled so that each bit is independently set to 1 with probability 1/2 −ϵ (and to 0 otherwise). Then any depth d AC0[p] circuit computing A must have size at least exp(Ω((1/ϵ)1/(d-1)))." (Theorem 2.6, credited to Limaye, Sreenivasaiah, Srinivasan, Tripathi, Venkitesh, arXiv 1809.04092.)

Reads: the proof has exactly three parts - (i) the optimal index of the K-subset, (ii) **local** decoding because t is charged per query, (iii) the block/pointer overhead traded against the decode time. Part (ii) exists only because of (iii): the cost is `|d| + t`, so a query must be cheap.

### W2 - Hirahara: symmetry of information for time-bounded complexity is a hypothesis

"Symmetry of Information from Meta-Complexity", CCC 2022 (LIPIcs 234), 26:1-26:41. Read at the LIPIcs PDF (text extracted), introduction and Definition 1.1.

- Definition 1.1: "Symmetry of information for time-bounded Kolmogorov complexity (SoI) refers to the following hypothesis: There exists a polynomial p such that for any strings x∈{0, 1}∗ and y∈{0, 1}∗, for every t≥|x| + |y|, Kp(t)(x|y) + Kp(t)(y) − log p(t) ≤ Kt(x,y)."
- The trivial direction: "Note that Kt(x,y) ≤ Kt/4(y | x) + Kt/4(x) + O(1) unconditionally holds for all large t because strings x and y can be computed by running a program of length Kt/4(x) that outputs x in time t/4 and a program of length Kt/4(y|x) that takes x as input and outputs y in time t/4."
- The history: "In 1992, Longpré and Watanabe [58] showed that P = NP implies SoI, and that SoI implies the non-existence of one-way functions."
- Theorem 1.2: "If DistNP ⊆ AvgP, then SoI holds."
- The failure for Kt: "Ronneburger [66] proved that symmetry of information for Levin's Kt-complexity does not hold."
- The state: "providing an exact characterization of SoI remains elusive. In fact, it has been a long-standing open question to improve the results of [58] over the last three decades."

Reads: SoI is the **conditional** form's inequality (x given y plus y against the joint). The trivial direction always holds; the reverse is the hypothesis. It is known under average-case easiness of NP, not unconditionally, and it fails unconditionally for Kt.

### W3 - Lu, Oliveira, Zimand: at a fixed time bound the optimal coding theorem exists

"Optimal Coding Theorems in Time-Bounded Kolmogorov Complexity", arXiv:2204.08312 (2022), ICALP 2022. Read at the Warwick PDF (text extracted), abstract and section 5.1.

- pKt: "pKt(x) = min{k : Pr_{w~{0,1}^{t(|x|)}}[∃M ∈ {0,1}^k, M(w) outputs x within t(|x|) steps] ≥ 2/3}" and "(Recall that here the time bound t is fixed, as opposed to rKt, where a log t term is added to the description length.)"
- Theorem 5: "Suppose there is a randomized algorithm A for sampling strings such that A(1n) runs in time T (n) ≥ n and outputs a string x ∈ {0, 1}n with probability at least δ > 0. Then pKt(x) = log(1/δ) + O(log T (n)), where t(n) = poly(T (n)) and the constant behind the O(·) depends on |A| and is independent of the remaining parameters."
- The contrast: "We observe the existence of an optimal coding theorem for pKt" and, for the charged measure, "Under a hypothesis about the security of cryptographic pseudorandom generators, we show that no efficient coding theorem can achieve a bound of the form rKt(x) ≤ (2 − o(1)) · log(1/δ) + poly(log n)."

Reads: when the time bound is fixed rather than charged, the optimal coding theorem is available unconditionally; when time is charged (rKt), exact optimality is not. This is the coding-theorem reading of the same structural fact T1/T2 name.

### W4 - Lu, Oliveira: the MKtP lower bound that is open is against P, not AC0[p]

"Theory and Applications of Probabilistic Kolmogorov Complexity" (survey), downloaded from the Warwick page. Read around the MKtP discussion.

- "Curiously, establishing an analogous lower bound for MKtP remains a notorious open problem (see, e.g., [ABK+06]). Here MKtP refers to the problem of deciding, given a string x and a positive integer s, whether Kt(x) ≤ s. While it is believed that MKtP ∉ P, we currently only know how to resolve the randomised version of the problem."

Reads: the "open problem" is MKtP against **P** (and its randomised version), **not** against AC0[p]. This is a different object from the AC0[p] room and must not be averaged with it.

### W5 - Allender, Gouwar, Hirahara, Robelle: the projection route is stated for MKTP

"Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212). Read at the Rutgers PDF (text extracted).

- Theorem 39: "MKTP is hard for co-NISZKL under nonuniform ≤AC0 m reductions."
- Corollary 41: "MKTP is hard for co-NISZKL under nonuniform ≤proj m reductions."
- Corollary 42: "MKTP does not have THRESHOLD∘MAJORITY circuits of size 2^{n^{o(1)}}."

Reads: the projection instrument is stated for MKTP; no K^t statement appears in this paper.

**Not opened this session (carried from `loop_mktp_ac0p.md`):** Allender's LATA 2020 survey; Kabanets-Kolokolova (chain rules, ECCC TR25-089). Their content is used only where the AC0[p] loop quotes them, and is marked carried.

---

## TRIANGULATE

**Figures' verdict (triangulated).** The compression is a statement in one currency, and the K^t reading may drop the action term (T1, T2); it is a *method* crossing a membrane with a measured gap (T4); it is a sharpening of an instrument already returning something (T3); whatever it buys is one evidence pool with KT's (T7); a search that found nothing is not a proof of absence (T6); and the rung is a filter, not a verdict (T8). The figures do not forbid the K^t compression, and they do not supply it.

**World: corroborates the shape, silent on the specific bound.**

| figure claim | world source | match |
|---|---|---|
| a compression is a description-currency statement; time as a bound is not charged | W1 (KT = `\|d\|+t`), W3 (pKt: "the time bound t is fixed") | corroborates |
| at a fixed time bound the optimal coding theorem is available | W3 Theorem 5 | corroborates |
| when time is charged, exact optimality is not available | W1 (local decoding, `O(N^{2/3})` overhead), W3 (rKt 2-factor, conditional lower bound) | corroborates |
| the conditional form is a hypothesis, not a theorem | W2 Definition 1.1, Theorem 1.2 | corroborates |
| the specific K^t compression for biased strings | none | **silent** |
| a K^t circuit lower bound at polynomial t | none (W5 states the projection route for MKTP only; W4's open problem is against P) | **silent** |

**No conflict.** No source read contradicts the K^t compression; none states it either.

**Single-source.** The KT compression (W1 alone); SoI's conditional status (W2 alone); the pKt optimal coding theorem (W3 alone).

---

## THE LEGO LIST

**HELD** = met as stated, with the source or derivation. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD

- **H1 - The KT compression bound (W1, section 7).** For every x in {0,1}^N with K ones: `KT(x) <= log2(N choose K) + O(N^{2/3})`, with b = N^{1/3}, encoding `OPT + O(N log N/b)`, per-query local decode `O(b^2)`.
- **H2 - The KT uniform lower bound (W1).** `KT(x) >= N` for a uniformly random N-bit x.
- **H3 - The K^t definitional sandwich.** `K(x) <= K^t(x)` for every x (a K^t program is a K program: the min ranges over a subset), and, for a common time bound, `K^t(x) <= Kt(x) <= K^t(x) + log t + O(1)` (carried, `loop_mktp_ac0p.md` H7). Per object.
- **H4 - The subset index is exactly optimal and poly-time decodable (W1).** There are exactly `(N choose K)` strings with K ones, so `OPT = log2(N choose K)`; the combinatorial number system attains it, and decoding is `poly(N)` (about `O(N^2)`).
- **H5 - The coin problem's lower bound (W1, Theorem 2.6, quoting Limaye et al. 2018).** Depth-d AC0[p] circuits distinguishing uniform from `(1/2 - eps)`-biased need size `exp(Omega((1/eps)^{1/(d-1)}))`.
- **H6 - SoI for time-bounded K is conditional (W2).** It holds if `DistNP ⊆ AvgP` (W2 Theorem 1.2); it implies no one-way functions (W2, quoting Longpré-Watanabe); Kt's SoI fails unconditionally (Ronneburger, quoted in W2). It is not known unconditionally.
- **H7 - The optimal coding theorem at fixed time bound (W3 Theorem 5).** For pKt, a sampler running in time T that outputs x with probability δ gives `pKt(x) = log(1/δ) + O(log T)`; for rKt the 2-factor optimality is conditional.

### OWED (named, not proven in a source; no lower bound attempted)

- **O2' - The K^t compression at a fixed t, as a family.** Derived here from H3, H4 and W1's block argument, replacing W1's per-query local decoder by a decoder that prints the whole string within t. With block size b = min(N, floor(t/N)) (so the total decode `(N/b)·O(b^2) = O(Nb) <= t`):
  - for `N <= t <= N^2`: `K^t(x) <= log2(N choose K) + O(N^2 log N / t)`;
  - for `t >= N^2` (full decode, b = N): `K^t(x) <= log2(N choose K) + O(log N)`.
  The coin problem's bias condition `Θ(eps^2 N) > overhead` then reads `eps > Omega((N log N / t)^{1/2})` for `t <= N^2`, and `eps > Omega((log N / N)^{1/2})` at `t >= N^2`; at `t = N^{4/3}` this is Golovnev's `N^{-1/6}` up to the log factor. **No source read states this**, and the loop does not bank it: a later run should check the decoder's arithmetic and the constant t. It is the same instrument (H4), with W1's part (ii) removed because t is a parameter (T1, T2).
- **O1 - MK^tP not in AC0[p]** at a fixed polynomial t. The transfer step is a circuit lower bound; **not attempted here**.
- **O_dec - the exact total-decode time `T_dec`** of the full decoder (W1 gives "about O(N2)"), and hence the smallest t at which the compression is non-trivial. A finite arithmetic check, not a lower bound.

### UNREACHABLE (named reading)

- **U1 - MK^tP not in AC0[p] by replaying MKTP's projection-hardness through the held reduction `MK^tP -> MKtP`.** Under Fig 4 :22-24, Fig 6 :23 ("No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."), Fig 14 :58. Carried from the AC0[p] loop (U1 there).
- **U2 - deriving the K^t compression from the chain rule without assuming SoI.** Under W2 Definition 1.1 and Fig 8 :39-40, Fig 14 :152. The compression, where it exists, is unconditional and does not pass through SoI; a route that needs SoI would need `DistNP ⊆ AvgP` (W2 Theorem 1.2) first.
- **U3 - treating the K^t compression as an independent witness of KT's.** Under Fig 14 :160 and Fig 13 :36: same instrument, one evidence pool.

### GAP

- **G1 - the t-regime.** At `t < N` no program can even print N bits; between N and N^2 the block cost dominates; at `t >= N^2` it is `O(log N)`. MK^tP shrinks as t grows and at exponential t equals MKP (carried, `loop_mktp_ac0p.md` H6). Which t is the honest target is not settled by any source read (carried G4).
- **G2 - whether O2' is already in the literature.** Three searches were used; none of the five sources states it. Not found is not absent (Fig 8 :39-40).
- **G3 - `T_dec` exactly** (W1 says "about O(N2)").
- **G4 - the survey's inline symbols** (carried from `loop_mktp_ac0p.md` G5); not re-verified here.

---

## VERDICT

**1. The KT compression bound, precisely, and how it is proved.**
For x in {0,1}^N with K ones, `KT(x) <= log2(N choose K) + O(N^{2/3})`, while a uniformly random x has `KT(x) >= N` (W1). The proof is three steps: (i) index the K-subset optimally - exactly `(N choose K)` subsets, so `OPT = log2(N choose K)` bits, attained by the combinatorial number system and decodable in poly(N) time; (ii) because KT charges the query time, partition x into blocks of size b, encode each block optimally and store its index and its K_j, with a pointer table - total size `OPT + O(N log N/b)`; (iii) decode only the block containing a queried bit, at `O(b^2)` per query, and choose `b = N^{1/3}` so that the description overhead `O(N log N/b)` and the action cost `O(b^2)` balance at `O(N^{2/3})`. The bias threshold follows from `H(q)N + O(N^{2/3}) < N`, i.e. `eps > Omega(N^{-1/6})`.

**2. What the K^t analogue would mean.**
For K^t the witness is a whole-string program and t is a fixed parameter of the language, so "compression for biased strings" means: a program of length `log2(N choose K) + o(N)` that prints x within t steps, for every x with K ones - i.e. `K^t(x) <= N - omega(1)` for a typical `eps`-biased x, equivalently a K^t gap of `Theta(eps^2 N)` against uniform strings (whose K^t is at least `N - O(1)`, since K^t >= K, H3).

**3. Does the mechanism survive the time bound? Where does it break?**
- It survives, and it gets cheaper. The KT-specific parts are (i) the optimal index, (ii) local decoding, (iii) paying t. Part (i) is unchanged; part (iii) becomes a parameter; and with (iii) gone, (ii) is not needed - the decoder may print the whole string, provided the total time `O(Nb)` fits in t. This is the reading of T1/T2 and it is corroborated by W3 (at a fixed time bound the optimal coding theorem exists).
- What the time bound does impose is a per-t statement: the compression is a family indexed by t (O2'), non-trivial only for `t >= N` and best at `t >= N^2`, and MK^tP shrinks as t grows. This is where the time regime, not the measure, is the constraint (G1).
- **The symmetry of information is not where it breaks.** SoI is the inequality for the *conditional* form, `K^t(x|y) + K^t(y) <= K^t(x,y) + log`, and it is precisely a hypothesis (W2 Definition 1.1): the trivial direction `Kt(x,y) <= Kt(x|y) + Kt(y) + O(1)` always holds, the reverse is known only if `DistNP ⊆ AvgP` (W2 Theorem 1.2), and it fails unconditionally for Kt (Ronneburger, quoted in W2). The biased-string compression is unconditional and never invokes the chain rule, so it does not pass through SoI. SoI would be the wall for a *conditional* compression (compress x given y); for the coin problem it is not.

**4. If it held, what it would give.**
This is the shape the mechanism would have, reported and not proved: at a fixed t, MK^tP (threshold s between `H(q)N + O(N log N/t)` and `N - O(1)`) would distinguish the `eps`-coin problem, and by Theorem 2.6 (H5) any depth-d AC0[p] circuit for MK^tP would need size `exp(Omega((1/eps)^{1/(d-1)})) = exp(Omega((t/(N log N))^{1/(2(d-1))}))` - at `t = N^{4/3}` the same `exp(Omega(N^{1/(6(d-1))}))` as MKTP, at `t = N^2` the stronger `exp(Omega(N^{1/(2(d-1))}))`. The loop does not attempt the lower bound and does not claim it holds; what it reports is that the compression side of it is the cheap side.

**5. The smallest further piece.**
Unbundled (Fig 9 :54-58): the compression (O2'), the uniform lower bound (H3/H2), the transfer (O1), the t-regime (G1).
- Already returning something: the KT instrument (H1) and the fixed-time-bound optimal coding theorem (H7).
- Smallest live piece: **O2' at a fixed t**, with `T_dec` pinned (O_dec). It is smaller than O1 because it is the same instrument with one of its three KT-specific costs removed, and it is not a lower bound.
- The rung: **O1**. The ceiling: MK^tP not in P, unreachable from inside (carried from `loop_mktp_ac0p.md` U4).

**Cost if wrong:** the corridor would treat the K^t compression as an import when it is the same instrument, and would misplace the AC0[p] rung. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- a source stating the K^t compression for biased strings at fixed t (G2), which would move O2' to HELD;
- a source or proof showing the total decode cannot fit a polynomial t, or a measure separation showing K^t does not compress biased strings (a reversal of O2');
- a proof of MK^tP not in AC0[p] by any route (O1);
- a proof that the coin-problem mechanism cannot reach K^t (a separation of the measures under weak reductions);
- a re-verification of the survey's symbols (G4) showing the non-carrying sentence is about a different pair.

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

Read this loop (each downloaded and its text extracted this session):

- Golovnev, A., Ilango, R., Impagliazzo, R., Kabanets, V., Kolokolova, A., Tal, A., "AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15. Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.66/LIPIcs.ICALP.2019.66.pdf> (section 2.3, Theorem 2.6; section 7 in full).
- Hirahara, S., "Symmetry of Information from Meta-Complexity", CCC 2022 (LIPIcs 234), 26:1-26:41. Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol234-ccc2022/LIPIcs.CCC.2022.26/LIPIcs.CCC.2022.26.pdf> (introduction; Definition 1.1; Theorems 1.2, 1.3; the Kt/Kt-failure remarks).
- Lu, Z., Oliveira, I. C., Zimand, M., "Optimal Coding Theorems in Time-Bounded Kolmogorov Complexity", arXiv:2204.08312 (2022), ICALP 2022. Read at <https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/LOZ22.pdf> (abstract; section 1.1; Theorem 5 in section 5.1).
- Lu, Z., Oliveira, I. C., "Theory and Applications of Probabilistic Kolmogorov Complexity" (survey). Read at <https://www.dcs.warwick.ac.uk/~igorcarb/documents/papers/LO22.pdf> (the MKtP discussion).
- Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212). Read at <https://www.cs.rutgers.edu/~allender/papers/niszkl.pdf> (Theorem 39; Corollaries 41, 42).

Read earlier, carried here as context (not re-opened this session):

- Allender, E., "The New Complexity Landscape Around Circuit Minimization", LATA 2020 (LNCS 12038), 3-16 - via `loop_mktp_ac0p.md` (Table 1; Theorem 1; the Kt-immunity paragraph).
- Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089; STOC 2026 - via `loop_mktp_ac0p.md` (worst-case complexity of MK^tP unknown).
- Allender, E., Hirahara, S., "New Insights on the (Non)-Hardness of Circuit Minimization and Related Problems", MFCS 2017; ACM Trans. Comput. Theory 11(4) 2019 - via `loop_mktp_ac0p.md` (Theorem 9; Corollary 10).
- Limaye, N., Sreenivasaiah, K., Srinivasan, S., Tripathi, U., Venkitesh, S., "The Coin Problem in Constant Depth: Sample Complexity and Parity Gates", arXiv:1809.04092 - cited inside W1 (Theorem 2.6), not opened directly.
- Razborov, A., 1987, and Smolensky, R., 1987 - the AC0[p] lower bounds, cited inside W1, not opened directly.
- Ronneburger, D., the failure of symmetry of information for Kt - quoted inside W2, not opened directly.

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :31, :40-41; Fig 3; Fig 4 :20-24, :27-31; Fig 5 :45; Fig 6 :23, :26, :32-35; Fig 8 :37, :39-40; Fig 9 :18-22, :27-28, :54-60; Fig 12 :94, :100-101, :107-110, :125-126, :130; Fig 13 :36, :115; Fig 14 :7, :32-33, :57-58, :61, :139-140, :151-152, :160).

Prior loops: `PvNP-Lean/papers/loop_mktp_ac0p.md` (Run 1469), `loop_projection_reduction.md`, `loop_kt_transfer.md`, `loop_mktp.md`, `loop_gap_mktp_alg.md`.
