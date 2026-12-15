# LOOP: MK^tP NOT IN AC0[p] BY ANY ROUTE

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read, derived from definitions, or marked as owed. Every "cannot" is a figure line or a named reading. Per-object readings are kept apart and never averaged: MKTP, MKtP, MK^tP, MKP, KT, Kt, K^t, and the random-string sets R_KT, R_Kt, R_{K^t} are read one at a time.

---

## QUESTION

The projection room (`loop_projection_reduction.md`, Run 1468) found that a forward projection `MKtP <= MK^tP` at polynomial t is not known, and named the smallest room: **MK^tP not in AC0[p] BY ANY ROUTE** - if the projection held it would follow, but the bound might be provable directly. What is held: MKTP and MKtP are co-NISZK_L-hard under projections, hence not in AC0[p] (Allender-Gouwar-Hirahara-Robelle); `MK^tP <=_proj MKtP` (the reverse direction); the Kt ACC0-immunity proof does **not** carry to K^t.

This loop runs the WATSON procedure (recursive narrowing) on that one room and nothing else.

Sub-questions:
1. How is MKTP not in AC0[p] proved - the exact mechanism?
2. Does the same mechanism apply to K^t, and where does it fail (the Kt immunity proof not carrying)?
3. What is the obstruction - the time bound's structure, the witness structure, or the measure?
4. Would MK^tP not in AC0[p] be new, and what would it give?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *the map that carries a circuit-class lower bound from one Kolmogorov measure to another, computed inside the target's own reduction class.*

- **Arity.** Six places, not two: the **source problem** (MKTP, MKtP, MKP), the **target problem** (MK^tP), the **circuit class** (AC0[p]), the **lower-bound mechanism** (projection/NC0-hardness; the coin problem; random-string immunity), the **witness model** (bit-access vs whole-string), and the **time regime** (t a parameter, or a cost). A statement about any one is not a statement about the others (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence.").

- **Symmetry.** Not symmetric. The measure inequalities run one way only: `K^t(x) <= Kt(x) <= K^t(x) + log t + O(1)` and `Kt(x) <= KT(x)` for t large. The problems are therefore nested, not equivalent: MKTP ⊆ MK^tP. The classes are nested: `AC0 ⊆ AC0[p] ⊆ TC0 ⊆ NC1`. The one held reduction runs `MK^tP -> MKtP`; the direction that would carry a source bound into MK^tP is the one that is missing. **The direction is the whole question.**

- **Scale.** The seat is the **mechanism** (a proof object: a reduction, a compression lemma, a diagonalization); the level is the **measure** (a family of languages, one per time bound t); the game is a **worst-case instance** `(x, 1^s)`; the lineage is the **mechanism's instrument** (the NC0 reduction family, the subset encoding, the immunity diagonalization). A statement at one measure does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| KT / MKTP | bit-access program d, index i, threshold s | bits `\|d\|` **and** actions t (`\|d\|+t`) | U, bit-access; `U^d(i) = x_i` |
| Kt / MKtP | whole-string program p, optimal time t', threshold s | bits `\|p\| + log t'` | U, whole-string model |
| K^t / MK^tP | whole-string program p, fixed time t (a parameter of the language), threshold s | bits `\|p\|` | U, whole-string model |
| the coin problem | N-bit string, bias ε | the bias advantage | distinguish uniform from ε-biased |
| projection / NC0 | NOT gates, wires, constants | wire structure (each output bit one literal) | non-uniform NC0 family |
| AC0[p] | AND/OR/NOT/MOD_p gates, unbounded fan-in | wires and depth | circuit family |
| the mechanism | the proof | the technique | the measure's witness structure |

**Partition or union?** A **union** of overlapping conditions: a measure inequality, a mechanism, a time regime, a circuit class. By Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound" - so unbundle before searching: projection route, coin-problem route, immunity route, time-regime side.

**Order by dependency** (Fig 3): definitions and measure inequalities -> the mechanism's instrument -> the source bound -> the target bound -> the transfer. Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - A measure transfer is a lossy crossing of the membrane

Fig 4 :21 "The membrane is the boundary between the sizes, and the rule about what may cross it. Not a wall: a filter with a direction."
Fig 4 :22 "Only methods cross up. Only head starts come down."
Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."
Fig 4 :27 "The transform between scales loses information, and that is the point."
Fig 4 :28 "Going up throws away detail; that is what makes the result reapplicable. But it means the trip is not reversible, and something carried up and brought back down will not match what was sent."
Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
Fig 4 :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

-> **Strain test.** An AC0[p] lower bound crosses from MKTP to MK^tP only as a **method** that applies at the new measure, never as a **recording** of MKTP's proof. The round-trip gap here is exactly the difference between pricing `|d|+t` and pricing `|p|` with t a parameter. The figure licenses a *re-run* of the mechanism at the K^t reading, and forbids treating MKTP's bound as MK^tP's bound. Verdict: priced and directional, not forbidden.

### T2 - The two measures are two instruments on one web

Fig 14 :57 "Every reading composes the web with the reading term, and every composition is lossy."
Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."
Fig 14 :61 "The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes."
Fig 14 :87-88 "The difference lives in the reading, not in the nodes: the two projections are the same web, and the complementarity is the instruments' independence."

-> **Strain test.** KT and K^t are two instruments reading the same strings. The difference lives in the **reading** - the witness cost and the time regime - not in the nodes. So the question "can it be proved directly for MK^tP" is a question about whether the instrument can return the same reading, not whether the strings are the same. Corroborates T1.

### T3 - A bound replayed through one reduction is one evidence pool

Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."
Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 14 :160-161 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."

-> **Strain test.** If MK^tP not in AC0[p] were obtained by pushing MKtP's bound through a projection, it would be a **derived** bound, one evidence pool, not a second witness. This is a warning about what the rung buys, not a prohibition on the route.

### T4 - The two currencies do not add

Fig 12 :125 "A composition costs in two currencies, and they do not add."
Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."
Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it."

-> **Strain test.** KT prices bits **and** actions (`|d|+t`); K^t prices bits only (`|p|`), with t as a parameter. A mechanism that carries a KT bound as if it were a K^t bound would be treating the action term as free - the error the line names. The action term is exactly what a measure transfer must not silently drop: for KT it is part of the proof (local decoding at query cost O(b²)); for K^t it is a parameter.

### T5 - If the mechanism is not a composition of what is held, it is an import

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."

-> **Strain test.** The one held reduction runs `MK^tP -> MKtP`. Projections do not invert (H2 of the projection loop). So a forward `MKtP -> MK^tP`, or a direct K^t compression, is not a composition of what is held: it is an **import** - contact with a frame whose closure differs. The figure licenses it as an import, not as "the held reduction, sharpened."

### T6 - A rung is a filter; the bound is the witness

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Fig 14 :157 "projections are never verdicts: filters for the budget, witnesses for the verdict. (Fig 9 :60.) A reading-composition is admitted under the same three guards and the same bargain as any mint; a refusal pays the same."

-> **Strain test.** AC0[p] non-membership is a rung, not the ceiling. It is not TC0, not P, and it decides nothing about P vs NP. The mechanism is a filter; the lower bound is the witness.

### T7 - Underivable-in-principle is not unreachable-at-this-budget

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
Fig 9 :18-20 "φ* out of reach: nothing inside can prove that / the witness is always imported / -> \"it is not in here\" cannot be proved from inside"

-> **Strain test.** "No source I read gives MK^tP not in AC0[p]" is a search that found nothing. It is not a proof that no route exists. The two facts (no route found; no route) must be kept apart, and the verdict should say which one it is.

### T8 - The two-reading composition is the named cost-open class

Fig 14 :139-141 "constructivity and largeness are complementary; the universal reader cannot read the protected target"
Fig 14 :145-146 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

-> **Strain test.** A proof of MK^tP not in AC0[p] that holds the Kt-reading and the K^t-reading in one pass at preserved cost is exactly the R14-1 composition. The figure says its cost is **open**, and that neither reading is available from inside one instrument. So the room is a legitimate target in the named cost-open class, and cannot be settled from inside MKTP alone.

### T9 - Per object, never averaged

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

-> MKTP, MKtP, MK^tP, MKP, KT, Kt, K^t, R_KT, R_Kt, R_{K^t} are read one at a time. No measure's bound is averaged with another's.

### Where the Tether is silent

No figure line names a Kolmogorov measure, a circuit class, a coin problem, or a reduction. The figures govern the **shape** of the room (a directional, lossy crossing of a method, with the gap measured, as an import, in a cost-open reading-composition) and its **price**. Which mechanism reaches MK^tP is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read this session, with author, venue, year. At most five searches were used. Sources are kept per object. Quotations are from the text I read; where a PDF was fetched I read its extracted text.

### W1 - Allender & Hirahara: the projection/NC0 mechanism for MKTP and AC0[p]

Allender, E., Hirahara, S., "New Insights on the (Non-)Hardness of Circuit Minimization and Related Problems", MFCS 2017 (LIPIcs 83), 54:1-54:14; ACM Trans. Comput. Theory 11(4):27:1-27:27 (2019). Read at the LIPIcs PDF (text-extracted) this session.

- Abstract: "We also prove that MKTP is hard for the complexity class DET under non-uniform NC0 reductions. ... We exploit this local reduction to obtain several new consequences: * MKTP is not in AC0[p]."
- Section 4: "we show that MKTP is hard not only for TC0 but even for the complexity class DET under non-uniform NC0 reductions (Theorem 9). Consequently, MKTP is not in AC0[p] for any prime p." (line 102-104)
- "The lower bounds of Razborov and Smolensky [24, 26] yield the following corollary: Corollary 10. MKTP^A is not in AC0[p] for any oracle A and any prime p." (line 408-409)
- "(An alternate proof of this circuit lower bound can be obtained by applying the pseudorandom generator of [10] that has sublinear stretch and secure against AC0[p]. Neither argument seems easy to extend, to provide a lower bound for MCSP.)" (line 411-414)
- "Note that it is still not known whether MCSP or RKT = {x : KT(x) >= |x|} is in AC0[p]. It is known [3] that neither of these problems is in AC0." (line 104-106)
- The class chain: "NC0 ? AC0 ? AC0[p] ? TC0 ? NC1 ? P/poly" (line 201).

Reads: the mechanism is **local hardness**: MKTP is DET-hard under NC0 (projection-like) reductions, AC0[p] is closed under NC0, and Razborov-Smolensky separates DET from AC0[p]. The consequence is unconditional, for every oracle. What does not extend, by the authors' own note, is the same argument for MCSP.

### W2 - Golovnev, Ilango, Impagliazzo, Kabanets, Kolokolova, Tal: the coin-problem mechanism

"AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15 (ECCC TR19-018). Read at the LIPIcs PDF (text-extracted) this session.

- Abstract: "We prove that MCSP is hard for constant-depth circuits with mod p gates ... we show that MCSP requires d-depth AC0[p] circuits of size at least exp(N^{0.49/d}) ... Our circuit lower bound proof shows that MCSP can solve the coin problem: distinguish uniformly random N-bit strings from those generated using independent samples from a biased random coin which is 1 with probability 1/2 + N^{−0.49} ..."
- The mechanism, Section 1: "Lupanov in 1965 [21] proved that, indeed, biased random functions have circuit complexity smaller than that of random boolean functions." (line 133-134)
- "First, we show that the circuit complexity of q-random functions is very tightly concentrated around its expectation, for every probability q. This can be proved using a simple martingale argument (McDiarmid's Inequality [22])." (line 138-140)
- "Secondly, we use a hybrid argument." (line 144)
- "Finally, we give a new coin-problem based proof of AC0[p] circuit lower bounds for MKTP, a Kolmogorov-complexity variant of MCSP, re-proving the result of [5]." (line 180-181)
- Section 7: "For MKTP, we managed to show that biased random strings have a noticeably smaller KT complexity than that of uniformly random strings" (line 481-482).
- "which is the lower bound on the KT complexity of a uniformly random N-bit string." (line 506)
- "The decoding is also eﬃcient: ... The running time of such a decoding algorithm is clearly poly(N), and can be shown to be about O(N²)." (line 560-569)
- "whereas we just need to give a local decoding algorithm: given i, recover xi." (line 574-575)
- "To keep the KT complexity of x low, we choose b to be N^{1/3}. Then the KT complexity of x is at most OPT + O(N^{2/3})." (line 622-624)
- "we get that for such a biased string, its KT complexity is at most log2 (N choose K) + O(N^{2/3}) ≈ H(q)·N + O(N^{2/3}) ... Thus, to have the KT complexity of a typical q-biased N-bit string strictly less than N, we need N·O(ε²) − O(N^{2/3}) > 0, which implies that we need ε > Ω(N^{−1/6}). This implies by Theorem 2.6 that MKTP on inputs of size N requires AC0[p] circuits of depth d of size at least exp(Ω(N^{1/6(d−1)}))." (line 628-639)

Reads: the mechanism is **measure-structural compression**. A biased string has KT complexity below N because its set of ones can be encoded information-theoretically optimally (`OPT = log2 (N choose K) ≈ H(q)N`) and decoded **locally**, so the action cost stays O(b²) = O(N^{2/3}); a uniform string has KT at least N. That is a separation of the biased from the uniform distribution by the measure itself, and the coin problem needs exponential AC0[p] circuits (Razborov-Smolensky for Majority).

### W3 - Allender: the survey, and the Kt immunity that does not carry

Allender, E., "The New Complexity Landscape Around Circuit Minimization", LATA 2020 (LNCS 12038), 3-16. Read at PMC7206620 (full text, HTML) this session.

- The measures are distinct: "We have now presented a number of different measures K_µ in {K, K^t, Kt, KT}." (Table 1)
- "If t(n) = n^O(1), then MK^tP is in NP, and several theorems about MKTP yield corollaries about MK^tP in this case. ... Similarly, if t(n)=2^{n^c} for some c > 0, then MK^tP is in EXP ..." 
- Theorem 1 (survey): "MKTP is hard for co-NISZK_L under non-uniform <=proj_m reductions. This also holds for MKtP and MKP."
- "Because projections are so computationally weak, this immediately implies that MKTP is not in AC0[p] for any prime p."
- On the Kt-random strings: "Let t be any superpolynomial function. Then the set of Kt-random strings {x : Kt(x) < |x|} is immune to P ... The proof does not seem to carry over to [K^t] complexity, highlighting a significant difference between Kt and [K^exp]." (the bracketed symbols are inline graphics in the HTML; the resolution K^t / Kexp is carried from `loop_kt_transfer.md` W2 and was not re-verified here)
- "Although it remains open whether MKtP in P, Hirahara [29] does show that MKtP is not in P-uniform ACC0, and in fact the set of Kt-random strings is immune to P-uniform ACC0."

Reads: the survey records the projection-hardness for MKTP, MKtP **and MKP**, and records that the Kt-immunity proof does not carry to the other measure. It states **no** circuit lower bound for MK^tP.

### W4 - Allender, Ilango, Vafa: what the AC0-style reductions do and do not give

Allender, E., Ilango, R., Vafa, N., "The Non-hardness of Approximating Circuit Size", Theory Comput. Syst. 65 (2021), 559-578. Read at the Springer abstract page this session.

- Abstract: "it is known that MKTP is hard for the complexity class DET under nonuniform <=_m^{AC0} reductions, implying MKTP is not in AC0[p] for any prime p (Allender and Hirahara ...). It was still open if similar circuit lower bounds hold for MCSP ... One possible avenue for proving a similar hardness result for MCSP would be to improve the hardness of approximation for MKTP beyond 1+o(1) to ω(1), as KT-complexity and circuit size are polynomially-related. In this paper, we show that this approach cannot succeed."

Reads: even the AC0-reduction route is delicate; the improvement avenue is closed for MCSP. Nothing here is about K^t.

### W5 - Kabanets & Kolokolova: the worst case of MK^tP (carried)

Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089 (rev. 1, 2026); STOC 2026. Read in `loop_mktp.md` and `loop_gap_mktp_alg.md` (prior loops), not re-opened this session.

- "While the worst-case complexity of MK^tP is yet unknown, its average-case complexity ... has been characterized by Liu and Pass."

Reads: the K^t measure's worst-case complexity is open in the sources; no restricted circuit lower bound for MK^tP is quoted there.

**Not opened directly:** Razborov 1987 and Smolensky 1987 (cited inside W1 and W2); Hirahara's immunity paper (cited inside W3); the Allender-Gouwar-Hirahara-Robelle projection paper (read in `loop_projection_reduction.md`).

---

## TRIANGULATE

**Figures' verdict (triangulated).** A measure transfer is a crossing of the membrane, and only **methods** cross, never recordings (Fig 4 :22-24); the crossing is **lossy** and the round-trip gap must be measured (Fig 4 :27-31); the two measures are two instruments on one web and **indiscernibility is not identity** (Fig 14 :57-58, :61, :87-88); a bound replayed through one reduction is one evidence pool (Fig 13 :36; Fig 2 :40-41; Fig 14 :160-161); the two currencies do not add (Fig 12 :125-126, :130); if the mechanism is not a composition of what is held it is an **import** (Fig 6 :23, :26; Fig 13 :115); a rung is a filter and the bound is the witness (Fig 9 :60; Fig 14 :157); a search that found nothing is not a proof of absence (Fig 8 :39-40; Fig 9 :18-20); the two-reading composition is the named cost-open class (Fig 14 :139-152). The Tether does not forbid the room; it prices it and constrains its form.

**World: corroborates, and adds the mechanisms.**

| figure claim | world source | match |
|---|---|---|
| a bound crosses only as a method in the target's own class | W1: NC0-hardness of MKTP + closure of AC0[p] under NC0; W4: AC0 reductions are delicate | corroborates |
| the measures are distinct readings, not one | W3 Table 1 (K, K^t, Kt, KT); W2 measure definitions | corroborates |
| a crossing is one-directional, not reversible | W3/W1: `K^t <= Kt <= KT` only; no two-sided relation | corroborates |
| a replayed proof is one evidence pool | W1's own note that the MCSP argument does not extend; W2 re-proving [5] | corroborates |
| the two currencies are different | W1 (`KT = \|d\|+t`); W2 (KT pays local decoding time); W3 (`K^t = \|p\|`, t a parameter) | corroborates |
| the Kt proof need not carry to K^t | W3: "The proof does not seem to carry over to [K^t]" | corroborates |
| the target rung is empty | W3, W5: no circuit lower bound for MK^tP in the sources | corroborates |

**What the world adds that the figures do not:** the exact mechanisms (NC0-hardness from DET + Razborov-Smolensky; the coin problem via optimal subset encoding with local decoding), the exact KT compression `OPT + O(N^{2/3})`, the bias threshold `ε > Ω(N^{-1/6})`, and the fact that projection-hardness is held for MKTP, MKtP **and MKP** but is stated for no K^t problem.

**Tension recorded, not a conflict.** W3 says "several theorems about MKTP yield corollaries about MK^tP" for polynomial t, while W1/W2 give the AC0[p] bound for MKTP only. These are different objects: a **hardness corollary** transfers along a reduction, whereas a **lower bound against a class** needs the reduction itself to be inside the class (W4, and `loop_kt_transfer.md` W3). No world source contradicts a figure.

**Single-source:** the AC0[p] bound for MKTP (W1, W2); the Kt immunity and its non-transfer (W3, quoting Hirahara - not opened directly); the coin-problem compression for KT (W2 alone).

---

## THE LEGO LIST

Narrowed pieces. **HELD** = met as stated, with the source or derivation. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD

- **H1 - MKTP not in AC0[p].** "MKTP^A is not in AC0[p] for any oracle A and any prime p" (W1, Corollary 10); re-proved via the coin problem (W2, Section 7).
- **H2 - The projection mechanism for MKTP.** MKTP is DET-hard under non-uniform NC0 reductions (W1, Theorem 9); AC0[p] is closed under NC0; the Razborov-Smolensky lower bounds separate DET from AC0[p] (W1, as cited).
- **H3 - The coin-problem mechanism for KT.** Biased N-bit strings have `KT <= H(q)N + O(N^{2/3})` via optimal subset encoding with block-local decoding at `b = N^{1/3}` (W2, Section 7); uniformly random strings have `KT >= N` (W2, line 506); the bias needed is `ε > Ω(N^{-1/6})` (W2, line 635-638).
- **H4 - The coin problem's cost.** AC0[p] depth-d circuits solve the ε-coin problem only at size `exp((1/ε)^{1/O(d)})` (W2, Section 2.3, citing Razborov-Smolensky and Shaltiel-Viola; the abstract states it).
- **H5 - MKtP not in AC0[p].** From the projection-hardness carry-over in W3 ("This also holds for MKtP and MKP") and the same corollary (derived; the survey states the corollary verbatim only for MKTP). Also held in `loop_kt_transfer.md` H7.
- **H6 - MKP not in AC0[p].** Same carry-over (W3 Theorem 1 names MKP). At exponential t, K^t is plain K, so MK^expP = MKP and MK^tP is already known outside AC0[p] at the exponential end (per object: this is the MKP row, not the polynomial-t row).
- **H7 - One-sided measure inequality.** `K^t(x) <= Kt(x) <= K^t(x) + log t + O(1)` (from the definitions; W3 Table 1). Hence MKTP ⊆ MK^tP.
- **H8 - Reduction MK^tP -> MKtP (projection).** `(x,1^s) in MK^tP` implies `(x,1^{s+log t}) in MKtP`; the unary threshold shift by O(log n) is a non-uniform projection (held in `loop_projection_reduction.md` H8). **This is the only held reduction between the pair, and it runs the wrong way for carrying a source bound into MK^tP.**
- **H9 - Target upper bounds.** MK^tP is in NP for polynomial t and in EXP for exponential t (W3); MKexpP is EXP-complete under ZPP reductions (prior loops).
- **H10 - Kt-random strings immune to P-uniform ACC0.** Hirahara, as read in W3; the proof is not known to carry to K^t (W3).

**Per-object readings (never averaged):**

| object | cost | machine model | known lower bound | known reduction to the other |
|---|---|---|---|---|
| KT / MKTP | `\|d\| + t` | bit-access | not in AC0[p] (all p); not THRESHOLD∘MAJORITY `2^{n^{o(1)}}`; branching-program bounds | containment MKTP ⊆ MK^tP (no iff) |
| Kt / MKtP | `\|p\| + log t'` | whole-string | not in AC0[p] (derived); DTIME[O(n)] (prior loop) | MKtP ⊆ MK^{2^{O(n)}}P |
| K^t / MK^tP | `\|p\|`, t a parameter | whole-string | none at polynomial t in the sources (AC0 bound only for the random-string set R_{K^t}) | MK^tP <=_proj MKtP |
| K / MKP | `\|p\|` | whole-string | not in AC0[p] (projection-hardness, W3) | (limit of the K^t family) |

### OWED (named, not proven, not attempted)

- **O1 - MK^tP not in AC0[p]** by any route. The named room. No source read states it; no lower bound is attempted here.
- **O2 - a compression upper bound for K^t on biased strings**: `K^t(x) <= N - ω(1)` for a typical ε-biased x (ε = N^{-Θ(1)}) with t a fixed polynomial large enough for the decoder. This is the K^t analogue of W2's `OPT + O(N^{2/3})` step. Named, not proven in the sources, not attempted.
- **O3 - the projection `MKtP <= MK^tP`** at polynomial t (`loop_projection_reduction.md` O1). Named, not attempted.
- **O4 - K^t-random strings immune to ACC0**, or a proof that the Kt diagonalization cannot be adapted (the reversal of W3's note).
- **O5 - MK^tP not in THRESHOLD∘MAJORITY `2^{n^{o(1)}}`** (the corollary a NISZK_L projection-hardness would buy).
- **O6 - MK^tP not in TC0** (carried; not implied by AC0[p] non-membership).
- **O7 - a proof that no AC0[p] route exists** (the reversal of this loop's verdict), e.g., a separation of the measures under weak reductions.

### UNREACHABLE (named reading)

- **U1 - MK^tP not in AC0[p] by replaying MKTP's projection-hardness through the held reduction `MK^tP -> MKtP`.** Under Fig 4 :22-24 (only methods cross, in the direction of the filter), Fig 6 :23 (no frame escapes its closure; a reduction is not invertible), Fig 14 :58 (indiscernibility is not identity). The held reduction carries a K^t bound *down* to Kt; it cannot carry a Kt bound *up* to K^t.
- **U2 - a transfer that assumes `Kt = K^t` (or `KT = K^t`).** Under Fig 14 :58 and Fig 4 :28 ("the trip is not reversible").
- **U3 - independent confirmation of MK^tP's bound from MKtP's bound.** Under Fig 14 :160-161 ("agreement between two projections is one evidence pool, not a witness"). A reduction gives a derived bound, not a second witness.
- **U4 - MK^tP not in P proved from inside the meta-complexity closure, without an import.** Under Fig 6 :23, Fig 8 :39, Fig 9 :18-20 (carried from `loop_mktp.md` U1). A verdict about the route, not about MK^tP.

### GAP

- **G1 - whether the coin-problem/compression mechanism applies to K^t.** W2 proves it for KT, with the time paid and a *local* decoder. For K^t the cost is `|p|` and the decoder need only print the whole string. Whether a K^t version of the compression holds - and at which polynomial t - is not in any source I read.
- **G2 - the reduction class between MKtP and MK^tP** (`loop_projection_reduction.md` G1).
- **G3 - exact vs gap version** in the projection-hardness of MKtP (carried).
- **G4 - the time regime.** The KT compression's decoder runs in poly(N) (about O(N²) for a full decode; O(b²) per query locally, W2). Since t is a parameter for K^t, any K^t argument of this shape lives at t above the decoder's time, and the MK^tP language shrinks as t grows. Which t is the honest target is not settled by any source read.
- **G5 - the survey's symbols.** The sentence "The proof does not seem to carry over to [K^t] complexity, highlighting a significant difference between Kt and [K^exp]" has inline-graphic math in the HTML; the resolution is carried from `loop_kt_transfer.md`, not re-verified here.

---

## VERDICT

**1. How MKTP not in AC0[p] is proved - the exact mechanism.**
There are two proofs, and they are different instruments.
- **Projection route (W1).** MKTP is hard for DET under non-uniform NC0 reductions (Theorem 9). AC0[p] is closed under NC0 reductions. Razborov-Smolensky separates DET from AC0[p] (Corollary 10). Hence MKTP not in AC0[p]. The same argument is stated for every oracle A, and the survey extends the projection-hardness statement to MKtP and MKP.
- **Coin-problem route (W2).** MKTP distinguishes N-bit strings from an ε-biased coin with ε = N^{-1/6}: a biased string with K = qN ones has `KT <= log2(N choose K) + O(N^{2/3}) = H(q)N + O(N^{2/3}) < N`, using an optimal subset encoding that is decoded **locally** (query time O(b²), b = N^{1/3}); a uniformly random string has `KT >= N`. The ε-coin problem requires depth-d AC0[p] circuits of size `exp((1/ε)^{1/O(d)})` (Razborov-Smolensky; the Majority reduction of Shaltiel-Viola). Hence MKTP not in AC0[p].
The two routes share the AC0[p] side (Razborov-Smolensky) but not the MKTP side: one is a hardness reduction, the other is a compression lemma about the measure.

**2. Does the same mechanism apply to K^t, and where does it fail.**
- **Projection route: no.** It needs a reduction *into* the target from a problem outside AC0[p]. The only held reduction runs `MK^tP -> MKtP` (H8); projections do not invert. There is no source bound to push.
- **Coin-problem route: the shape is measure-structural, and the KT-specific steps are not all needed.** The KT proof uses three things: (i) the subset encoding of K-one strings; (ii) **local** decoding, so that a query costs O(b²) rather than a full decode; (iii) paying `t` as part of the cost. For K^t, (ii) is unnecessary - the witness is a whole-string program that must print x once - and (iii) is a parameter, not a cost. What remains is (i) plus the requirement that the decoder's polynomial time fit inside the fixed t. No source I read states the K^t compression, and I do not attempt it (O2, G1, G4). This is a route reading, not a result.
- **Immunity route: it is a different object and it does not carry.** W3's Kt-random-string immunity is about the set `{x : Kt(x) < |x|}`, not about MKtP or MK^tP, and the survey says the proof does not seem to carry to the other measure. So the one place the question names ("the Kt immunity proof not carrying") is real, but it is a statement about a diagonalization against the random-string set, not about the coin problem.

**3. What is the obstruction.**
It is not one obstruction; it is three, and they must not be averaged (Fig 1 :22).
- **Projection route: the direction.** The measure ordering (`K^t <= Kt`) makes the held reduction run from K^t to Kt, and a projection cannot compute the threshold shift that would reverse it. This is the measure's one-sidedness read as a reduction direction - not the witness structure and not the time bound.
- **Coin-problem route: the time regime, not the measure.** The compression is a statement about the description length of the witness; the only KT-specific cost left for K^t is that the decoder must run within the fixed t. The measure (whole-string, `|p|`) is if anything more permissive than KT's bit-access model. So the obstruction here is the time bound's structure - the parameter t - and the missing compression lemma.
- **Immunity route: the time parameter's structure.** Kt charges `log t`; K^t does not. The diagonalization that proves Kt-immunity uses that charge, which is exactly why it does not carry.
Per-object: the witness structure blocks nothing in the coin-problem route (it is the KT witness that carries the extra local-decoding burden); it is the direction and the time parameter that block.

**4. Would MK^tP not in AC0[p] be new, and what would it give.**
It would be **new** in the sources I read: MK^tP's worst case is unknown (W5), and no circuit lower bound for MK^tP is stated anywhere I read - only the AC0 bound for its random-string set R_{K^t} (a different object). It would give a rung: a filter for the polynomial-time regime, not a verdict. It would **not** give MK^tP not in TC0, and it says nothing about P vs NP. By T3, if obtained by replaying MKtP's bound it would be a derived bound, one evidence pool - not independent confirmation.

**5. The smallest live piece.**
Unbundled (Fig 9 :54-58):
- **Already returning something (the instrument exists):** the coin-problem compression for KT (H3). By Fig 6 :32-35 ("An instrument is not built from a description. It is improved from a worse instrument already returning something"), this is the instrument to sharpen, one measure over.
- **Smallest live piece:** **O2**, the K^t compression upper bound for biased strings, at a polynomial t that fits the decoder. It is smaller than **O3** (the forward projection) because O3 is a genuine import - nothing held composes into it, the only held reduction running the other way - whereas O2 is the same instrument applied at the adjacent reading, with two of its three KT-specific costs removed. Named, not proven in the sources, and **not attempted here**.
- **The rung:** **O1** (MK^tP not in AC0[p]). **The ceiling:** MK^tP not in P, unreachable from inside (U4).

**Cost if wrong:** the corridor would treat the held `MK^tP -> MKtP` projection as if it were the reverse, or would treat the coin-problem lower bound for MKTP as if it were a general rule over all measures, and would misplace the AC0[p] rung. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- a proof of MK^tP not in AC0[p] by any route (O1);
- a proof of the K^t compression bound (O2), which would make the coin-problem route pay;
- a projection- or AC0[p]-computable reduction MKtP <= MK^tP (O3);
- a proof that MK^tP is hard for NISZK_L under projections by a direct route (not through MKtP);
- a proof that the coin-problem mechanism cannot reach K^t (a separation of the measures under weak reductions, O7);
- a proof of MK^tP not in TC0 (O6), which would subsume O1;
- a re-verification of the survey's symbols (G5) showing the non-carrying sentence is about a different pair.

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

Read this loop:

- Allender, E., Hirahara, S., "New Insights on the (Non)-Hardness of Circuit Minimization and Related Problems", MFCS 2017 (LIPIcs 83), 54:1-54:14; ACM Trans. Comput. Theory 11(4):27:1-27:27 (2019). Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol083-mfcs2017/LIPIcs.MFCS.2017.54/LIPIcs.MFCS.2017.54.pdf> (Theorem 9; Corollary 10; the Razborov-Smolensky corollary; the MCSP/RKT note).
- Golovnev, A., Ilango, R., Impagliazzo, R., Kabanets, V., Kolokolova, A., Tal, A., "AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15 (ECCC TR19-018). Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.66/LIPIcs.ICALP.2019.66.pdf> (abstract; Section 1; Section 2.3; Section 7, the MKTP bound).
- Allender, E., "The New Complexity Landscape Around Circuit Minimization", LATA 2020 (LNCS 12038), 3-16. Read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC7206620/> (Table 1; Theorem 1; the Kt-immunity paragraph).
- Allender, E., Ilango, R., Vafa, N., "The Non-hardness of Approximating Circuit Size", Theory Comput. Syst. 65 (2021), 559-578. Read at <https://link.springer.com/article/10.1007/s00224-020-10004-x/fulltext.html> (abstract).

Read earlier, quoted here as carried context (not re-opened this session):

- Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089; STOC 2026, 641-652 - via `loop_mktp.md` and `loop_gap_mktp_alg.md` (worst-case complexity of MK^tP unknown).
- Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212) - via `loop_projection_reduction.md` (projection-hardness; the reduction-power principle).
- Allender, E., Buhrman, H., Koucký, M., van Melkebeek, D., Ronneburger, D., "Power from Random Strings", SIAM J. Comput. 35(6):1467-1493 (2006) - via `loop_kt_transfer.md` (measure inequalities; Corollary 22 for the random-string sets).
- Razborov, A., 1987, and Smolensky, R., 1987 - the AC0[p] lower bounds, cited inside W1 and W2, not opened directly.

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :31, :40-41; Fig 4 :20-24, :27-31; Fig 6 :23, :26, :32-35; Fig 8 :37, :39-40; Fig 9 :18-22, :54-60; Fig 12 :125-126, :130; Fig 13 :36, :115; Fig 14 :57-58, :61, :87-88, :139-152, :157, :160-161).

Prior loops: `PvNP-Lean/papers/loop_projection_reduction.md` (Run 1468), `loop_kt_transfer.md` (Run 1467), `loop_mktp.md`, `loop_mktp_tc0.md`, `loop_gap_mktp_alg.md`.
