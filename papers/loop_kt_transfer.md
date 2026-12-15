# LOOP: THE KT -> K^t TRANSFER

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read or marked as owed. Every "cannot" is a figure line or a named reading. Per-object readings are kept apart and never averaged: MKTP vs MKtP vs MK^tP, KT vs Levin's Kt vs K^t, exact vs gap, hardness vs lower bound.

---

## QUESTION

Can the restricted bounds proved for **MKTP** (KT complexity, the bit-access measure tied to circuit size) be transferred to **MK^tP** (time-bounded K^t, the whole-string measure)? If a transfer existed, several rows of the MK^tP fork would move at once.

Context (established, not re-derived): the MK^tP loops (`loop_mktp.md` Run 1464, `loop_mktp_tc0.md`, `loop_gap_mktp_alg.md`, Runs 1464-1466) repeatedly marked "KT vs K^t" as **GAP**: MKTP is TC0-hard, not in AC0[p], and has branching-program bounds; MK^tP has none of those. This loop narrows that gap and nothing else.

Sub-questions:
1. How do the measures differ precisely - the machine model (bit-access vs whole-string) and the cost (`|p|+t` vs `|p|` with a time bound)?
2. What relations are **proven** between them?
3. Which restricted bounds exist for MKTP and not MK^tP - and what exactly blocks the transfer?
4. Would a transfer give anything new?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *the rule that carries a restricted lower bound proved for one Kolmogorov measure to another measure.*

- **Arity.** Not two places but five: the **source measure/problem** (KT/MKTP), the **target measure/problem** (K^t/MK^tP), the **restricted class** (AC0[p], branching programs, NISZK_L/SZK/DET, THRESHOLD∘MAJORITY), the **reduction** between problems, and the **proof technique** that produced the bound. A statement about any one is not a statement about the others (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence").
- **Symmetry.** The measures are **not symmetric**: the proven inequality runs one way (K^t ≤ KT for polynomial t), so the corresponding problems are nested one way (MKTP ⊆ MK^tP). The classes are nested (AC0 ⊆ AC0[p] ⊆ TC0 ⊆ NC1). The time regimes are not symmetric either: at polynomial t, K^t and Levin's Kt differ by log t and both MK problems sit in NP; at exponential t, MK^tP is EXP-complete. A transfer must say **which direction** it goes.
- **Scale.** The seat is the **proof**; the level is the **measure** (a family of languages, one per time bound); the game is a **worst-case instance**; the lineage is the **reduction**. A statement at one measure does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| KT / MKTP | bit-access programs d, indices i, threshold s | bits \|d\| **and** actions t (`\|d\|+t`) | the universal machine U, bit-access model |
| Levin Kt / MKtP | whole-string programs p, time t, threshold s | bits \|p\| + log t | U, whole-string model |
| K^t / MK^tP | whole-string programs p, time t, threshold s | bits \|p\| (time is a parameter) | U, whole-string model |
| the restricted class | AC0[p] gates, branching-program states, projection wires | a resource the class cannot compute | the class's closure properties |
| the reduction | the map between instances | the class in which the map is computed | the source and target problems |
| the proof | prover, barrier | a new technique | the record of the argument (Fig 10 :62-66) |

**Partition or union?** A **union** of overlapping conditions: a measure inequality, a reduction, a hardness result, a lower bound, and a barrier. By Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound" - so the question is unbundled before it is searched: the *measure* side, the *reduction* side, the *hardness* side, the *lower-bound* side.

**Order by dependency** (Fig 3): definitions and measure inequalities → reductions between the decision problems → hardness of the source → lower bound against a class → transfer. Upstream first: a transfer with no reduction is not yet a statement.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - A transfer between measures is a crossing of the membrane

Fig 4 :21 "The membrane is the boundary between the sizes, and the rule about what may cross it. Not a wall: a filter with a direction."
Fig 4 :22 "Only methods cross up. Only head starts come down."
Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."
Fig 4 :24 "downward: something that makes the next search cheaper. Never a replay of what worked once."
Fig 4 :27 "The transform between scales loses information, and that is the point."
Fig 4 :28 "Going up throws away detail; that is what makes the result reapplicable. But it means the trip is not reversible, and something carried up and brought back down will not match what was sent."
Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
Fig 4 :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

→ **Strain test.** Does the line govern the same quantity? The membrane governs "the same machine at two sizes" (Fig 4 :3) - the transform between levels of one system, not two unrelated problems. A change of Kolmogorov measure is exactly a change of the reading at one level: same strings, different actors/currency/anchor (Fig 4 :20). Under that reading the figure does **not** say a transfer is impossible. It says: a bound crosses only as a **method that can be reapplied**, never as the **recording of a particular success**; the crossing is **lossy**; and the round-trip gap must be **measured**, not assumed zero. A restricted lower bound proved for MKTP is a recording at the KT scale unless the reduction that carries it is itself the method. That is the Tether's verdict on the transfer: priced, directional, not forbidden - and not free.

### T2 - The two measures are two instruments on one web, not one reading twice

Fig 14 :57 "Every reading composes the web with the reading term, and every composition is lossy."
Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."
Fig 14 :61 "The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes."
Fig 14 :87-88 "The difference lives in the reading, not in the nodes: the two projections are the same web, and the complementarity is the instruments' independence."

→ **Strain test.** KT and K^t are two instruments reading the same strings. The figure says the difference lives in the **reading** (the measure), not in the nodes (the strings), and that **indiscernibility is not identity**: the two measures agree on many strings and remain two. So a transfer cannot assume "the same bound holds because it is the same string"; it must carry the reading. This corroborates T1: the composition is lossy and the lineage is kept.

### T3 - The two measures are one evidence pool if the transfer reuses one proof

Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."
Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"

→ **Strain test.** If MK^tP ∉ AC0[p] were obtained by replaying exactly the MKTP proof through one reduction, the two bounds would draw on the same evidence. The figure says that agreement is one frame wearing two names, not independent confirmation. A real transfer must add something the KT proof did not have (a reduction in the right class), or it is one bound renamed.

### T4 - The two currencies do not add

Fig 12 :125 "A composition costs in two currencies, and they do not add."
Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."
Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it."

→ **Strain test.** KT prices **both** bits and actions (`|p|+t`); K^t prices bits (`|p|`) with the time as a parameter. A transfer that carries a KT bound as if it were a K^t bound is summing the two currencies into one figure - the error the line names. The bound's *value* and its *cost of verification* stay apart.

### T5 - If a transfer exists it is an import, not a composition

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."

→ **Strain test.** If the MKTP proof techniques cannot reach MK^tP by composition, then a transfer is an **import**: contact with a frame whose closure differs. The figure licenses the transfer as an import and not as "the same proof, sharpened."

### T6 - A restricted bound is a rung and a filter, not the verdict

Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the narrowing: which one is it?"
Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."

→ **Strain test.** Even a successful transfer of an AC0[p] bound is a rung, not the ceiling, and a filter for P. The question "can it transfer" is a narrowing question, not the verdict.

### T7 - Per object, never averaged

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

→ MKTP, MKtP, MK^tP, KT, Kt, K^t are read one at a time. No measure's bound is averaged with another's.

### Where the Tether is silent

No figure line names a Kolmogorov measure, a circuit class, or a reduction. The figures govern the **shape** of a transfer (a directional, lossy crossing of methods, with the gap measured) and its **price**. Which transfer exists is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read, with author, venue, year. At most five searches were used. Sources are kept per object.

### W1 - Allender, Buhrman, Koucký, van Melkebeek, Ronneburger: the measures and their inequalities

Allender, E., Buhrman, H., Koucký, M., van Melkebeek, D., Ronneburger, D., "Power from Random Strings", ECCC TR02-028 (2002); FOCS 2002, pp. 669-678; SIAM J. Comput. 35(6):1467-1493, 2006. Read at the ECCC report page (abstract) and the full paper PDF (text-extracted).

- Abstract: "R_KS and R_Kt are complete for PSPACE and EXP, respectively, under P/poly-truth-table reductions." "The Discrete Log is in BPP^{R_KT}."
- Definition 10 (KT), read: the bit-access measure, `KT(x|y) = min{|d| + t : U(d,i,y) = x_i in time t}` (paraphrased from the definition in the paper).
- Proposition 13: "There is a constant c, such that for all x: KT(x) ≤ |x| + c log |x| ..."
- Proposition 17: "For some constant c>1, • C(x) ≤ Kt(x) for any time bound t. • Kt(x) ≤ KT(x) for any time bound t ≥ n + c log n. • ... • Kt(x) ≤ c KS(x)." The proof continues: "Let m = KT(x). ... By Proposition 13, m ≤ n + c log n. Thus, the same description d shows that Kt(x) ≤ m for any t ≥ n + c log n. The proof for K^t is analogous." (The PDF text extraction does not preserve the K^t/Kt sub/superscripts; the inequality for the whole-string measure is the analog stated in the proof.)
- Corollary 18: "R_Kt ⊆ R_KT for t ≥ n + c log n."
- Proposition 20: "R_KT ∈ coNP. Also, R_Kt ∈ EXP for any constructible t = 2^{n^O(1)}, and R_Kt ∈ coNP for any constructible t = n^O(1)."
- Corollary 22: "For t = Ω(n²), none of the sets R_Kt, R_K^t, R_KT, and R_KS are in AC0."

Reads: the measures are related by one-sided inequalities, not by a two-sided polynomial equivalence. The random-string sets are nested R_{K^t} ⊆ R_Kt ⊆ R_KT (the first inclusion is elementary since Kt ≥ K^t; the second is Cor 18), and the *largest* set R_KT is the one tied to circuit size while R_Kt is EXP-complete. The AC0 bound is for the random-string sets, not for MK^tP.

### W2 - Allender: the survey, the measures, and what carries over

Allender, E., "The New Complexity Landscape Around Circuit Minimization", LATA 2020, LNCS 12038:3-16, Springer. Read at PMC7206620 (HTML) and the author's PDF `jones.pdf` (text-extracted).

- The measures: "We have now presented a number of different measures K_µ ∈ {K, K^t, Kt, KT}." Table 1: "K min{|d| : U(d) = x} MKP; K^t min{|d| : U(d) = x in time t(|x|)} MK^tP; Kt min{|d| + log t : U(d) = x in time t} MKtP; KT min{|d| + t : U(d,i) = x_i in time t} MKTP."
- "If t(n) = n^O(1), then MK^tP is in NP, and several theorems about MKTP yield corollaries about MK^tP in this case. ... Similarly, if t(n)=2^{n^c} for some c > 0, then MK^tP is in EXP, and several theorems about MKtP yield corollaries about MK^tP for t in this range."
- "there does not seem to be much difference between MCSP and MKTP. ... However, there is no efficient reduction known (in either direction) between MCSP and MKTP" (read in the same section; the pair named is MCSP/MKTP).
- Theorem 1: "MKTP is hard for co-NISZKL under non-uniform ≤proj_m reductions. This also holds for MKtP and MKP." (citing Allender-Gouwar-Hirahara-Robelle)
- "Because projections are so computationally weak, this immediately implies that MKTP is not in AC0[p] for any prime p."
- "Although it remains open whether MKtP ∈ P, Hirahara [29] does show that MKtP is not in P-uniform ACC0, and in fact the set of Kt-random strings is immune to P-uniform ACC0."
- "Let t be any superpolynomial function. Then the set of Kt-random strings {x : Kt(x) < |x|} is immune to P ... [28]. The proof does not seem to carry over to K^t complexity, highlighting a significant difference between Kt and Kexp."
- "Theorem 2. [28] MKexpP is complete for EXP under ≤ZPP_T reductions." "In contrast to MKtP, we know that MKexpP is not in P."

Reads: the survey states some theorems do carry over between measures for suitable t, and it states the restricted hardness (co-NISZK_L under projections) for MKTP **and MKtP**, but the immunity proof for Kt is explicitly said not to carry to K^t. The transfer that is asserted is therefore measure-pair-specific, not a general KT -> K^t rule.

### W3 - Allender, Gouwar, Hirahara, Robelle: the principle that blocks weak-class transfer

Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212), ECCC TR21-010. Read at the ECCC abstract and the ISAAC full text (PDF, text-extracted).

- Abstract: "Both MKTP and MCSP are hard for SZK ... under BPP-Turing reductions; neither is known to be NP-complete." "MKTP is hard for the (apparently larger) class NISZK_L under not only NC0 m-reductions but even under projections."
- The blocking principle: "If a lower bound is known against one of these limited classes of circuits for some problem A that is reducible to, say, MKTP or MKtP under ≤P/poly_m reductions, it implies nothing about the complexity of MKTP or MKtP, since the circuitry involved in computing the reduction is much more powerful than the circuitry in the class of circuits for which the lower bound is known."
- "Our hardness results carry over immediately to MKtP and to similar problems defined in terms of general Kolmogorov complexity; no hardness results under projections had been known previously for those problems."
- "As a corollary, we obtain that MKTP cannot be computed by THRESHOLD◦MAJORITY circuits of size 2^{n^{o(1)}}."

Reads: this is the explicit statement of what blocks the transfer. A lower bound against a weak class C transfers only if the reduction is computed **inside C** (or a class C is closed under). A reduction computed with more power than C carries nothing.

### W4 - Brandt: an unconditional lower bound for Levin's measure

Brandt, N., "Lower Bounds for Levin-Kolmogorov Complexity", TCC 2024, IACR ePrint 2024/687 (DOI 10.1007/978-3-031-78011-0_7). Read at the ePrint page (abstract).

- "We take a major step towards proving MKtP ∉ P by developing a novel yet simple diagonalization technique to show unconditionally that MKtP ∉ DTIME[O(n)]."
- "If the underlying computational model has a linear-time universal simulation, e.g. random-access machines, then we obtain a quadratic lower bound, i.e., MKtP ∉ DTIME[O(n²)]."
- "The question whether MKtP can be computed in polynomial time is particularly interesting because it is not subject to known technical barriers such as algebrization or natural proofs that would explain the lack of a proof for MKtP ∉ P."

Reads: the strongest unconditional lower bound in this family is for **Levin's Kt**, a uniform time class, not a circuit class, and not for KT or K^t.

### W5 - Cheraghchi, Hirahara, Myrisiotis, Yoshida: the branching-program bounds (KT)

"One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103. Read in the prior loop `loop_mktp_tc0.md` (Theorem 4), not re-opened this session.

- Theorem 4: "The size of a branching program computing MKTP is at least Ω(N²/log² N). The size of a non-deterministic branching program or a parity branching program computing MKTP is at least Ω(N^{1.5}/log N)."
- The same paper: "We mention that the same lower bound can be obtained for MKtP, which is an exponential-time analogue of MKTP."

Reads: the branching-program instrument reaches MKTP (and MKtP), not MK^tP.

### W6 - Kabanets & Kolokolova: the K^t side (quoted in prior loops)

Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089 (rev. 1, 2026); STOC 2026, pp. 641-652. Read in `loop_mktp.md` and `loop_gap_mktp_alg.md`, not re-opened this session.

- "While the worst-case complexity of MK^tP is yet unknown, its average-case complexity ... has been characterized by Liu and Pass."
- The definitions: K^t(x|y) = "the length of a shortest program that, given y, prints x within t steps."

Reads: the K^t measure's worst-case complexity is open; no restricted lower bound for MK^tP is quoted in that paper as read.

---

## TRIANGULATE

**Figures' verdict (triangulated):** a transfer between measures is a crossing of the membrane, and only **methods** cross, never **recordings** (Fig 4 :22-24); the crossing is **lossy** and the round-trip gap must be measured (Fig 4 :27-31); the two measures are two instruments on one web, and **indiscernibility is not identity** (Fig 14 :57-58, :61, :87-88); a replayed proof is one evidence pool (Fig 13 :36; Fig 2 :40-41); the two currencies do not add (Fig 12 :125-126, :130); a transfer, if it exists, is an **import** (Fig 6 :23, :26; Fig 13 :115). Five low-overlap figure lines agree: the Tether does **not** forbid the transfer, it prices it and constrains its form.

**World: corroborates, and adds the direction.**

| figure claim | world source | match |
|---|---|---|
| the measures are different readings, not one | W2 Table 1 (K, K^t, Kt, KT are distinct measures); W1 Prop 13, 17 | corroborates |
| a crossing is one-directional, not reversible | W1 Prop 17: Kt ≤ KT for t ≥ n + c log n (one direction only) | corroborates |
| a bound crosses only as a method, not a recording | W3: a lower bound against a weak class implies nothing if the reduction is more powerful than the class | corroborates |
| the two measures share an evidence pool if one proof is replayed | W2: "The proof does not seem to carry over to K^t" (Kt immunity) | corroborates |
| restricted bounds live on the KT/Kt side | W2 Thm 1 (MKTP, MKtP hard for co-NISZK_L under projections); W1 Cor 22 (R_{K^t} ∉ AC0) | corroborates (for MKTP/MKtP; only the random-string set for K^t) |
| bits and actions are different currencies | W1: KT = `\|d\|+t`, K^t = `\|d\|` with time as parameter | corroborates |
| a rung is not the ceiling | W4: MKtP ∉ DTIME[O(n)] is the strongest in the family | corroborates |

**What the world adds that the figures do not:** the exact inequalities (K^t ≤ Kt ≤ K^t + log t; Kt ≤ KT; KT ≤ n + c log n), the nesting R_{K^t} ⊆ R_Kt ⊆ R_KT, the fact that MKTP **and MKtP** are projection-hard while MK^tP is not known to be, and the explicit reduction-power principle of W3.

**Tension recorded, not a conflict:** W2 says some theorems about MKTP yield corollaries about MK^tP, while W3 says a weak-class lower bound does not transfer through a strong reduction. These are different objects: **hardness theorems** transfer upward along a reduction (if MKTP ≤ MK^tP and MKTP is hard for X, then MK^tP is hard for X under the composed reduction), whereas **lower bounds against a class C** need the reduction itself to be in C. The survey's sentence is consistent with the transfer of hardness corollaries, not with the transfer of the AC0[p] bound. No world source contradicts a figure.

**Single-source:** the reduction-power principle (W3); the Kt immunity and its non-transfer (W2, quoting Hirahara and others - not opened directly); the MKtP ∉ DTIME[O(n)] bound (W4 alone).

---

## THE LEGO LIST

Narrowed pieces. **HELD** = met as stated, with the source. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD (proven unconditionally, or quoted as proven)

- **H1 - K^t and Levin's Kt differ by at most log t.** For the same program and time bound: K^t(x) ≤ Kt(x) ≤ K^t(x) + log t + O(1). (Derived from the definitions in W2 Table 1; the upper inequality uses that the K^t-optimal program runs in time ≤ t.)
- **H2 - KT is at most linear.** KT(x) ≤ |x| + c log|x|. (W1 Prop 13.)
- **H3 - One-sided measure inequality.** Kt(x) ≤ KT(x) for t ≥ n + c log n, and analogously K^t(x) ≤ KT(x). Hence K^t ≤ KT in the polynomial regime, and MKTP ⊆ MK^tP (same threshold). (W1 Prop 17 for Kt; the K^t analog is stated in the proof as "analogous"; the language inclusion is derived.)
- **H4 - Random-string nesting.** R_{K^t} ⊆ R_Kt ⊆ R_KT for t ≥ n + c log n. (First inclusion elementary from Kt ≥ K^t; second is W1 Cor 18.)
- **H5 - Projection-hardness of MKTP and MKtP.** MKTP is hard for co-NISZK_L (hence DET, TC0, AC0[p]-hardness consequences) under non-uniform projection reductions; "This also holds for MKtP and MKP." (W2 Thm 1; W3 :126-128.)
- **H6 - MKTP ∉ AC0[p].** Consequence of H5 (W2: "this immediately implies that MKTP is not in AC0[p]").
- **H7 - MKtP ∉ AC0[p].** Same corollary applied to the MKtP half of H5. (Derived; the survey states the corollary for MKTP verbatim, not for MKtP.)
- **H8 - MKtP ∉ DTIME[O(n)]**, and ∉ DTIME[O(n²)] on RAMs. (W4.)
- **H9 - Kt-random strings immune to P-uniform ACC0.** (Hirahara, as read in W2; the paper itself was not opened.) R_{K^t} inherits the immunity because R_{K^t} ⊆ R_Kt. (Derived from H4.)
- **H10 - KT-side upper bounds.** R_Kt is EXP-complete and R_KS PSPACE-complete under P/poly-tt reductions; R_KT ∈ coNP; Discrete Log ∈ BPP^{R_KT}. (W1.)
- **H11 - AC0 bound for the random-string sets.** For t = Ω(n²), R_Kt, R_{K^t}, R_KT, R_KS ∉ AC0. (W1 Cor 22.) These are random-string sets, not MK^tP.
- **H12 - K^t complexity classes.** MK^tP ∈ NP for polynomial t; ∈ EXP for exponential t; MKexpP is EXP-complete under ZPP reductions. (W2.)
- **H13 - MKTP branching-program bounds.** Ω(N²/log²N) deterministic, Ω(N^{1.5}/log N) nondeterministic/parity; also for MKtP. (W5.)

### OWED (named, not proven)

- **O1 - MK^tP ∉ AC0[p].** The first restricted circuit lower bound for MK^tP. Named, not attempted.
- **O2 - a projection-computable (or AC0[p]-computable) reduction MKtP ≤ MK^tP**, for the decision or gap version. This one reduction would carry H5/H7 to MK^tP by W3's own rule. Named, not attempted.
- **O3 - MK^tP not computable by THRESHOLD∘MAJORITY circuits of size 2^{n^{o(1)}}** - the corollary that would follow from a NISZK_L-projection-hardness of MK^tP (the KT analog is W3's).
- **O4 - MK^tP ∉ TC0** (carried from `loop_mktp_tc0.md`, O-F). A transfer of MKTP's bounds would not reach it: MKTP is only TC0-*hard*, not known outside TC0.
- **O5 - transfer of the branching-program bound** to MK^tP (needs the same weak reduction, with a branching-program-closed class).
- **O6 - a proof that no transfer exists** (the reversal of this loop's verdict), e.g. a separation of the measures under weak reductions.

### UNREACHABLE (named reading)

- **U1 - MK^tP ∉ P proved from inside the meta-complexity closure, without an import.** Under Fig 9 :18-20 ("the witness is always imported"), Fig 6 :23 ("No frame escapes its own closure"), Fig 8 :39 ("a search that finds nothing is never a proof of absence"). Carried from `loop_mktp.md` U1; it is a verdict about the route, not about MK^tP.
- **U2 - a transfer that treats the two measures as one reading.** Under Fig 14 :58 "indiscernibility is not identity" and Fig 4 :28 "the trip is not reversible." A transfer that assumes MKTP's bound *is* MK^tP's bound is the recording carried upward, which Fig 4 :23 forbids.
- **U3 - a natural-property route.** Under Fig 14 :139-141 "constructivity and largeness are complementary; the universal reader cannot read the protected target."

### GAP

- **G1 - the exact reduction class between MKtP and MK^tP.** The two differ by the threshold shift log t (H1). Whether that shift can be computed in AC0[p] or by a projection is not settled by any source I read; in the unary encoding it is a counting step, not a wire.
- **G2 - exact vs gap in the MKtP hardness.** W2/W3 state projection-hardness for MKtP but I did not read whether the problem is the exact or the gap version. If it is the gap version, the transfer to MK^tP is a gap transfer.
- **G3 - the KT vs K^t two-sided relation.** What is proven is one-sided (H3) plus the additive simulation KT ≤ K^t + t + O(n). No source gives a two-sided poly-time equivalence, and W2 records that no efficient reduction is known between the two most-studied meta-complexity problems (MCSP/MKTP). I did not read a source stating a two-sided reduction between MKTP and MK^tP either way.
- **G4 - the two currencies.** KT's value prices bits **and** actions; K^t's prices bits with time as a parameter. No source states one quantity that prices both (Fig 12 :125-130).
- **G5 - which theorems the survey means.** W2's sentence "several theorems about MKTP yield corollaries about MK^tP" does not, in the text extraction, identify the theorems; only hardness-type corollaries are consistent with the derived reduction direction (H3).

---

## VERDICT

**1. How the measures differ precisely.** All four measures use a universal machine U; what changes is the **machine model** and the **cost** (W2 Table 1). Levin's Kt is whole-string with cost `|p| + log t`. K^t is whole-string with cost `|p|`, the time bound t being a parameter of the language. KT is **bit-access**: the program is queried with an index i and must output the i-th bit, at cost `|p| + t` (W1 Def 10). So KT prices **bits and actions together** (Fig 12 :125-126), while K^t prices bits and carries time as a parameter. The K^t/Kt pair differs only by log t (H1); the KT/K^t pair differs by the machine model **and** the t-vs-log t cost. KT is the measure polynomially related to circuit size (W2), which is why MKTP inherits MCSP-style results.

**2. What relations are proven.** One-sided and additive:
- K^t(x) ≤ Kt(x) ≤ K^t(x) + log t + O(1) (H1).
- KT(x) ≤ |x| + c log|x| (H2).
- K^t(x) ≤ Kt(x) ≤ KT(x) for t ≥ n + c log n (H3), hence MKTP ⊆ MK^tP.
- KT(x) ≤ K^t(x) + t + O(n) by bit-access simulation (derived), hence the gap versions are close; together with H2, a specific MK^polyP contains MKTP.
- R_{K^t} ⊆ R_Kt ⊆ R_KT (H4).
No two-sided polynomial equivalence between KT and K^t is proven in the sources. The measures are related, not interchangeable.

**3. Which restricted bounds exist for MKTP and not MK^tP; what blocks the transfer.** MKTP (and, per W2/W3, MKtP) is hard for co-NISZK_L under projections, hence not in AC0[p] (H5-H7); MKTP is SZK-hard under BPP-Turing reductions and has branching-program bounds (H13). MK^tP has none of these in the sources: only NP/EXP upper bounds (H12) and the AC0 bound for its random-string set (H11), which is a different object. Two things block the transfer:
- **Direction.** The proven inequality is K^t ≤ KT, so MKTP ⊆ MK^tP: KT is the *smaller* complexity and MKTP the *subset*. A lower bound on a subset says nothing about a superset. Hardness reductions *into* MKTP therefore do not compose into hardness of MK^tP.
- **Reduction power.** Even the correct-direction reductions are computed by polynomial-time simulations, not by projections or AC0[p] circuits. W3 states the rule: "If a lower bound is known against one of these limited classes of circuits for some problem A that is reducible to ... MKTP or MKtP under ≤P/poly_m reductions, it implies nothing about the complexity of ... MKTP or MKtP, since the circuitry involved in computing the reduction is much more powerful than the circuitry in the class of circuits for which the lower bound is known." A lower bound crosses only as a method in the target's own class (Fig 4 :22-24).
- A third, measure-specific block: between MKtP and MK^tP the difference is exactly the log of the optimal program's running time (H1), which a K^t oracle does not return. Any exact reduction must recover that log, and no source does.

**4. Would a transfer give anything new.** Yes, but bounded. If MK^tP were shown hard for co-NISZK_L under projections (O2 + O3), the corollaries would be MK^tP ∉ AC0[p] and MK^tP not computable by THRESHOLD∘MAJORITY circuits of size 2^{n^{o(1)}} - both new for MK^tP, since the sources have nothing beyond upper bounds. It would **not** give MK^tP ∉ TC0: MKTP itself is only known TC0-*hard*, and hardness of a class transfers as hardness, never as non-membership. It would not give MK^tP ∉ P and says nothing about P vs NP.

**5. The smallest live piece.** Unbundled (Fig 9 :54-58), the ladder is:
- the *held* pieces are the measure inequalities (H1-H4) and the KT/Kt restricted bounds (H5-H13);
- the *smallest named transfer* is **O2**, one projection-computable reduction MKtP ≤ MK^tP (or MKTP ≤ MK^tP) for the decision/gap version. It is smallest because the source bound is already held (H5/H7), the target rung is empty (O1), and the only missing object is the reduction's class (G1);
- the *smallest direct lower-bound target* is **O1**, MK^tP ∉ AC0[p];
- **O4** (MK^tP ∉ TC0) is larger, and **MK^tP ∉ P** is the ceiling, not a rung (U1).

So the smallest live piece is **O2** - the reduction in the target's own reduction class - with **O1** as the rung it would buy.

**Cost if wrong:** the corridor would treat MKTP's AC0[p]/branching-program bounds as if they were MK^tP bounds, or would treat a hardness transfer as a lower bound, and would misplace the TC0 rung. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- a proof of MK^tP ∉ AC0[p] (O1);
- a projection- or AC0[p]-computable reduction MKtP ≤ MK^tP or MKTP ≤ MK^tP (O2);
- a proof that MKTP and MK^tP are equivalent under weak reductions in both directions (G3 closes);
- a proof that MK^tP is hard for NISZK_L under projections (O3);
- a proof of MK^tP ∉ TC0 (O4), which would subsume O1;
- a proof that no transfer can exist (O6).

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

Read this loop:

- Allender, E., Buhrman, H., Koucký, M., van Melkebeek, D., Ronneburger, D., "Power from Random Strings", ECCC TR02-028 (2002); FOCS 2002, 669-678; SIAM J. Comput. 35(6):1467-1493 (2006). Read at <https://eccc.weizmann.ac.il/report/2002/028/> and the full paper PDF <https://www.cs.rutgers.edu/~allender/papers/KT.pdf> (Definition 10; Proposition 13; Proposition 17; Corollary 18; Proposition 20; Corollary 22).
- Allender, E., "The New Complexity Landscape Around Circuit Minimization", LATA 2020, LNCS 12038:3-16. Read at PMC7206620 <https://pmc.ncbi.nlm.nih.gov/articles/PMC7206620/> and <https://www.cs.rutgers.edu/~allender/papers/jones.pdf> (Table 1; §2; Theorem 1; §4.2).
- Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212), ECCC TR21-010. Read at <https://eccc.weizmann.ac.il/report/2021/010/> and the ISAAC PDF <https://drops.dagstuhl.de/storage/00lipics/lipics-vol212-isaac2021/LIPIcs.ISAAC.2021.54/LIPIcs.ISAAC.2021.54.pdf> (§1, the reduction-power principle).
- Brandt, N., "Lower Bounds for Levin-Kolmogorov Complexity", TCC 2024, IACR ePrint 2024/687. Read at <https://eprint.iacr.org/2024/687> (abstract). DOI 10.1007/978-3-031-78011-0_7.

Read earlier, quoted here (not re-opened this session):

- Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089; STOC 2026, 641-652. Read in `loop_mktp.md` and `loop_gap_mktp_alg.md`.
- Cheraghchi, M., Hirahara, S., Myrisiotis, D., Yoshida, Y., "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103. Theorem 4 read in `loop_mktp_tc0.md`.

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :31, :40-41; Fig 4 :20-24, :27-31; Fig 5 :42; Fig 6 :23, :26; Fig 8 :39-40; Fig 9 :6-8, :21-22, :54-58, :60; Fig 12 :125-126, :130; Fig 13 :36, :115; Fig 14 :57-58, :61, :87-88, :139-141, :145-146, :151-152, :157, :160).

Prior loops: `PvNP-Lean/papers/loop_mktp.md` (Run 1464), `loop_mktp_tc0.md`, `loop_gap_mktp_alg.md`, `loop_kt_hardness.md`.
