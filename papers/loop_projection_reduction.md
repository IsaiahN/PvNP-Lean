# LOOP: THE PROJECTION-COMPUTABLE REDUCTION MKtP <= MK^tP

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read, derived from definitions, or marked as owed. Every "cannot" is a figure line or a named reading. Per-object readings are kept apart and never averaged: MKtP, MK^tP, MKTP, Kt, K^t, KT are read one at a time.

---

## QUESTION

From the KT -> K^t room (`loop_kt_transfer.md`, Run 1467): a transfer of MKTP's restricted bounds to MK^tP would give only MK^tP not in AC0[p] [new, not TC0, not P != NP]. The smallest live piece was named as **ONE projection-computable reduction MKtP <= MK^tP**, because the source bound is already held (MKtP is co-NISZK_L-hard under projections, hence not in AC0[p]) and the target rung is empty.

This loop runs the WATSON procedure (recursive narrowing) on that one piece and nothing else.

Sub-questions:
1. What is a projection reduction precisely, and what does it preserve?
2. What is the exact target: MKtP <= MK^tP via a projection - state it with all quantifiers.
3. Is there any known reduction between the two measures at all [in either direction]?
4. What would this reduction give - MK^tP not in AC0[p] - and is that new?
5. What is the smallest further piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *the map that carries a hardness statement across a change of Kolmogorov measure, computed inside the target's own reduction class.*

- **Arity.** Five places, not two: the **source problem** (MKtP), the **target problem** (MK^tP), the **reduction class** (projections / AC0 / AC0[p]), the **lower-bound class** the source is hard for and the target is to be shown hard for (co-NISZK_L, and the circuit classes AC0[p], THRESHOLD∘MAJORITY, TC0), and the **threshold encoding** (the unary parameter s, and whether t is a parameter of the language). A statement about any one is not a statement about the others (Fig 2 :31).

- **Symmetry.** Not symmetric. A projection is a directed map; projections compose but do not invert. The measures are ordered on one side only: `K^t(x) <= Kt(x) <= K^t(x) + log t + O(1)` (the upper inequality is derived from the definitions; see H7). The classes are nested `AC0 ⊆ AC0[p] ⊆ TC0 ⊆ NC1`. The known reduction runs MK^tP -> MKtP; the owed one runs MKtP -> MK^tP. **The direction is the whole question.**

- **Scale.** The seat is the **reduction** (a proof object); the level is the **measure** (a family of languages, one per time bound t); the game is a **worst-case instance** `(x, 1^s)`; the lineage is the **projection family** `(f_n)`, which is non-uniform and may depend on n. A statement at one measure does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| K^t / MK^tP | whole-string programs p, time bound t (a parameter of the language), threshold s | bits `\|p\|` | U, whole-string model |
| Kt / MKtP | whole-string programs p, optimal time t', threshold s | bits `\|p\| + log t'` | U, whole-string model |
| KT / MKTP | bit-access programs d, indices i, threshold s | bits `\|d\|` **and** actions T (`\|d\|+T`) | U, bit-access model |
| the projection | NOT gates, wires, input bits (fan-out), constants | wire structure (each output bit one literal) | NC0 circuit family `(f_n)` |
| co-NISZK_L | verifier, simulator, prover, random string | randomness and logspace | statistical distance |
| AC0[p] | AND/OR/MOD_p gates, unbounded fan-in | wires and depth | circuit family |
| the lower-bound rung | the target language, the class | the reduction's class | the source's hardness |

**Partition or union?** A **union** of overlapping conditions: a measure inequality, a reduction class, the source's hardness, the target's lower bound. By Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound" - so unbundle: projection-definition side, reduction side, transfer side, lower-bound side.

**Order by dependency** (Fig 3): definitions (projection, measures) -> the reduction -> the source's hardness -> the target's lower bound -> the transfer. Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - A reduction across measures is a crossing of the membrane

Fig 4 :21 "The membrane is the boundary between the sizes, and the rule about what may cross it. Not a wall: a filter with a direction."
Fig 4 :22 "Only methods cross up. Only head starts come down."
Fig 4 :23 "upward: a method that can be reapplied. Never the recording of a particular success."
Fig 4 :24 "downward: something that makes the next search cheaper. Never a replay of what worked once."
Fig 4 :27 "The transform between scales loses information, and that is the point."
Fig 4 :28 "Going up throws away detail; that is what makes the result reapplicable. But it means the trip is not reversible, and something carried up and brought back down will not match what was sent."
Fig 4 :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked."
Fig 4 :31 "The gap is not an error to eliminate. It is the measurement of what the coarser description cannot hold, and it is the only honest report of how much was given up."

-> **Strain test.** A projection reduction is a **method** (it applies to every instance), so it is the kind of object the membrane lets cross - not a recording. But the crossing is **lossy**: the gap between Kt and K^t is exactly the log t term, and it is not zero. The figure says: cross only as a reap\-plicable method, and **measure the round-trip gap** rather than assume `Kt = K^t`. Verdict: the membrane licenses the piece as a method and forbids treating it as an identity.

### T2 - The two measures are two instruments on one web

Fig 14 :57 "Every reading composes the web with the reading term, and every composition is lossy."
Fig 14 :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)."
Fig 14 :61 "The path and the tree are the same web under two instruments. The difference lives in the reading, not in the nodes."
Fig 14 :87-88 "The difference lives in the reading, not in the nodes: the two projections are the same web, and the complementarity is the instruments' independence."

-> **Strain test.** Kt and K^t are two instruments reading the same strings. The figure says the difference lives in the **reading** (the time-bound in the measure), not in the nodes (the strings), and that **indiscernibility is not identity**. So the reduction cannot be "same string, same threshold"; it must carry the reading. Corroborates T1.

### T3 - A bound obtained by replaying one proof is one evidence pool

Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."
Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 14 :160-161 "the readings never settle each other: agreement between two projections is one evidence pool, not a witness. (Fig 2 :40-41.) The ground is the only closer, and it is corrected against separately. The record keeps both readings, with the instrument named."

-> **Strain test.** If MK^tP not in AC0[p] is obtained by pushing MKtP's hardness through one projection, the two bounds draw on the same evidence. The figure says that is **not** independent confirmation: it is one bound carried to a second name. The transfer is legitimate as a **derived** bound and worthless as a **second witness**. This is a warning about what the piece buys, not a prohibition on doing it.

### T4 - The two currencies do not add

Fig 12 :125 "A composition costs in two currencies, and they do not add."
Fig 12 :126 "Bits price the description. Actions price finding out whether it holds."
Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it."

-> **Strain test.** Kt prices `|p| + log t'`; K^t prices `|p|` with t as a parameter; KT prices `|d| + T`. A projection that tried to carry a Kt bound as a K^t bound would be treating the log t term as free - the error the line names. The log t term is exactly what a projection **cannot compute**. Corroborates the obstruction found below.

### T5 - If the reduction is not a composition of what is held, it is an import

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."

-> **Strain test.** The one held reduction runs MK^tP -> MKtP. Projections do not invert, so MKtP -> MK^tP is **not** a composition of it. If it exists it is an **import**: contact with a frame whose closure differs. The figure licenses it as an import, not as "the held reduction, sharpened."

### T6 - The reduction is a filter; the lower bound is the witness; projections are never verdicts

Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."
Fig 14 :157 "projections are never verdicts: filters for the budget, witnesses for the verdict. (Fig 9 :60.) A reading-composition is admitted under the same three guards and the same bargain as any mint; a refusal pays the same."

-> **Strain test.** The reduction is a filter-like object; MK^tP not in AC0[p] is a witness. The projection itself is never the verdict. So the piece is a rung, and the AC0[p] bound is the next rung - not the ceiling.

### T7 - The reading-composition is exactly the named cost-open class

Fig 14 :145-146 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :151 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it."
Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
Fig 14 :139-141 "constructivity and largeness are complementary; the universal reader cannot read the protected target"

-> **Strain test.** A projection holding the Kt-reading and the K^t-reading in one pass at preserved cost is precisely "a composition holding two readings in one pass" (R14-1). The figure says its cost is **open**, that a collapse would end the duality, and that neither reading is available from inside one instrument. So the piece is a legitimate target, in the named cost-open class, and cannot be settled from inside MKtP alone.

### T8 - Per object, never averaged

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

-> MKtP, MK^tP, MKTP, Kt, K^t, KT are read one at a time. No measure's bound is averaged with another's.

### Where the Tether is silent

No figure line names a Kolmogorov measure, a circuit class, or a reduction. The figures govern the **shape** of the transfer (a directional, lossy crossing of a method, with the gap measured, as an import, in a cost-open reading-composition) and its **price**. Which projection reduction exists is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read this session, with author, venue, year. Four searches were used. I read the excerpts returned by the search (the open-access PDFs and ECCC reports); where I quote a paper I quote only what the returned text shows.

### W1 - Allender: projections, and the AC0[p] corollary for MKTP

Allender, E., "Vaughan Jones, Kolmogorov Complexity, and the New Complexity Landscape around Circuit Minimization", New Zealand Journal of Mathematics 52 (2021), 585-604. Read at the NZJM PDF (search excerpt).

- On `<=^proj_m`: "This last notion (<=^proj_m), refers to projections, which are functions computed by NC0 circuits that have only NOT gates. That is, in a projection, each output bit is either a constant 0 or 1, or is connected by a wire to an input bit or its negation."
- "Projections are typically the most restrictive notion of reducibility that is studied" (the sentence continues about needing non-uniform projections because hardness under uniform projections cannot be established without separating NP from TC0; quoted only for the first clause).
- The measure table: `K^t = min{|d| : U(d) = x in time t(|x|)}` (MK^tP); `Kt = min{|d| + log t : U(d) = x in time t}` (MKtP); `KT = min{|d| + t : U(d,i) = x_i in time t}` (MKTP).
- "Because projections are so computationally weak, this immediately implies that MKTP is not in AC0[p] for any prime p."
- "It also implies that MKTP cannot be computed by THRESHOLD◦MAJORITY circuits of size 2^{n^{o(1)}}, by appealing to a lower bound proved in [23]."

### W2 - Allender, Gouwar, Hirahara, Robelle: the projection hardness, and its carry-over to MKtP

Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212), 54:1-54:17; expanded in Theoret. Comput. Sci. 940(B) (2023), 206-224. Read at ECCC TR21-010, the Dagstuhl PDF and the Rutgers `niszkl.pdf` (search excerpts).

- "A projection is a reduction that is computed by a circuit consisting only of wires and NOT gates. Each output bit is either a constant, or is connected by a wire to a (possibly negated) input bit. All of the classes of circuits mentioned above (and - indeed - most conceivable classes of circuits) are closed under projections."
- Abstract (ECCC/ISAAC): "MKTP is hard for the (apparently larger) class NISZK_L under not only NC0 m-reductions but even under projections." The Dagstuhl abstract states it for "the complement of MKTP"; the complement is immaterial for a hardness corollary.
- "Our hardness results carry over immediately to MKtP and to similar problems defined in terms of general Kolmogorov complexity; no hardness results under projections had been known previously for those problems."

### W3 - Allender: the K^t measure and its upper bounds

Allender, E., "The New Complexity Landscape around Circuit Minimization", LATA 2020, LNCS 12038:3-16 (ECCC TR20-078). Read at the ECCC PDF (search excerpt).

- `K^t(x) := min{|d| : U(d) = x in time t(|x|)}` "where t is a computable function. Although it is useful in many contexts, K^t(x) does not appear to be closely connected to the circuit size of x."
- "If t(n) = n^{O(1)}, then MK^tP is in NP ... Similarly, if t(n) = 2^{n^c} for some c > 0, then MK^tP is in EXP."
- (Different pair, recorded so it is not misread as this pair:) "there is no efficient reduction known (in either direction) between MCSP and MKTP".

### W4 - Golovnev, Ilango, Impagliazzo, Kabanets, Kolokolova, Tal: the AC0[p] bound for MKTP

"AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15 (ECCC TR19-018). Read at the Dagstuhl PDF (search excerpt).

- "we give a new coin-problem based proof of AC0[p] circuit lower bounds for MKTP, a Kolmogorov-complexity variant of MCSP, re-proving the result of [AH17]."
- The KT definition restated with the bit-access machine U^d(i) = x_i, and the conclusion `MKTP not in AC0[p]`.

### W5 - Allender, Garvía Bosshard, Musipatla: projections are the weakest reduction that still carries bounds

Allender, E., Garvía Bosshard, A., Musipatla, A., "A Note on Hardness under Projections for Graph Isomorphism and Time-Bounded Kolmogorov Complexity", ECCC TR20-158. Read at the ECCC PDF (search excerpt).

- "we show that MKTP is in fact hard for DET under non-uniform projections. In other words, the existing reduction had each output bit depending on a constant number of input bits while in our reduction each output bit depends on at most one input bit."

### W6 - Kabanets & Kolokolova: the K^t side's open worst case

Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089 (rev. 1, 2026); STOC 2026. Read at the ECCC PDF (search excerpt).

- "While the worst-case complexity of MK^tP is yet unknown, its average-case complexity (in the error-prone setting of average-case complexity) has been characterized by Liu and Pass."

---

## TRIANGULATE

**Figures' verdict (triangulated).** A transfer between measures is a crossing of the membrane, and only **methods** cross, never recordings (Fig 4 :22-24); the crossing is **lossy** and the round-trip gap must be measured (Fig 4 :27-31); the two measures are two instruments on one web and **indiscernibility is not identity** (Fig 14 :57-58, :61, :87-88); a bound replayed through one reduction is one evidence pool (Fig 13 :36; Fig 2 :40-41; Fig 14 :160-161); the two currencies do not add (Fig 12 :125-126, :130); if the reduction is not a composition of what is held it is an **import** (Fig 6 :23, :26; Fig 13 :115); the reduction is a filter and the bound is the witness, and projections are never verdicts (Fig 9 :60; Fig 14 :157); the two-reading composition is the named cost-open class (Fig 14 :139-152). The Tether does not forbid the piece; it prices it and constrains its form.

**World: corroborates.**

| figure claim | world source | match |
|---|---|---|
| a projection is the weakest standard reduction (bits only) | W1, W2, W5 ("each output bit depends on at most one input bit") | corroborates |
| the measures are distinct readings, not one | W1 measure table; W3 (`K^t` separate from Kt and KT) | corroborates |
| a crossing is one-directional, not reversible | W1/W3: `Kt <= K^t + log t` only; no two-sided relation stated | corroborates |
| restricted bounds live on the MKTP/MKtP side | W1, W2 (MKTP, MKtP projection-hard); W6 (MK^tP worst case unknown) | corroborates |
| the target rung is empty at polynomial t | W6 ("worst-case complexity of MK^tP is yet unknown") | corroborates |
| bits and actions are different currencies | W1 (`Kt = |d| + log t`; `K^t = |d|`; `KT = |d| + t`) | corroborates |

**What the world adds that the figures do not:** the exact definition of a projection, the fact that all these circuit classes are closed under projections, the statement that the projection hardness carries over to MKtP, the AC0[p] and THRESHOLD∘MAJORITY corollaries for MKTP, and the fact that MK^tP's worst-case complexity is unknown.

**Tension recorded, not a conflict.** W3 says "several theorems about MKTP yield corollaries about MK^tP", while the reduction direction `MK^tP -> MKtP` is held and `MKtP -> MK^tP` is not. These are different objects: **hardness corollaries** can transfer along a containment up to a threshold (H9), whereas a **lower bound against a class** needs a genuine iff-reduction in the class. No world source contradicts a figure.

**Single-source:** the projection hardness and its carry-over to MKtP (W2); the AC0[p] bound for MKTP (W1, W4); the worst-case openness of MK^tP (W6).

---

## THE LEGO LIST

Narrowed pieces. **HELD** = met as stated, with the source or derivation. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD

- **H1 - Projection, defined.** A reduction computed by an NC0 circuit of NOT gates and wires; each output bit is a constant, an input bit, or the negation of an input bit (W1, W2). Non-uniform projection families may depend on the input length n.
- **H2 - Projections compose.** The composition of two projections is a projection (NC0 is closed under composition; derived from H1).
- **H3 - Projections preserve the closure of the target class.** "All of the classes of circuits mentioned above (and - indeed - most conceivable classes of circuits) are closed under projections" (W2).
- **H4 - What a projection does not preserve.** It cannot compute a function of two or more input bits: no addition, no counting, no majority, no parity. In unary, adding a constant is a wire shift (a projection); multiplying or subtracting a quantity that depends on the data is not.
- **H5 - Source hardness.** MKTP is hard for co-NISZK_L under non-uniform projections (W1, W2); "This also holds for MKtP and MKP" (prior loop quoting the survey's Theorem 1; W2: "carry over immediately to MKtP").
- **H6 - Source lower bound.** MKTP not in AC0[p] for every prime p (W1; W4 re-proves it), and MKTP not computable by THRESHOLD∘MAJORITY circuits of size `2^{n^{o(1)}}` (W1). MKtP not in AC0[p] follows from H5 by the same corollary (the survey states it verbatim only for MKTP).
- **H7 - One-sided measure inequality.** `Kt(x) <= K^t(x) + log t + O(1)` (from the definitions: the K^t-optimal program runs in time at most t, so Kt can charge `|p| + log t`; W1/W3 definitions).
- **H8 - Reduction MK^tP -> MKtP (HELD, projection).** By H7, `(x,1^s) in MK^tP` implies `(x,1^{s+log t}) in MKtP`. The map `(x,1^s) -> (x,1^{s+log t})` shifts the unary threshold by `O(log n)`; as a non-uniform family it is a projection. This is a genuine many-one reduction with an iff on the no-side only up to the shift: it shows `MK^tP` reduces to `MKtP`, i.e. the K^t side is the weaker one.
- **H9 - Containment at exponential time.** If `Kt(x) <= s` then the optimal program runs in time `t' <= 2^s`, so `K^{2^s}(x) <= s`; hence MKtP is contained in `MK^{2^{O(n)}}P`. But at exponential t, MK^tP is in EXP (W3) and is EXP-hard under ZPP reductions (prior loop), and EXP is not contained in AC0[p] (e.g. MOD_q for q not a power of p, Smolensky; MOD_q in EXP). So this containment lands where the target lower bound is already known by another route, and transfers nothing new.
- **H10 - Containment, not a reduction, MKTP vs MK^tP.** `K^t(x) <= KT(x)` for t large enough (the KT program answers all n bit queries in `n*T` steps, `T <= KT(x) <= n + O(log n)`), hence MKTP is contained in MK^tP. This is an `if`, not an `iff`: MKTP is a subset, so it is **not** a many-one reduction MKTP <= MK^tP, and hardness does not transfer through it.
- **H11 - Target upper bounds.** MK^tP is in NP for polynomial t and in EXP for exponential t (W3); MKexpP is EXP-complete under ZPP reductions (prior loop). MK^tP's worst-case complexity at polynomial t is unknown (W6).

**Per-object readings (never averaged):**

| object | cost | machine model | known lower bound | known reduction to the other |
|---|---|---|---|---|
| KT / MKTP | `|d| + T` | bit-access | not in AC0[p] (all p); not THRESHOLD∘MAJORITY `2^{n^{o(1)}}`; branching-program bounds | containment MKTP ⊆ MK^tP (no iff) |
| Kt / MKtP | `|p| + log t'` | whole-string | not in AC0[p] (derived); DTIME[O(n)] (prior loop) | MKtP ⊆ MK^{2^{O(n)}}P |
| K^t / MK^tP | `|p|`, t a parameter | whole-string | none at polynomial t; EXP at exponential t | MK^tP <=_proj MKtP |

### OWED (named, not proven)

- **O1 - MKtP <= MK^tP at polynomial t, via a projection** (the named piece). Equivalently: the Kt-threshold language is a projection of the K^t-threshold language, for a fixed polynomial t. Named, not attempted.
- **O2 - MK^tP not in AC0[p]** (the rung O1 would buy). Named, not attempted.
- **O3 - MK^tP not in THRESHOLD∘MAJORITY `2^{n^{o(1)}}`** (the second corollary O1 would buy).
- **O4 - MK^tP not in TC0** (carried from `loop_mktp_tc0.md`; **not** implied by O1 - hardness transfers as hardness, never as non-membership).
- **O5 - MK^tP not in P** (the ceiling, not a rung).

### UNREACHABLE (named reading)

- **U1 - MK^tP not in P proved from inside the meta-complexity closure, without an import.** Under Fig 6 :23 ("No frame escapes its own closure"), Fig 9 :18-20 ("the witness is always imported"), Fig 8 :39 ("a search that finds nothing is never a proof of absence"). Carried from `loop_mktp.md` U1; a verdict about the route, not about MK^tP.
- **U2 - A transfer that assumes `Kt = K^t` (or `KT = K^t`).** Under Fig 14 :58 ("indiscernibility is not identity") and Fig 4 :28 ("the trip is not reversible"). The projection is never the web.
- **U3 - Independent confirmation of MK^tP's bound from MKtP's bound.** Under Fig 14 :160-161 ("agreement between two projections is one evidence pool, not a witness"). A reduction gives a *derived* bound, not a second witness - so "MK^tP not in AC0[p] is a new independent fact" is unreachable, while "MK^tP not in AC0[p] follows" is reachable.

### GAP

- **G1 - the exact reduction class between MKtP and MK^tP at polynomial t.** Projections are held for the reverse direction (H8); nothing in the sources gives the forward direction. Whether an AC0, AC0[p], or projection reduction is possible is not settled.
- **G2 - exact vs gap in the MKtP projection-hardness.** W2 states MKtP is projection-hard; I did not read this session whether it is the exact or the gap version (carried from `loop_kt_transfer.md` G2).
- **G3 - Kt vs K^t at polynomial t.** `Kt <= K^t + log t` is held; nothing pins `K^t` from above in terms of Kt when the optimal program runs longer than t. A two-sided weak relation would close this.
- **G4 - one reading or two.** Whether a projection reduction is "a composition holding two readings in one pass" (R14-1, cost open) or a genuine collapse that ends the duality (Fig 14 :151). The cost is the open quantity.

---

## VERDICT

**1. What a projection is, and what it preserves.**
A projection is a many-one reduction computed by an NC0 circuit consisting only of NOT gates and wires; equivalently, each output bit is a constant, an input bit, or a negated input bit (W1, W2). It preserves the bit-level structure: it can copy, permute, negate and pad bits, and it is closed under composition (H2). It preserves membership reductions into any class closed under projections (H3). It does **not** preserve arithmetic: it cannot add, count, take a majority, or compute any function of two input bits (H4). In unary, a shift by a constant (or by `O(log n)`, a constant per length) is a projection; a shift that depends on the *data* is not.

**2. The exact target, with quantifiers.**
Fix a polynomial `t`. Write MKtP = `{(x,1^s) : Kt(x) <= s}` and MK^tP = `{(x,1^s) : K^t(x) <= s}`. The target is:

> `exists` a projection family `f = (f_n)_{n>=0}`, `forall x in {0,1}^*`, `forall s in N`:
> `(x,1^s) in MKtP  <=>  f_{|x|+s}(x,1^s) in MK^tP`,

for one fixed polynomial t, with `f` non-uniform. Since each output bit of a projection is a literal or a constant, `f(x,1^s) = (x', 1^{s'})` where every bit of `x'` and of `s'` is a constant, a bit of x, a bit of x negated, a bit of s, or a bit of s negated. So the target says: the Kt-threshold language is a bit-level projection of the K^t-threshold language, for a fixed polynomial t. In symbols: `MKtP <=^proj_m MK^tP`.

**3. Known reductions between the two measures.**
- `MK^tP <=^proj_m MKtP`: **held** (H8), by the unary threshold shift `s -> s + log t`.
- `MKtP <=_m MK^{2^{O(n)}}P`: **held** (H9), but at exponential t the target is EXP-hard, so it transfers nothing new.
- `MKTP ⊆ MK^tP`: **held as containment only** (H10), not as a many-one reduction, so it transfers no hardness.
- `MKtP <= MK^tP` at polynomial t: **not known** (O1). No source I read gives a reduction in that direction, and the survey records no two-sided equivalence.
So: yes, reductions exist - but only in the direction MK^tP -> MKtP (and the trivial exponential containment). The direction that would carry the source bound is exactly the one that is missing.

**4. What the reduction would give, and whether it is new.**
If `MKtP <=^proj_m MK^tP` held, then by composing with H5, MK^tP would be hard for co-NISZK_L under projections, and therefore:
- MK^tP not in AC0[p] for every prime p (O2);
- MK^tP not computable by THRESHOLD∘MAJORITY circuits of size `2^{n^{o(1)}}` (O3).
Both are **new for MK^tP**: the sources show such bounds only for MKTP (W1, W4) and MKtP (H6), while MK^tP's worst-case complexity is explicitly unknown (W6). It would **not** give MK^tP not in TC0 (O4) - MKTP itself is only TC0-hard, and hardness transfers as hardness, never as non-membership - and it says nothing about P vs NP. By T3 it would be a derived bound, one evidence pool, not independent confirmation.

**5. The smallest further piece.**
The ladder, unbundled:
- **Smallest observation:** a projection cannot compute the log-shift in the needed direction. The held reduction uses `s -> s + log t` (MK^tP -> MKtP); the reverse would need `s -> s - log t`, which is not a consequence of any measure inequality (H7 is one-sided), and a projection that is a bit-embedding cannot manufacture the iff anyway (H4). So the target reduction cannot be "the held reduction, reversed."
- **Smallest sufficient for the AC0[p] rung:** a reduction `MKtP <=_m MK^tP` computable in AC0 (or AC0[p]) - AC0[p] is closed under AC0 reductions, so this already gives O2.
- **Smallest sufficient for both corollaries:** the projection version, O1 (as AGHR's THRESHOLD∘MAJORITY corollary needs projections, W1).
- **The rung:** O2 (`MK^tP not in AC0[p]`); **the ceiling:** O5 (`MK^tP not in P`), unreachable from inside (U1).

So the smallest live piece is **O1** itself, and it is genuinely an import (T5): nothing held composes into it, because the only held reduction runs the other way.

**Cost if wrong:** the corridor would treat the held MK^tP -> MKtP projection as if it were the reverse, or would treat the containment MKTP ⊆ MK^tP as a reduction, and would misplace the AC0[p] rung. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- a proof of MK^tP not in AC0[p] by any route (O2);
- a projection- or AC0-computable reduction MKtP <= MK^tP (O1);
- a proof of a two-sided weak relation between Kt and K^t at polynomial t (G3 closes);
- a proof that MK^tP is hard for NISZK_L under projections by a direct route (not through MKtP);
- a proof that no such reduction can exist (a separation of the measures under weak reductions);
- a proof of MK^tP not in TC0 (O4), which would subsume O2.

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

Read this session:

- Allender, E., "Vaughan Jones, Kolmogorov Complexity, and the New Complexity Landscape around Circuit Minimization", New Zealand Journal of Mathematics 52 (2021), 585-604. Read at <https://nzjmath.org/index.php/NZJMATH/article/download/148/63/458> (projections; measure table; AC0[p] and THRESHOLD∘MAJORITY corollaries for MKTP).
- Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212), 54:1-54:17; Theoret. Comput. Sci. 940(B) (2023), 206-224. Read at <https://eccc.weizmann.ac.il/report/2021/010/>, <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ISAAC.2021.54>, and <https://people.cs.rutgers.edu/~allender/papers/niszkl.pdf> (projection definition; abstract; carry-over to MKtP).
- Allender, E., "The New Complexity Landscape around Circuit Minimization", LATA 2020, LNCS 12038:3-16 (ECCC TR20-078). Read at <https://eccc.weizmann.ac.il/report/2020/078/download/> (K^t definition; MK^tP in NP/EXP; MCSP/MKTP remark).
- Golovnev, A., Ilango, R., Impagliazzo, R., Kabanets, V., Kolokolova, A., Tal, A., "AC0[p] Lower Bounds against MCSP via the Coin Problem", ICALP 2019 (LIPIcs 132), 66:1-66:15 (ECCC TR19-018). Read at <https://drops.dagstuhl.de/storage/00lipics/lipics-vol132-icalp2019/LIPIcs.ICALP.2019.66/LIPIcs.ICALP.2019.66.pdf> (Section 7, the MKTP bound).
- Allender, E., Garvía Bosshard, A., Musipatla, A., "A Note on Hardness under Projections for Graph Isomorphism and Time-Bounded Kolmogorov Complexity", ECCC TR20-158. Read at <https://eccc.weizmann.ac.il/report/2020/158/download/> (projections as one-bit-per-output reductions; MKTP hard for DET under projections).
- Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089 (rev. 1, 2026); STOC 2026. Read at <https://eccc.weizmann.ac.il/report/2025/089/revision/1/download/> (worst-case complexity of MK^tP unknown; Liu-Pass average-case characterization).

Read earlier, quoted here as carried context (not re-opened this session):

- Allender, Buhrman, Koucký, van Melkebeek, Ronneburger, "Power from Random Strings", ECCC TR02-028; FOCS 2002; SIAM J. Comput. 35(6):1467-1493 (2006) - measure inequalities and random-string nesting, via `loop_kt_transfer.md`.
- Brandt, N., "Lower Bounds for Levin-Kolmogorov Complexity", TCC 2024, IACR ePrint 2024/687 - MKtP not in DTIME[O(n)], via `loop_kt_transfer.md`.
- Cheraghchi, Hirahara, Myrisiotis, Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103 - branching-program bounds for MKTP/MKtP, via `loop_mktp_tc0.md`.
- Kabanets, Kolokolova, chain-rule paper - via `loop_mktp.md` and `loop_gap_mktp_alg.md`.

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :31, :40-41; Fig 4 :20-24, :27-31; Fig 6 :23, :26; Fig 8 :37, :39; Fig 9 :18-22, :54-60; Fig 12 :125-126, :130; Fig 13 :36, :115, :127-130; Fig 14 :3, :57-58, :61, :87-88, :139-161).

Prior loops: `PvNP-Lean/papers/loop_kt_transfer.md` (Run 1467), `loop_mktp.md`, `loop_mktp_tc0.md`, `loop_gap_mktp_alg.md`, `loop_kt_hardness.md`, `loop_kt_transfer.md`.
