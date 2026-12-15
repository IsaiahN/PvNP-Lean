# LOOP: THE WORST-CASE COMPLEXITY OF TOTAL MK^tP

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read or marked as owed. Every "cannot" is a figure line or a named reading.

---

## QUESTION

What is the **worst-case complexity of total MK^tP** - what is proven, what would a lower bound need, and what is the **smallest piece**?

Context (established, not re-derived): the K^t-hardness loop (`loop_kt_hardness.md`, Run 1463) found that the weakest nontrivial worst-case statement about K^t is already open, and named **O2** - one unconditional worst-case hardness result for total MK^tP, or a polynomial-time algorithm for it - as the smallest live piece on the road to the premise. This loop tests O2.

Notation, as given in the task and as used below:
- **K^t(x)** = the length of a shortest program p such that the universal machine U(p) prints x within t steps. (Kabanets-Kolokolova define the conditional form verbatim: "the length of a shortest program that, given y, prints x within t steps".)
- **MK^tP** = { (x, 1^t, 1^s) : K^t(x) ≤ s }, with t and s in unary.
- **MKTP** = { (y, θ) : KT(y) ≤ θ }, where KT(y) = min{ |d| + t : U^d(i) prints the i-th bit of y in time t for every i }. MKTP is a *different* problem from MK^tP: different program model (bit-wise random access vs whole-string printing), different measure. They are kept apart throughout (Fig 1 :22; Fig 13 :36-39).

Sub-questions:
1. What is MK^tP precisely, and what is proven about its complexity (upper and lower)?
2. Why are the partial variants NP-hard but the total problem open - what does the witness structure give?
3. What would a lower bound need - a natural property, a diagonalization, a reduction - and would it dodge the barriers?
4. If a polynomial-time algorithm existed for total MK^tP, what would collapse?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *the worst-case complexity of the total decision problem MK^tP.*

- **Arity.** Three places, not two: the **problem** (the language MK^tP over instances (x,1^t,1^s), whose yes-set is defined by an existential over programs and whose no-set is a universal over programs), the **witness** (a program p, |p| ≤ s, that prints x in t steps), and the **adversary** (an exact algorithm, an approximation algorithm, a reduction from SAT, or a lower-bound technique). A statement about the algorithm and a statement about the reduction are different statements about the same language, not two strengths of one (Fig 2 :31 "Independence, between two frames, is how little they draw on the same evidence").
- **Symmetry.** K^t is machine-invariant up to an additive O(log t): the choice of U is a convention, not a parameter. The instance is monotone in s (K^t(x) ≤ s is upward closed in s) and in t. The **partial** variant has an extra symmetry the total variant does not: the `*` positions are don't-cares, so the witness may print *any* string consistent with x. That single extra symmetry is where every NP-hardness result lives (see WORLD 2).
- **Scale.** The seat is the **proof**; the level is the **family** (parameterised by n and t); the game is a **worst-case instance** (there is no distribution in the worst-case question - the distribution belongs to the average-case question, a separate object); the lineage is the **reduction** or the **property**. A statement at one scale does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| the decision problem MK^tP | instances (x,1^t,1^s), witness programs p | bits (|p| ≤ s) and actions (t steps to verify) | the universal machine U |
| the complement (x with K^t(x) > s) | all programs of length ≤ s | a universal statement over programs | "no short program prints x in t steps" |
| the reduction (SAT → MK^tP) | the reduction, the assumed primitive | non-relativizing bits, randomness | SAT, or the primitive assumed (witness encryption, oracle) |
| the lower bound (MK^tP ∉ 𝒞) | the class 𝒞, the property/witness that separates | a measure the class cannot compute | the class's defining resource |
| the average case | the sampler, the heuristic | probability mass | uniform on {0,1}^n (Liu-Pass) |
| the proof route | the prover, the barrier (relativization, naturalization, oracle-independence) | a new atom | the record of the argument (Fig 10 :62-66) |

**Partition or union?** This is a **union** of overlapping conditions, not a partition: an upper bound (MK^tP ∈ NP), a restricted lower bound (MK^tP ∉ 𝒞 for small 𝒞), an unconditional lower bound (MK^tP ∉ P), a reduction (MK^tP NP-hard), and an average-case statement (Liu-Pass). By Fig 9 :57 "a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound" - so O2 is **unbundled** before it is searched: the easy side, the restricted-lower-bound side, the ceiling side, the reduction side, the average-case side.

**Order by dependency** (Fig 3): definition → upper bound (what is computable) → restricted lower bounds → NP-hardness reduction → MK^tP ∉ P → MK^tP ∉ P/poly → average-case. Upstream first: a lower bound with no upper bound is not yet a problem statement.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### What governs "in here or not": O2 is a verdict question

Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the narrowing: which one is it?"
→ O2 ("is the worst-case complexity of MK^tP decided?") is the **first** question, the verdict, not the lookup and not the narrowing. The verdict question is the one the figure says cannot be answered from inside:

Fig 9 :18-20 "φ* out of reach: nothing inside can prove that / the witness is always imported / → "it is not in here" cannot be proved from inside"
→ A lower bound for MK^tP is a proof of absence ("it is not in here, at this cost"). The figure's verdict is that this is exactly the shape that cannot be proved from inside a closure.

### What governs a proof of absence

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
→ "No algorithm in 𝒞 computes MK^tP" quantifies over **all** algorithms in 𝒞. A finite list of failed algorithms is not a proof; no experiment discharges it.

Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."
→ The two kinds of lower bound must be kept apart. A *ceiling* fact (the metaframe) and a *rung* fact (this atom) are different objects.

Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."
→ A restricted lower bound proved by more technique is still the same wall unless a new atom is imported. More search is not a verdict.

**Triangulated** (Fig 8 absence, Fig 9 sealed room, Fig 6 budget): three figures, different quantities, agreeing.

### What governs the route

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."
Fig 13 :115 "The set is closed. The arrangements are not. That gap is why import exists."
→ The route is an **import**: contact with a frame whose closure differs. Not a composition inside meta-complexity's own closure.

Fig 14 :139-141 "a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"
→ The **natural-property** route (constructive + large) is exactly the shape the Tether says cannot read the target. A natural property is excluded as the route.

Fig 14 :145-146 "The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :151-152 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it. Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"
→ A **diagonalization** is a self-reading; the figure says the limit cannot be self-certified.

**Triangulated** (Fig 6 closure, Fig 8 self-limit, Fig 13 gap, Fig 14 complementarity): the proof route does not exist from inside and must be imported.

### What governs the price

Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. ... Summing them into one figure is the error this names, not the fix for it."
→ K^t's **value** is a bit count (|p|); the **hardness of computing it** is priced in actions (t steps). MK^tP's witness is bits; its verification is actions. The two readings are held apart.

Fig 5 :42-43 "The acceptance test is a bargain, not a threshold."
→ "Worst-case" and "approximation factor" are conventions that must be named and paid, not assumed.

**Single-source** (Fig 12) on the two currencies; **single-source** (Fig 5) on the bargain.

### What governs per-object reading

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."
Fig 1 :27 "They are frame-internal. A frame cannot score itself with a quantity it also produces."
Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."
Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
→ MKTP and MK^tP, the worst-case and the average-case, the algorithm and the reduction: each is read separately, never averaged.

### What governs the verifier

Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
→ A reduction whose verifier itself computes K^t is not a hardness proof; the witness must be produced, not re-derived by the checker.

### Where the Tether is silent

No figure line says whether MK^tP is or is not NP-hard, in P, or in P/poly, nor which import would supply the proof. The figures govern the **shape** of the claim and the **route** it must take. That is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read, with author, venue, year. (At most five searches; MKTP and MK^tP kept apart.)

### 1. Kabanets & Kolokolova - the worst-case status and the Chain-Rule pin

Kabanets, V., Kolokolova, A., "Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089 (2025); revision 1 retitled "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity"; STOC 2026, pp. 641-652. Read at ECCC TR25-089 (abstract, and the passage quoted):

- "While the worst-case complexity of MK^tP is yet unknown, its average-case complexity (in the error-prone setting of average-case complexity) has been characterized by Liu and Pass [LP20] who showed that MK^tP is hard on average if and only if one-way functions exist; this equivalence was later extended also to the case of McK^tP [LP22b]."
- "For the conditional Kolmogorov complexity K^t(x|y), the corresponding minimization problem McK^tP is known to be NP-hard (under randomized reductions) in the sublinear time-bound regime when t ≪ |y| [Hir22; LP22b]; ... The problem McK^tP is shown to be NP-hard also for t ≥ |y|, but only under the additional cryptographic assumption of the existence of secure witness encryption [HIR23]. Hirahara [Hir20b] shows that conditional K^{t,SAT} ... is NP-hard to compute. For a random oracle O, the oracle version MK^{t,O}P is also known to be NP-hard [Ila23]."
- The central theorem (abstract): "Chain Rule for conditional K^t with error e(N,t) ≤ o(N) is equivalent to the conjunction of the following two statements: (a) E ⊄ io SIZE[2^{o(n)}], and (b) Gap McK^tP ∈ promise-P, where Gap McK^tP is a promise problem to distinguish between inputs (x,y,1^s) with K^t(x|y) ≤ s and those with K^{poly(t)}(x|y) > s + o(|x|)."
- "Assuming Gap McK^tP is NP-hard (which is true under cryptographic assumptions [Huang et al., STOC'23]), the equivalence above would simplify to ``the Chain Rule ... holds iff NP = P''".
- Lemma 3.4: "If ... Gap_{τ,δ} MK^tP ∈ promise-P, then there is a P-computable natural property for K^t(x) on n-bit strings x with usefulness s(n,t) = n − δ(n,t) − 3."

Reads: the **total** worst-case problem MK^tP is not known NP-hard and not known in P. All unconditional NP-hardness is for variants (partial, conditional, sublinear-time, oracle, or under assumptions). The *gap* version is the object the Chain Rule and natural properties are equivalent to.

### 2. Hirahara - NP-hardness of the partial variants and the barriers

Hirahara, S., "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022, pp. 968-979 (ECCC TR22-119). Read at the FOCS/ECCC abstract and the barrier discussion:

- Abstract: "We prove NP-hardness of the partial function variant of MCSP as well as other meta-computational problems, such as the problems MKTP* and MINKT* of computing the time-bounded Kolmogorov complexity of a given partial string, under randomized polynomial-time reductions." "Our result is provably non-relativizing".
- On the barriers: "Kabanets and Cai [KC00] showed that if MCSP is NP-hard under deterministic "natural" reductions, then EXP ⊄ P/poly. ... A subsequent line of work improved this barrier result of [KC00] to more general types of reductions, such as "non-natural" reductions [MW17], nonadaptive deterministic reductions [HP15], adaptive deterministic reductions [HW16; SS20]."
- "To avoid this barrier, one may be tempted to consider randomized reductions. A randomized reduction can easily produce a function with high circuit complexity, as a random function has high circuit complexity with high probability; thus, the barriers mentioned above do not apply to randomized reductions."
- "Hirahara [Hir18; Hir21] developed non-black-box but relativizing reduction techniques ...; we developed black-box but non-relativizing reduction techniques. What remains is to combine these proof techniques to simultaneously overcome black-box and relativization barriers."

Reads: the NP-hardness is for the **partial** variant, by a reduction that is explicitly non-relativizing, and the barrier analysis says the remaining route is a simultaneous black-box/non-relativizing technique. The total problem is untouched.

### 3. Allender, Buhrman, Koucký, van Melkebeek, Ronneburger - the KT measure

"Power from Random Strings", FOCS 2002, pp. 669-678; SIAM J. Comput. 35(6):1467-1493, 2006. Read at the ECCC TR02-028 / SICOMP abstract:

- The measures: "Let R_C, R_{Kt}, R_{KS}, R_{KT} be the sets of strings x having complexity at least |x|/2, according to the usual Kolmogorov complexity measure C, Levin's time-bounded Kolmogorov complexity Kt, a space-bounded Kolmogorov measure KS, and a new time-bounded Kolmogorov complexity measure KT, respectively."
- "R_{KS} and R_{Kt} are complete for PSPACE and EXP, respectively, under P/poly-truth-table reductions."
- "The Discrete Log, Factoring, and several lattice problems are solvable in BPP^{R_{KT}}."

Reads: KT is the measure polynomially related to circuit size; K^t is Levin's measure. They are different objects. The K^t measure's high-complexity set is EXP-complete under P/poly-tt reductions; the KT measure gives the cryptographic hardness. This is why the MKTP literature and the MK^tP literature do not transfer automatically.

### 4. Allender, Gouwar, Hirahara, Robelle - MKTP's lower bounds

"Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212), ECCC TR21-010. Read at the abstract:

- "Both MKTP and MCSP are hard for SZK (Statistical Zero Knowledge) under BPP-Turing reductions; neither is known to be NP-complete."
- "if MCSP (or MKTP) is in P/poly, then there are no cryptographically-secure one-way functions."
- "MKTP is hard for the (apparently larger) class NISZKL under not only ≤^{NC0}_m reductions but even under projections. Also MKTP is hard for NISZK under ≤^{P/poly}_m reductions."
- Also read (Allender & Hirahara, MFCS 2017): "MKTP is not in AC0[p]" for any prime p, and under OWFs the approximation is NP-intermediate.

Reads: MKTP's unconditional lower bounds are real but restricted (SZK-hard, DET/NISZK-hard, ∉ AC0[p]). None is NP-hardness; none is a poly algorithm.

### 5. Branching-program lower bounds for MKTP

"One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103. Read at the theorem:

- Theorem 4: "The size of a branching program computing MKTP is at least Ω(N² / log² N). The size of a non-deterministic branching program or a parity branching program computing MKTP is at least Ω(N^1.5 / log N)."

Reads: the strongest unconditional lower bounds for MKTP are against restricted (branching-program) models. They are not NP-hardness and not ∉ P.

### 6. Goldberg & Kabanets - consequences of randomized reductions

Goldberg, H., Kabanets, V., "Consequences of Randomized Reductions from SAT to Time-Bounded Kolmogorov Complexity", APPROX/RANDOM 2024 (LIPIcs), ECCC TR24-120. Read at the abstract:

- "Under a derandomization assumption, for any constant δ > 0, if approximating K^t complexity within n^δ additive error is hard for SAT under an honest randomized non-adaptive Turing reduction running in time polynomially less than t, then NP = coNP."
- "If computing K^t complexity is hard for SAT under reductions as in Item 1, then the average-case hardness of NP is equivalent to the existence of one-way functions. That is, "Pessiland" is excluded."

Reads: even a randomized reduction from SAT to K^t carries heavy consequences. The reduction side is not free.

### 7. Ren & Santhanam - the relativization barrier

Ren, H., Santhanam, R., "A Relativization Perspective on Meta-Complexity", STACS 2022 (LIPIcs 219), ECCC TR21-089. Read at the abstract:

- "We show that a relativization barrier applies to many important open questions in meta-complexity." "Natural proofs do not exist, and neither do auxiliary-input one-way functions" in a relativized world.

Reads: the hardness of meta-complexity is not a single-world fact; the relativized worlds split it.

### 8. Hardness magnification

"Hardness Magnification for all Sparse NP Languages", IEEE (FOCS/CCC), 2019. Read at the abstract:

- "it was shown that minor (n^{1+ε}-style) lower bounds for MCSP[2^{o(m)}] or MKtP[2^{o(m)}] would imply breakthrough circuit lower bounds such as NP ⊄ P/poly, NP ⊄ NC1, or EXP ⊄ P/poly."

Reads: a worst-case lower bound for MKtP is not isolated - a weak one would magnify to a major circuit lower bound. That is what makes the worst-case question heavy, and it is a fact about the shape of the bound, not a claim that the bound is achievable.

---

## TRIANGULATE

**Figures' verdict (triangulated):** O2 is a **verdict** question (Fig 9 :6-8), it asks for a proof of absence (Fig 8 :39; Fig 9 :44), and every proof of absence is a proof from inside a closure unless an atom is imported (Fig 6 :23; Fig 8 :32, :54; Fig 13 :115). The natural-property route is excluded (Fig 14 :139-141); a self-reading diagonalization is excluded (Fig 14 :151-152; Fig 8 :40). The proof must import. Three or more low-overlap figures agree.

**World: corroborates.**

| figure claim | world source | match |
|---|---|---|
| worst-case MK^tP is not settled | Kabanets-Kolokolova 2025: "the worst-case complexity of MK^tP is yet unknown" | corroborates |
| hardness is proven only for variants | Hirahara FOCS 2022 (partial); Kabanets-Kolokolova (conditional, sublinear, oracle, witness-encryption) | corroborates |
| a proof of absence is expensive | Hirahara FOCS 2022: natural deterministic reductions → EXP ⊄ P/poly; Ren-Santhanam: relativized worlds split it | corroborates (barriers named) |
| restricted lower bounds can be held | Allender et al.: MKTP SZK-hard, ∉ AC0[p], branching-program Ω(N²/log²N) | corroborates (for MKTP, not MK^tP) |
| the natural route is the target's complement | Kabanets-Kolokolova Lemma 3.4: Gap MK^tP ∈ promise-P ⟺ a P-computable natural property for K^t | corroborates (it makes the route explicit) |
| the average case is a separate object | Kabanets-Kolokolova quoting Liu-Pass: average-case MK^tP hard ⟺ OWF | corroborates |
| a weak worst-case bound magnifies | Hardness magnification: n^{1+ε} for MKtP ⟹ NP ⊄ P/poly | corroborates |

**What the world adds that the figures do not:** the exact landscape - MK^tP ∈ NP ∩ EXP; SZK/DET/NISZK-hardness and AC0[p] and branching-program lower bounds for the KT problem; the Chain-Rule ⟺ (E ⊄ io-SIZE ∧ Gap MK^tP ∈ promise-P) pin; the natural-property ⟺ gap-algorithm pin; the barrier ledger (Kabanets-Cai, Murray-Williams, Hitchcock-Pavan, Hirahara-Watanabe); and the magnification.

**Tension recorded, not a conflict:** the world proves NP-hardness for the *partial* MKTP* and MINKT* (Hirahara) while the total problem is open. This is not a contradiction: the partial variant has the `*`-symmetry the total one lacks (DOMAIN CENSUS, symmetry), so the two are different objects (Fig 1 :22; Fig 13 :36-39). No world source contradicts a figure.

**Single-source:** the two-currency pricing (Fig 12); the "bargain not threshold" (Fig 5); the Chain-Rule equivalence (Kabanets-Kolokolova, one paper).

---

## THE LEGO LIST

Narrowed pieces. **HELD** = met as stated, with the source. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD (proven unconditionally, or proven for a named variant)

- **H1 - MK^tP ∈ NP.** The witness is a program p with |p| ≤ s that prints x in t steps; verify by simulating U(p) for t steps. (Elementary from the definition; consistent with Kabanets-Kolokolova's "worst-case complexity ... yet unknown".)
- **H2 - MK^tP ∈ DTIME(2^{O(n)}·poly(t)).** Brute force: enumerate programs of length ≤ s and simulate each for t steps. So MK^tP ∈ EXP.
- **H3 - the easy bounds.** K^t(x) ≤ |x| + O(1) (print x literally), and K(x) ≤ K^t(x). (Elementary.)
- **H4 - trivial approximation.** Outputting |x| is a (d log n)-approximation of K^t with probability ≥ 1-1/n^d over random x. (Liu-Pass, quoting Trakhtenbrot.)
- **H5 - the average case.** OWF exists ⟺ K^t is mildly hard-on-average (Liu-Pass 2020, both directions; quoted in Kabanets-Kolokolova).
- **H6 - NP-hardness of partial variants.** MKTP*, MINKT*, partial MCSP are NP-hard under randomized poly-time reductions (Hirahara FOCS 2022), non-relativizing.
- **H7 - NP-hardness of conditional variants.** McK^tP is NP-hard under randomized reductions for t ≪ |y|; for t ≥ |y| under witness encryption (HIR23); K^{t,SAT}; MK^{t,O}P for a random oracle (Ila23). (Kabanets-Kolokolova's ledger.)
- **H8 - MKTP's restricted lower bounds (KT, not K^t).** MKTP and MCSP are SZK-hard under BPP-Turing reductions (Allender et al.); MKTP ∉ AC0[p] (Allender-Hirahara); MKTP branching-program size Ω(N²/log²N) (STACS 2021); MKTP is NISZK/DET-hard (ISAAC 2021).
- **H9 - Gap McK^tP NP-hard under cryptographic assumptions.** (Huang et al., STOC'23, as quoted in Kabanets-Kolokolova.)
- **H10 - the Chain-Rule pin.** Chain Rule for K^t with error o(N) ⟺ (E ⊄ io-SIZE[2^{o(n)}] ∧ Gap MK^tP ∈ promise-P). (Kabanets-Kolokolova.)
- **H11 - the natural-property pin.** Gap MK^tP ∈ promise-P ⟺ a P-computable natural property for K^t with usefulness n-δ-3. (Kabanets-Kolokolova, Lemma 3.4.)
- **H12 - the P/poly collapse.** If MCSP (or MKTP) ∈ P/poly then no one-way functions exist. (Allender-Gouwar-Hirahara-Robelle, ISAAC 2021.)
- **H13 - magnification.** n^{1+ε}-style lower bounds for MCSP[2^{o(m)}] or MKtP[2^{o(m)}] imply NP ⊄ P/poly, NP ⊄ NC1, or EXP ⊄ P/poly. (Hardness magnification, 2019.)

### OWED (named, not proven)

- **O-A - MK^tP ∉ P.** *This implies P ≠ NP* (MK^tP ∈ NP): it is the route-ceiling, not a rung. Named, not attempted.
- **O-B - MK^tP ∉ P/poly.** *This implies NP ⊄ P/poly.* Also a ceiling.
- **O-C - NP-hardness of total MK^tP** (unconditional, any reduction). Blocked by relativization (Ko 1991, as Hirahara notes), the Kabanets-Cai natural-reduction barrier, Murray-Williams, Hitchcock-Pavan, Hirahara-Watanabe oracle-independence. The only successes are randomized reductions on partial variants.
- **O-D - MK^tP ∈ P** (a poly algorithm). The other horn. By H5, if K^t ∈ FP then K^t is not mildly hard-on-average, so OWFs do not exist (derived; see VERDICT).
- **O-E - Gap MK^tP ∈ promise-P.** A worst-case algorithm for the gap version. By H10-H11 it would prove the Chain Rule (given E ⊄ io-SIZE) and is equivalent to a natural property. It is the *weakest* algorithmic target: it is easier than MK^tP ∈ P.
- **O-F - MK^tP ∉ TC0 (or ∉ NC1).** The next restricted rung above the held AC0[p] result for MKTP. *This implies NP ⊄ TC0* (MK^tP ∈ NP), a circuit lower bound, but not P ≠ NP. Named, not attempted.
- **O-G - a non-relativizing, non-natural, non-oracle-independent reduction** that simultaneously overcomes the black-box and relativization barriers (Hirahara FOCS 2022 names this as the remaining route).

### UNREACHABLE (named reading)

- **U1 - an unconditional MK^tP ∉ P proved from inside the meta-complexity closure, without an import.** Under Fig 9 :18-20 ("φ* out of reach: nothing inside can prove that"; "the witness is always imported"), Fig 6 :23 ("No frame escapes its own closure"), Fig 8 :39 ("a search that finds nothing is never a proof of absence"). The reading is the figures' own; it is a verdict about the route, not about MK^tP.
- **U2 - the natural-property route.** Under Fig 14 :139-141 ("constructivity and largeness are complementary; the universal reader cannot read the protected target"). The world's H11 shows the natural property is equivalent to a gap algorithm, so this is the same exclusion read twice.
- **U3 - pure diagonalization against P.** Under Fig 8 :34-37 and :40 ("These prove the metaframe is underivable. They do not prove any particular atom is far away.").

### GAP

- **G1 - KT vs K^t.** MKTP's lower bounds (H8) are for a different measure than MK^tP's. No source transfers them. The two are read separately (Fig 13 :36-39).
- **G2 - the input convention.** t in unary vs binary changes what "poly-time" means; no source I read pins the convention for MK^tP's worst-case question. MK^tP ∈ NP holds for t in unary and polynomial.
- **G3 - the two currencies.** K^t's value is a bit count; its hardness is priced in actions (Fig 12 :125-130). No source states a single quantity that prices both.
- **G4 - the import's direction.** Fig 6 :29-30 says reachability is two questions: inward (is our representation adequate) and outward (does another frame hold it). Which import would close MK^tP is named by no figure and no source.

---

## VERDICT

**What MK^tP is, and what is proven (sub-question 1).** MK^tP = {(x,1^t,1^s) : K^t(x) ≤ s}: given a string, a time bound and a size bound, is there a program of length ≤ s that prints x in t steps? It is in **NP** (the witness is the program) and in **EXP** (brute force). No **unconditional NP-hardness** and no **polynomial-time algorithm** is known for the total problem - Kabanets-Kolokolova's "the worst-case complexity of MK^tP is yet unknown". What *is* proven: NP-hardness of partial variants (Hirahara, randomized, non-relativizing), of conditional and oracle variants (HIR23, Ila23, Hirahara), of the gap version under cryptographic assumptions (Huang et al.); and for the KT variant, SZK/NISZK/DET-hardness, ∉ AC0[p], and branching-program lower bounds. MKTP and MK^tP are different problems and are not averaged.

**Why partial is NP-hard and total is open (sub-question 2) - what the witness structure gives.** In the partial variant the input has `*` positions; a witness need only be *consistent* with the fixed bits. A reduction from SAT can therefore hide a hard function on the `*` coordinates while the Yes-instance is witnessed by a short program that knows an assignment, and the No-case must argue only that *every* consistent string is complex - a statement with quantifier structure the reduction can control (Hirahara's proof quantifies a program's "knowledge" by conditional Kolmogorov complexity and shows no small program knows many random functions). In the total variant x is a full string: the Yes-case forces x to be genuinely compressible, and the No-case must prove *x itself* has high K^t - a universal statement over all programs, which is exactly the shape of a circuit lower bound. The `*`-symmetry is the whole difference (DOMAIN CENSUS, symmetry; Fig 1 :22).

**What a lower bound would need (sub-question 3).** Three shapes, each with its own status:
- *A reduction (NP-hardness).* Needs to be non-relativizing (Ko 1991) and to survive the Kabanets-Cai barrier (a natural deterministic reduction would give EXP ⊄ P/poly), Murray-Williams (AC0 reductions would give NP ⊄ P/poly), Hitchcock-Pavan, and Hirahara-Watanabe (oracle-independent reductions fail). Randomized reductions dodge the barrier but have only reached partial variants. Hirahara names the remaining route as simultaneously black-box and non-relativizing.
- *A natural property.* By H11 it is equivalent to Gap MK^tP ∈ promise-P; by Razborov-Rudich it is blocked against strong classes if OWFs exist; and by Fig 14 :139-141 the Tether excludes it as the route.
- *A diagonalization.* MK^tP ∈ NP, so diagonalizing against P is proving NP ⊄ P. Fig 8 :40 says a diagonalization proves the metaframe underivable, not that any particular atom is far away.
Would it dodge the barriers? Only an import would - a new technique that is non-relativizing, non-natural and not oracle-independent. No such technique exists in the sources for the total problem.

**The ceilings, held apart (per-object, never averaged).** Each target sits at a different height:
- MK^tP ∉ TC0 ⟹ NP ⊄ TC0 (a circuit lower bound; *not* P ≠ NP).
- MK^tP ∉ P ⟹ P ≠ NP (the route-ceiling).
- MK^tP ∉ P/poly ⟹ NP ⊄ P/poly.
- MK^tP NP-hard under a natural reduction ⟹ EXP ⊄ P/poly (Kabanets-Cai shape).
- Gap MK^tP ∈ promise-P ⟹ the Chain Rule, given E ⊄ io-SIZE (an algorithm; *consistent with* P = NP).
These are five different statements. I make none of the lower-bound ones, and claim no separation.

**If a poly algorithm existed for total MK^tP (sub-question 4) - what would collapse.** If K^t ∈ FP (for a fixed polynomial t), then K^t is not mildly hard-on-average; by Liu-Pass's equivalence (H5) **one-way functions would not exist** (derived from the quoted theorem, not quoted itself). That collapses Minicrypt and Cryptomania - no PRGs from OWFs, no public-key cryptography - and leaves Algorithmica, Heuristica or Pessiland. It also matches H12 (MKTP ∈ P/poly ⟹ no OWF). Further, if MK^tP were also NP-hard, then P = NP; so a poly algorithm and the NP-hardness horn cannot both hold unless P = NP. It does *not* by itself imply P = NP: a poly algorithm is consistent with NP ⊄ P.

**The smallest live piece (sub-question 5).** O2 is a union and is unbundled (Fig 9 :54-58). The honest ladder:
- The smallest *held* pieces are the restricted lower bounds for the KT problem (H8) and the elementary NP/EXP upper bounds (H1-H2).
- The smallest *live algorithmic* piece is **O-E: Gap MK^tP ∈ promise-P** - the weakest algorithmic target (a gap algorithm is easier than an exact one), equivalent to the Chain Rule (H10) and to a natural property (H11), and *consistent with* P = NP, so it is not ceiling-blocked.
- The smallest *live lower-bound* piece is **O-F: MK^tP ∉ TC0 (or NC1)** - the next rung above AC0[p], implying a circuit lower bound but not P ≠ NP.
- **MK^tP ∉ P (O-A) is not the smallest piece**: it implies P ≠ NP and is therefore the ceiling, not a rung. It is UNREACHABLE as an unconditional claim from inside (U1).
- **NP-hardness of total MK^tP (O-C)** is barrier-blocked, not small.

So the smallest live piece is the **gap problem, read from the algorithm side (O-E)**, with the **TC0/NC1 rung (O-F)** as the smallest live lower bound - two pieces, held apart, not one.

**Cost if wrong:** the corridor would treat "MK^tP ∉ P" as a rung when it is the ceiling (it implies P ≠ NP), and would spend effort attempting a lower bound that is a P vs NP proof in disguise. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- an unconditional worst-case lower bound for total MK^tP against a class containing P (equivalently a P ≠ NP proof), or a poly algorithm for it;
- an NP-hardness proof for total MK^tP under any reduction;
- Gap MK^tP ∈ promise-P (which, with E ⊄ io-SIZE, would prove the Chain Rule);
- a proof that MKTP's restricted lower bounds transfer to MK^tP (G1 would close);
- a natural, non-relativizing, non-oracle-independent reduction that overcomes the Kabanets-Cai barrier (O-G).

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

- Kabanets, V., Kolokolova, A., "Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089 (2025); rev. 1 "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity"; STOC 2026, 641-652. DOI 10.1145/3798129.3800780. <https://eccc.weizmann.ac.il/report/2025/089/>
- Hirahara, S., "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022, 968-979. DOI 10.1109/FOCS54457.2022.00095. <https://eccc.weizmann.ac.il/report/2022/119/>
- Allender, E., Buhrman, H., Koucký, M., van Melkebeek, D., Ronneburger, D., "Power from Random Strings", FOCS 2002, 669-678; SIAM J. Comput. 35(6):1467-1493, 2006. DOI 10.1137/050628994. <https://eccc.weizmann.ac.il/report/2002/028/>
- Allender, E., Gouwar, J., Hirahara, S., Robelle, C., "Cryptographic Hardness under Projections for Time-Bounded Kolmogorov Complexity", ISAAC 2021 (LIPIcs 212). DOI 10.4230/LIPIcs.ISAAC.2021.54. <https://eccc.weizmann.ac.il/report/2021/010/>
- Allender, E., Hirahara, S., "New Insights on the (Non-)Hardness of Circuit Minimization and Related Problems", MFCS 2017 (LIPIcs 83). DOI 10.4230/LIPIcs.MFCS.2017.54.
- "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", STACS 2021 (LIPIcs 187), ECCC TR20-103. DOI 10.4230/LIPIcs.STACS.2021.23.
- Goldberg, H., Kabanets, V., "Consequences of Randomized Reductions from SAT to Time-Bounded Kolmogorov Complexity", APPROX/RANDOM 2024 (LIPIcs). DOI 10.4230/LIPIcs.APPROX/RANDOM.2024.51. <https://eccc.weizmann.ac.il/report/2024/120/>
- Ren, H., Santhanam, R., "A Relativization Perspective on Meta-Complexity", STACS 2022 (LIPIcs 219). DOI 10.4230/LIPIcs.STACS.2022.54. <https://eccc.weizmann.ac.il/report/2021/089/>
- "Hardness Magnification for all Sparse NP Languages", IEEE 2019. (IEEE Xplore document 8948681.)
- Liu, Y., Pass, R., "On One-way Functions and Kolmogorov Complexity", FOCS 2020, 1243-1254. DOI 10.1109/FOCS46700.2020.00118. <https://eprint.iacr.org/2020/423> (quoted via Kabanets-Kolokolova).
- Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22, :27-28; Fig 2 :31, :40-41; Fig 5 :42-43; Fig 6 :21, :23, :49; Fig 8 :32, :39-40, :54; Fig 9 :6-8, :16-20, :32, :44, :54-58, :60; Fig 10 :42; Fig 12 :125-130; Fig 13 :36-39, :115, :133-139; Fig 14 :139-141, :145-146, :151-152, :157, :160).
- Prior loop: `PvNP-Lean/papers/loop_kt_hardness.md` (Run 1463; names O2).
