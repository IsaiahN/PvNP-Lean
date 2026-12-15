# LOOP: UNCONDITIONAL HARDNESS OF K^t

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read or marked as owed. Every "cannot" is a figure line or a named reading.

---

## QUESTION

What is **proven** about the hardness of time-bounded Kolmogorov complexity K^t, what would an **unconditional hard-on-average proof** need, and what is the **smallest piece**?

Context (established, not re-derived): the hard-family-spec loop (`loop_hard_family_spec.md`) found K^t the closest candidate to the premise - a single fixed natural problem on the uniform distribution, action-priced, at the record boundary - failing rows 2 (average-case), 5 (all algorithms) and 7 (non-relativizing / non-natural), with average-case hardness **equivalent to the premise**. This loop tests its named reversal condition: an unconditional hard-on-average proof for K^t.

Sub-questions:
1. What is proven unconditionally about computing K^t (upper bounds, lower bounds, NP-hardness of related problems)?
2. What exactly would "K^t mildly hard-on-average" mean, and what is its status?
3. Why is it equivalent to OWF (Liu-Pass) - which direction is the obstruction?
4. What would an unconditional proof need - a natural property, a diagonalization, a reduction?
5. What is the smallest live piece?

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *what is proven, unconditionally, about the hardness of the fixed family K^t.*

- **Arity.** Three places, not two: the **function** (K^t_U, which depends on a universal machine U, a time bound t, and the input x of length n), the **distribution** (uniform on {0,1}^n), and the **adversary** (a PPT heuristic, an exact algorithm, or a β-approximator). A hardness claim relates all three. Two claims differing only in the adversary are one claim read twice (Fig 2 :31).
- **Symmetry.** The family is machine-invariant up to an additive constant: K^t_U and K^t_{U'} differ by O(1) (or O(log t) in the time-bounded case) - so the choice of U is a convention, not a parameter. Witnesses (short programs) are interchangeable: any program of length ≤ s that prints x in t steps is a witness, which is the any-preimage symmetry. Adversaries differing by relabelling outputs are one adversary.
- **Scale.** The seat is the **proof**; the level is the **family** (parameterised by n and t); the game is the **distribution over x**; the lineage is the **reduction**. A statement at one scale does not transfer silently to another (Fig 4 :20 "Only the actors, the currency and the anchor change.").

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| the function K^t | strings x, programs p | bits of description | the universal machine convention U |
| the distribution | the sampler | probability mass | uniform on {0,1}^n, fixed not chosen |
| the adversary | heuristic H, exact algorithm, β-approximator | **actions** (time) | success fraction over uniform x |
| the worst-case witness | verifier of "K^t(x) ≤ s" | bits of the program | the program's actual output within t steps |
| the reduction | Liu-Pass, Hirahara reductions | non-relativizing bits | the primitive or worst-case problem assumed |
| the proof | prover, the barrier (relativization, naturalization) | a new atom | the record of the argument (Fig 10 :62-66) |

**Partition or union?** The question is a **union** of overlapping conditions: an upper bound, a worst-case lower bound, an average-case lower bound, and a barrier. A case in two conditions is a specific compound, not a harder case of either (Fig 9 :54-58). Unbundled: the **easy side** (upper bounds), the **worst-case side**, the **average-case side**, the **proof route**.

**Order by dependency** (Fig 3): definition → upper bound (what is computable) → worst-case hardness → average-case hardness → the equivalence → the proof route. Upstream first: a claim with no upper bound is not yet a problem statement.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### What governs "hard on average"

Fig 6 :49-50 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."
→ Average-case hardness is the **third** reachability question: the wall does not move, only the fraction of the space visited. A HoA statement is a statement about the budget, not about the wall.

Fig 8 :40-41 "Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."
→ The two readings must be kept apart. An average-case hardness proof is a *budget* fact; if it is ever confused with a *wall* fact, the instruction is wrong.

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."
→ Read K^t per string x; the fraction over strings is a separate object from any single K^t(x) reading. Never average the two.

**Triangulated** (Fig 6 closure vs Fig 8 budget vs Fig 1 per-object): three figures, different quantities, agreeing.

### What governs the universal quantifier

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
→ "No PPT algorithm computes K^t on more than 1-1/p of inputs" quantifies over **all** algorithms. A finite list of failed attacks is not a proof; no experiment discharges it.

Fig 10 :42 "A verifier that can reconstruct the claim cannot verify it."
→ The proof's own checker must not itself compute K^t. A reduction whose verifier can produce the witness is not a hardness proof.

**Triangulated** (Fig 8 absence, Fig 9 sealed room, Fig 10 verifier office - three low-overlap figures). This is the row nothing tests.

### What governs the proof route

Fig 8 :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means."
Fig 8 :34 "A frame cannot reach its own metaframe. Godel's second theorem: a consistent system cannot prove its own consistency. Tarski: truth for a language is not definable within that language."
Fig 8 :37 "A frame cannot certify its own limit. Chaitin: beyond a fixed constant, no system proves that any object exceeds its own complexity."
Fig 8 :40 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away."

→ **Strain test on Fig 8 :37.** This line is about *provability inside a formal system* for the *unbounded* K, which is uncomputable. K^t is computable by brute force (a program of length ≤ n can be enumerated and simulated for t steps), so its **value** is not unprovable in the Chaitin sense. Applied directly to K^t, the line governs a different quantity - a domain error. What does transfer is its structural content, which Fig 14 :152 states: "the limit cannot be self-certified; the witness is always imported." The transferable claim is about the *route*, not the value: a proof of hardness cannot certify itself from inside the frame it is proving hardness of.

Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."

→ The route must be an **import**: contact with a frame whose closure differs. Not a composition inside meta-complexity's own closure.

Fig 14 :139-141 "constructivity and largeness are complementary; the universal reader cannot read the protected target"
→ The natural-proofs shape (constructive + large) is exactly the shape the Tether says cannot read the target. A natural property is excluded as the route.

Fig 14 :145-146 "The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :151-152 "a composition holding two readings in one pass at preserved cost would end the duality; its proven non-existence would complete it. Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

**Triangulated** (Fig 8 self-limit, Fig 6 closure, Fig 14 complementarity): the proof route is a route that does not exist from inside, and must be imported.

### What governs the price

Fig 12 :125-130 "A composition costs in two currencies, and they do not add. Bits price the description. Actions price finding out whether it holds. ... Summing them into one figure is the error this names, not the fix for it."
→ K^t's *value* is a bit count; the *hardness of computing it* is priced in actions. The two readings are held apart.

Fig 5 :42-43 "The acceptance test is a bargain, not a threshold."
→ "Mild" (1-1/p) is a convention, and it must be named and paid, not assumed to convert into "negligible" silently.

**Single-source** (Fig 12) on the two currencies; **single-source** (Fig 5) on the bargain.

### Where the Tether is silent

No figure line says whether K^t is or is not hard, nor which import would supply the proof. The figures govern the **shape** of the claim and the **route** it must take. That is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read, with author, venue, year.

### 1. Liu & Pass - the K^t ⟺ OWF equivalence

Liu, Y., Pass, R., "On One-way Functions and Kolmogorov Complexity", FOCS 2020, pp. 1243-1254 (IACR ePrint 2020/423; ECCC TR20-052; arXiv:2009.11514). Read at ePrint 2020/423 and at the ECCC/arXiv full text:

- Abstract: "For every polynomial $t(n)\geq(1+\varepsilon)n$, $\varepsilon>0$, the following are equivalent: - One-way functions exists ...; - $t$-time bounded Kolmogorov Complexity, $K^t$, is mildly hard-on-average (i.e., there exists a polynomial $p(n)>0$ such that no PPT algorithm can compute $K^t$, for more than a $1-\frac{1}{p(n)}$ fraction of $n$-bit strings)."
- Theorem 1.2: "If $K^{poly}$ is mildly hard-on-average, then for every constant $d$, $K^{poly}$ is mildly hard-on-average to $(d\log n)$-approximate."
- On the easy side (Trakhtenbrot, quoted in the paper): "there is a trivial heuristic approximation algorithm that succeeds with probability approaching 1 (for large enough n): Given x, simply output |x|." And: "this trivial algorithm produces a $(d\log n)$-approximation with probability $\geq 1-1/n^d$ over random $n$-bit strings."
- Theorem 3.1: "(a) The existence of one-way functions. (b) The existence of a polynomial $t(n)>2n$ such that $K^t$ is mildly hard-on-average. (c) For every constant $d$, the existence of a polynomial $t_0(n)$ such that for every polynomial $t(n)\geq t_0(n)$, $K^t$ is mildly hard-on-average to $(d\log n)$-approximate." Proof structure, verbatim: "We prove Theorem 3.1 by showing that (b) implies (a) (in Section 4) and next that (a) implies (c) (in Section 5). Finally, (c) trivially implies (b)."
- Theorem 4.1: "Assume there exists polynomials $t(n)>2n$, $p(n)>0$ such that $K^t$ is $1/p$-HoA. Then there exists a weak OWF f (and thus also a OWF)."

Reads: the equivalence is **both directions, proven**. Neither direction is missing.

### 2. Kabanets & Kolokolova - the worst-case status

Kabanets, V., Kolokolova, A., "Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089, 2025. Read at source:

- "While the worst-case complexity of MK^tP is yet unknown, its average-case complexity ... has been characterized by Liu and Pass [LP20] who showed that MK^tP is hard on average if and only if one-way functions exist; this equivalence was later extended also to the case of McK^tP [LP22b]."
- "For the conditional Kolmogorov complexity K^t(x|y), the corresponding minimization problem McK^tP is known to be NP-hard (under randomized reductions) in the sublinear time-bound regime when t ≪ |y| [Hir22; LP22b]; ... The problem McK^tP is shown to be NP-hard also for t ≥ |y|, but only under the additional cryptographic assumption of the existence of secure witness encryption [HIR23]. Hirahara [Hir20b] shows that conditional K^{t,SAT} ... is NP-hard to compute. For a random oracle O, the oracle version MK^{t,O}P is also known to be NP-hard [Ila23]."

Reads: the **total** worst-case problem MK^tP is not known NP-hard and not known in P. All NP-hardness is for variants (partial, conditional, sublinear-time, oracle, or under assumptions).

### 3. Hirahara - NP-hardness of partial meta-complexity

Hirahara, S., "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022, pp. 968-979 (ECCC TR22-119). Read at the FOCS/ECCC abstract:

- "We prove NP-hardness of the partial function variant of MCSP as well as other meta-computational problems, such as the problems MKTP* and MINKT* of computing the time-bounded Kolmogorov complexity of a given partial string, under randomized polynomial-time reductions."
- "We observe that mildly improving our inapproximability factor is sufficient to exclude Heuristica, i.e., show the equivalence between average-case and worst-case complexities of NP."

Reads: NP-hardness is proven for the **partial** variants, by a reduction that is "provably non-relativizing". (The companion Hirahara, FOCS 2018, "Non-Black-Box Worst-Case to Average-Case Reductions within NP", is cited in TR22-119's bibliography; I read its title and venue there, not its body.)

### 4. Hirahara & Nanashima - the quantitative pin

Hirahara, S., Nanashima, M., "A Sharp Characterization of Pessiland", STOC 2026, pp. 354-364 (ECCC TR26-052, 8 April 2026; revision 1, 23 June 2026). Read at ECCC:

- "NP is hard on average if and only if the minimum description length of programs in agnostic learning is hard to approximate on average with an approximation factor $\ell/\mathrm{polylog}(\ell)$ ... A one-way function does not exist if and only if the minimum description length of programs in agnostic learning is easy to approximate on average ... with an approximation factor $O(\ell)$."
- "We prove the NP-hardness of approximating the minimum weight within a factor of $\ell/\mathrm{polylog}\ell$, improving the previous inapproximability factor of $\ell^{\Omega(1)}$ by Hirahara (FOCS 2022). Our inapproximability factor is optimal up to the polylog $\ell$ factor unless NP ⊆ coAM because the CMMSA problem with an approximation factor $O(\ell)$ is in coAM."
- Revision note: "the theorem is established in the regime where $\ell$ is a sufficiently large constant, rather than in the small-superconstant regime claimed in the previous version."

Reads: the Pessiland boundary is now a **quantitative approximation-factor gap** with a floor (NP-hard at ℓ/polylog ℓ) and a ceiling (coAM at O(ℓ)). This is the sharpest two-sided pin in the meta-complexity record.

### 5. The K^t survey literature

- Hirahara, S., "Meta-Complexity of Time-Bounded Kolmogorov Complexity" - the EATCS Computational Complexity Column, 2022, and the survey "Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity", ECCC TR22-081. Read at source: "we provide an introduction to probabilistic time-bounded Kolmogorov complexity and its applications, highlighting many open problems and research directions" (the survey covers rKt, rK^t, pK^t).
- "Hardness of Computing Nondeterministic Kolmogorov Complexity", CCC 2026 (LIPIcs vol. 383). Read at Dagstuhl: "A longstanding open problem in this area is to establish the NP-hardness of MINKT (Ker-I Ko, 1991) ... In a celebrated result, Hirahara established the NP-hardness of 'partial' versions of MINKT and MCSP."
- "Equivalence Between Coding and Complexity Lower Bounds", ICALP 2026 (LIPIcs vol. 110). Read at Dagstuhl: "weak coding for polynomial-time samplable distributions with bounds of the form Kt(x) ≤ (1/δ·|x|)^ε for all ε>0 holds if and only if EXP ≠ BPP ... along with an unconditional lower bound on the complexity of approximating zero-error time-bounded Kolmogorov complexity."

Reads: the field's own summary is that the NP-hardness of the total problem is open, and that what is proven lives on the variants. The one unconditional lower bound quoted is for the **zero-error** measure, not K^t.

---

## TRIANGULATE

**Figures' verdict (triangulated):** an unconditional hardness proof for K^t is an "out of reach" claim; "nothing inside can prove that" (Fig 9 :18); "the witness is always imported" (Fig 9 :19); "no frame escapes its own closure" (Fig 6 :23); the natural route is excluded (Fig 14 :139-141); and a diagonalization reaches only the metaframe, "not any particular atom" (Fig 8 :40). The proof must import.

**World: corroborates.**

| figure claim | world source | match |
|---|---|---|
| worst-case hardness of K^t is not settled | Kabanets-Kolokolova 2025: "the worst-case complexity of MK^tP is yet unknown" | corroborates |
| hardness is proven only for variants | Hirahara FOCS 2022 (partial); Kabanets-Kolokolova (conditional, sublinear, oracle, witness-encryption) | corroborates |
| average-case hardness is equivalent to the premise | Liu-Pass 2020 Thm 3.1 | corroborates |
| a proof cannot be natural | Hirahara FOCS 2022: "provably non-relativizing" | corroborates (non-relativizing shown; non-natural not claimed) |
| absence is not a verdict | no candidate's evidence is a proof over all algorithms; Kabanets-Kolokolova's open status | corroborates (silent on a proof) |

**What the world adds that the figures do not:** the actual quantitative landscape - the trivial (d log n)-approximation, the mild-HoA threshold, the two-sided CMMSA pin - and the specific list of variants that are NP-hard. The figures give the route; the world gives the ledger of what is filled in.

**Tension recorded, not a conflict:** the world has a *proven theorem* connecting K^t to OWF (both directions), while the figures say the witness cannot be proved from inside. These are different quantities: the equivalence is a reduction of one unproven statement to another (it moves the quantifier, it does not discharge it), whereas the figures speak of proving the hardness itself. No source contradicts a figure.

**Single-source:** the two-currency pricing (Fig 12); the "mild vs negligible" bargain (Fig 5); the quantitative HN pin (one source).

---

## THE LEGO LIST

Narrowed pieces. **HELD** = met as stated, with the source. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD (proven unconditionally)

- **H1 - fixed, efficient family.** K^t is poly-time computable for each polynomial t ≥ (1+ε)n; the distribution is uniform. (Liu-Pass; the hard-family-spec row 1.)
- **H2 - trivial approximation.** Outputting |x| is a (d log n)-approximation with probability ≥ 1-1/n^d. So K^t is *easy to approximate well*; only exact computation is the hard target. (Liu-Pass, quoting Trakhtenbrot.)
- **H3 - decision upper bound (elementary).** The set {(x,1^t,1^s) : K^t(x) ≤ s} is in NP (the witness is a program of length ≤ s that prints x in t steps) and in DTIME(2^{O(n)}·t) by brute force. Elementary from the definition; consistent with Kabanets-Kolokolova's "worst-case complexity ... yet unknown" (unknown means: no NP-hardness and no poly algorithm).
- **H4 - the equivalence.** OWF exists ⟺ K^t is mildly HoA (Liu-Pass Thm 3.1, both directions proven).
- **H5 - approximation hardness under the equivalence.** K^t is mildly HoA to (d log n)-approximate (Liu-Pass Thm 1.2).
- **H6 - NP-hardness of partial variants.** MINKT*, MKTP*, partial MCSP are NP-hard under randomized poly-time reductions (Hirahara FOCS 2022).
- **H7 - NP-hardness of conditional variants.** McK^tP is NP-hard under randomized reductions for t ≪ |y| (Hirahara 2022; Liu-Pass 2022b); for t ≥ |y| under witness encryption (HIR 2023); K^{t,SAT} (Hirahara 2020b); MK^{t,O}P for random oracle O (Ilango 2023). (All as quoted in Kabanets-Kolokolova 2025.)

### OWED (named, not proven)

- **O1 - unconditional mild HoA for K^t.** This is exactly the premise: by H4 it is equivalent to OWF existence. Named reversal condition of the hard-family-spec loop.
- **O2 - worst-case NP-hardness of total MK^tP** (or a poly algorithm for it). The CCC 2026 survey calls MINKT's NP-hardness "a longstanding open problem". This is *not* the same as O1: worst-case hardness does not imply average-case hardness, and average-case hardness is what O1 is.
- **O3 - a barrier-dodging proof route.** Non-relativizing (the K^t definition is by a universal machine) and non-natural. Hirahara FOCS 2022 is non-relativizing but only for partial functions; no non-natural proof of total hardness exists in the sources.

### UNREACHABLE (named reading)

- **U1 - a proof of K^t HoA from inside the meta-complexity closure, without an import.** Under Fig 9 :17-20 ("φ* out of reach: nothing inside can prove that"; "the witness is always imported") and Fig 8 :39 ("a search that finds nothing is never a proof of absence"), no technique that stays inside the closure can prove the universal quantifier. The reading is the figures' own; it is a verdict about the route, not about K^t.

### GAP

- **G1 - the two currencies.** K^t's value is a bit count; its hardness is priced in actions. The hardness statement is about the *action cost* of computing a *bit value* (Fig 12 :125-130). No source states a single quantity that prices both; the loop keeps them apart.
- **G2 - the import's direction.** Fig 6 :29-30 says reachability is two questions: inward (is the representation adequate) and outward (does another frame hold it). Which import would close K^t is not named by any figure or source.

---

## VERDICT

**What is proven:** K^t is a fixed, efficient family; it is trivially approximable to (d log n); its decision version is in NP; and its average-case hardness is *equivalent* to OWF existence (Liu-Pass 2020, both directions). The NP-hardness results are all for **variants** - partial, conditional, sublinear-time, oracle, or under assumptions (Hirahara FOCS 2022; Kabanets-Kolokolova 2025's ledger). The **total** worst-case problem MK^tP is not known NP-hard and not known in P.

**What "K^t mildly hard-on-average" means:** there is a polynomial p(n)>0 such that no PPT algorithm computes K^t exactly on more than a 1-1/p(n) fraction of n-bit strings. It is the *mild* convention (not negligible), and Liu-Pass prove it does not convert to exact computation: the trivial approximator already achieves (d log n) with overwhelming probability. Its **status**: open - equivalent to OWF existence, hence provable only if OWFs are.

**Which direction is the obstruction:** neither implication is missing. Liu-Pass prove (b)⇒(a) in Section 4 and (a)⇒(c) in Section 5. The obstruction is the **base**: the direction OWF ⇒ K^t-HoA is a *conditional* theorem whose hypothesis (OWF exists) is unproven, and the direction K^t-HoA ⇒ OWF extracts a primitive from a hardness nobody has proven. In Tether terms the two statements are "one frame wearing two names" (Fig 8 :48-49): proving K^t hard-on-average is proving OWF exist, renamed. The obstruction is not a gap in the equivalence; it is that the equivalence has no proven side to stand on.

**What an unconditional proof would need:** not a natural property (Fig 14 :139-141 excludes constructivity + largeness); not a diagonalization alone (Fig 8 :34-37 proves the metaframe underivable, and Fig 8 :40 says it does not prove "any particular atom is far away"). It needs an **import** - contact with a frame whose closure differs (Fig 6 :23; Fig 8 :54 "underivable is not unknowable") - i.e. a genuinely new technique, of which the world's only live shape is a worst-case→average-case reduction for the total problem (the shape Hirahara's non-black-box machinery has for partial variants). The proof must also price in actions and keep the bit-value apart (Fig 12 :125-130), and its verifier must not be able to produce what it checks (Fig 10 :42).

**The smallest live piece:** there is no low rung on the ladder. The weakest nontrivial statement - an unconditional worst-case lower bound for total MK^tP, even K^t ∉ P - is already open, and any average-case statement at all is the premise by H4. The genuinely smallest *live* piece is **O2**: one unconditional worst-case hardness result for total MK^tP (or its poly algorithm). It is strictly weaker than O1, it is not implied by the Liu-Pass equivalence, and it is the first rung the field's own record says is empty.

**Cost if wrong:** the corridor would believe K^t is a near-miss on hardness when its hardness is the premise itself, and would spend effort on the equivalence instead of on the import. **Undoable:** yes - this is a reading, not a record edit. **Reversed by:** any one of
- a proof that K^t is mildly hard-on-average unconditionally (equivalently, that OWFs exist);
- an unconditional worst-case lower bound for total MK^tP (or a poly algorithm for it);
- a barrier-dodging (non-relativizing, non-natural) proof route for the total problem;
- a proof that Pessiland is excluded (closing the HN factor gap), which would settle the K^t/average-case boundary from the other side.

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

- Liu, Y., Pass, R., "On One-way Functions and Kolmogorov Complexity", FOCS 2020, 1243-1254. DOI 10.1109/FOCS46700.2020.00118. <https://eprint.iacr.org/2020/423> ; <https://eccc.weizmann.ac.il/report/2020/052/> ; <https://arxiv.org/abs/2009.11514>
- Kabanets, V., Kolokolova, A., "Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089, 2025. <https://eccc.weizmann.ac.il/report/2025/089/download/>
- Hirahara, S., "NP-Hardness of Learning Programs and Partial MCSP", FOCS 2022, 968-979. DOI 10.1109/FOCS54457.2022.00095. <https://eccc.weizmann.ac.il/report/2022/119/>
- Hirahara, S., Nanashima, M., "A Sharp Characterization of Pessiland", STOC 2026, 354-364. DOI 10.1145/3798129.3800755. <https://eccc.weizmann.ac.il/report/2026/052>
- Hirahara, S., "Meta-Computational Average-Case Complexity: A New Paradigm Toward Excluding Heuristica", EATCS Computational Complexity Column, 2022. <https://eatcs.org/beatcs/index.php/beatcs/article/download/688/722>
- Hirahara, S., et al., "Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity", CCC 2022, LIPIcs 234. <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2022.16>
- "Hardness of Computing Nondeterministic Kolmogorov Complexity", CCC 2026, LIPIcs vol. 383. <https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.9/LIPIcs.CCC.2026.9.html>
- "Equivalence Between Coding and Complexity Lower Bounds", ICALP 2026, LIPIcs vol. 110. <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.110>
- Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :31, :39-42; Fig 5 :42-43; Fig 6 :23, :29-30, :35-40, :42-43, :49-50; Fig 8 :32-42, :48-49, :54-55; Fig 9 :17-22, :27-28, :44, :54-58, :60; Fig 10 :42, :62-66; Fig 12 :125-130; Fig 13 :115; Fig 14 :139-152).
- Prior loop: `PvNP-Lean/papers/loop_hard_family_spec.md` (the K^t candidate and its named reversal condition).
