# LOOP: GAP MK^tP IN PROMISE-P - THE ALGORITHM SIDE

Read-only loop. No record edits, no commits, no builds. This document makes **no P vs NP claim in either direction** and attempts **no lower bound against any circuit class**: every hardness statement below is either quoted from a source I read or marked as owed. Conditional statements of the form "if X then NP = P" are quoted as the sources' own conditionals, never asserted. Per-object readings are kept apart and never averaged: MKTP vs MK^tP, K^t vs Levin's Kt vs pKt vs KT, worst case vs average case, algorithm vs reduction.

---

## QUESTION

What is the **algorithm side of the MK^tP fork** - the problem **Gap MK^tP in promise-P** - and what would a polynomial-time algorithm for it mean?

In effect terms (WATSON step 1):

- If **Gap M(c)K^tP ∈ promise-P**, then (by the equivalence proved in Kabanets-Kolokolova) the multi-string Chain Rule for K^t follows, given the circuit lower bound E ⊄ io-SIZE; and the same algorithm is equivalent to a P-computable natural property for Kt.
- If **Gap M(c)K^tP ∉ promise-P**, then the Chain Rule fails, or E ⊆ io-SIZE, or both - and the natural property does not exist.
- If the gap problem is **NP-hard** (open unconditionally; known only under cryptographic assumptions), then the algorithm would put NP inside promise-P - the collapse the source states as "the Chain Rule ... holds iff NP = P".
- If the exact problem **MK^tP ∈ P** (a strictly stronger algorithm), then K^t is easy and, by Liu-Pass, one-way functions do not exist.

Sub-questions:
1. What is Gap MK^tP precisely, and what would a promise-P algorithm look like?
2. How does the natural-property pin work (Lemma 3.4) - and does the natural property it yields have to be LARGE? Against which circuit classes?
3. Is the Chain Rule known true, false, or open? What would a gap algorithm say about it?
4. Can the natural property coexist with OWFs (the Razborov-Rudich tension) - or is it confined to restricted classes?
5. What is the smallest live piece on this side?

Context (established, not re-derived): `papers/loop_mktp.md` (Run 1464) unbundled the worst-case MK^tP question and found the smallest live algorithmic piece to be O-E, Gap MK^tP ∈ promise-P, equivalent to the Chain Rule and to a natural property. This loop narrows O-E.

---

## DOMAIN CENSUS

**R, described before the search** (Fig 9 :21-22 "arity · symmetry · scale"): *the worst-case complexity of the gap version of MK^tP, read from the algorithm side.*

- **Arity.** Not two places but five: the **promise problem** (a pair of disjoint sets Π_yes, Π_no separated by a gap δ), the **algorithm** (a promise-P decider, equivalently the approximator K̃), the **natural property** (a P-computable predicate with largeness and usefulness), the **Chain Rule** (a hypothesis about K^t with error e(N,t)), and the **circuit-lower-bound side** (E ⊄ io-SIZE, or BPEXP ⊄ P/poly). A statement about any one is not a statement about the others.
- **Symmetry.** The gap problem is monotone in s (K^t(x|y) ≤ s is upward closed). It is *not* symmetric between the time bound t and τ(t): the yes side uses t, the no side uses τ(t). It has a conditional/unconditional split (y vs ε), a promise/decision split (Gap vs MK^tP), a deterministic/probabilistic split (promise-P vs promise-BPP), and - decisively - a **measure split**: K^t (time-bounded, bit-length only), Levin's Kt (|p| + log t), pKt (K^t with public randomness), KT (Allender et al.'s measure polynomially related to circuit size). These are different objects that do not transfer (Fig 1 :22; Fig 13 :36-39).
- **Scale.** The seat is the **proof**; the level is the **family** (quantified over every constant C > 1 in the source's formal statement); the game is a **worst-case instance** (there is no distribution in the promise problem); the lineage is the **property** or the **reduction**. The average case (Liu-Pass) is a separate object at a separate scale.

**One line per domain (actors / currency / anchor):**

| Domain | Actors | Currency | Anchor |
|---|---|---|---|
| the promise problem Gap_{τ,δ}M(c)K^tP | instances (x,y,1^s,1^t); yes set K^t ≤ s; no set K^{τ(t)} > s+δ | bits s and actions t | the universal machine U, the gap parameters (τ, δ) |
| the algorithm (promise-P decider) | a deterministic poly-time decider; equivalently K̃ | time poly(n,t); additive error δ | correct on the promise, arbitrary outside |
| the natural property | predicate A(x,y,1^t) | usefulness s = n-δ-3; largeness 1/2 | the Kt measure |
| the Chain Rule | strings x1..xℓ, y; error e(N,t) | additive error o(N) | Kt |
| the circuit-lower-bound side | class E (or BPEXP); io-SIZE[2^{o(n)}]; P/poly | circuit size | E / BPEXP |
| the average case / cryptography | OWFs, samplers | probability mass | uniform distribution |
| the proof route (Tether) | prover, barrier | a new atom | the record |

**Partition or union?** A **union** of overlapping conditions, not a partition: gap ∈ promise-P, gap ∈ promise-BPP, gap NP-hard, chain rule, natural property, ckt-lb. By Fig 9 :54-58 ("a case in two conditions is not a harder case of either. It stops being a mixture and becomes a specific compound") the piece is **unbundled** before it is searched.

**Order by dependency** (Fig 3): definition (Def 3.1-3.2) → approximation algorithm (Lemma 3.3) → natural property (Lemma 3.4) → converse under ckt-lb (Lemma 3.5) → the all-constants equivalence (Cor 3.6) → the Chain Rule (Thm 7.1-7.2) → NP-hardness collapse (Thm 7.6) → circuit lower bounds (Section 6). Upstream first.

---

## TETHER

Read from `watson/FIGURES_TEXT.md`, quoted verbatim, before the world was consulted.

### T1 - The verdict question

Fig 9 :6-8 "1 · the verdict: is φ* in here at all? 2 · the lookup: which frame holds it? 3 · the narrowing: which one is it?"

→ "Is Gap M(c)K^tP in promise-P?" is the **first** question, the verdict, not the lookup and not the narrowing. The answer "yes" is a positive object found inside; the answer "no" is a proof of absence. The figure treats these as different branches (T2).

**Single-source on the split** (Fig 9), corroborated by T2-T4 below.

### T2 - Found inside vs absent

Fig 9 :17 "φ found: one composition that pays, proved inside"
Fig 9 :18-20 "φ* out of reach: nothing inside can prove that / the witness is always imported / → "it is not in here" cannot be proved from inside"

→ A **gap algorithm** is the :17 branch: one composition (a promise-P decider) that pays, proved inside. A **lower bound for MK^tP** - "the class cannot compute it" - is the :18-20 branch. Lemma 3.4 asserts that the same object is both: the algorithm *is* the natural property, and the natural property is the lower-bound engine. The figure keeps the branches apart. This is the strain of the loop, and it is resolved only by the size of the usefulness (T6, W1).

**Triangulated** on the split: Fig 8 :39, Fig 9 :44, Fig 6 :49 (T3) agree that inside search cannot prove absence. **Gap**: no figure says the two branches are one object.

### T3 - An algorithm is not a proof of absence

Fig 8 :39 "So a search that finds nothing is never a proof of absence."
Fig 9 :44 "Only a sealed room can be searched to the end, and no frame is a sealed room. So searching and finding nothing proves nothing."
Fig 6 :49 "more search at the same reach: is it in here and unfound? The closure does not change. Same atoms, same wall, more of the space actually visited."

→ "Gap ∉ promise-P" quantifies over **all** poly-time algorithms. A finite list of failed algorithms is not a proof. A gap algorithm, by contrast, is a found witness, not a failed search - so it is not touched by :39/:44. What *is* touched is any claim that the natural property proves a strong absence.

**Triangulated** (three figures, different quantities).

### T4 - Budget vs principle

Fig 8 :40-43 "Scope. These prove the metaframe is underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom. Importing against a budget limit adds an atom that was not needed [...]"

→ The gap algorithm is a **budget-level** fact: an algorithm at polynomial cost. The lower bound is a **ceiling** fact. The natural property's usefulness (n-δ-3) is the budget parameter; the circuit-lower-bound reading (E ⊄ io-SIZE) is the ceiling. The two are not the same statement (this is the paper's own separation too: Lemma 3.4 is unconditional, Lemma 3.5 needs the ceiling assumption).

**Triangulated** with Fig 8 :39.

### T5 - Where the wall moves, and what an instrument is

Fig 6 :21 "MINT composes inside the closure and can never add an atom."
Fig 6 :23 "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."
Fig 6 :26 "The world does not gain primitives; a frame gains access. Composition explores what the operators reach; instruments extend what can be represented at all."
Fig 6 :32 "An instrument is not built from a description. It is improved from a worse instrument already returning something."
Fig 8 :54 "The atom cannot be derived from inside A. But the union is searchable from contact, so underivable is not unknowable."

→ A gap algorithm is a composition inside the closure (Fig 6 :21) unless it is an **instrument** - something that extends what can be represented. The natural property is exactly an instrument in :32's sense: it is improved from a worse one (the exact problem MK^tP) and it returns something (a separation of easy from random strings). The figure licenses the instrument reading; it does not license reading the instrument as an escape from the closure.

**Single-source** (Fig 6) on the instrument; corroborated by Fig 8 :54 on searchability from contact.

### T6 - The property's two virtues

Fig 14 :137-141 "a reader cheap to run and universal over the space / a property usable everywhere at bounded cost: the two reading-virtues cannot co-occur in one property / constructivity and largeness are complementary; the universal reader cannot read the protected target"

→ This is the sharpest strain. Definition 2.12 of a natural property requires **both** virtues: P-computable (constructivity) and rejecting at least half of all strings (largeness). The figure says the two "cannot co-occur in one property."

*Strain test*: does the quoted line govern the same quantity? The figure's setup is "a reader cheap to run **and universal over the space**" - a property usable *everywhere*. The KK property is cheap and rejects half, but it is not universal: its usefulness is n-δ-3, a linear threshold, not a bound against all circuits. Re-census: the figure governs the strong property (useful against the whole space / P-poly), not the weak one. Under that reading the figure does not contradict Definition 2.12; it says the strong combination is excluded - which is exactly what Razborov-Rudich says in the world (W3). The weak combination is the one the algorithm side yields.

Fig 14 :145-146 "Partial complementarity theorems, in any domain's own language: named setups proven unable to hold the two readings at once. The complete statement is what is open; a collapse would be a composition holding both readings in one pass, and a completion its proven non-existence."
Fig 14 :151-152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

→ The "complete statement" of the complementarity is open; a collapse would be a composition holding both readings at once. A gap algorithm plus a strong natural property would be such a collapse. The figures say the completion (proven non-existence) is the other way to end the duality. This is a verdict about the route, not about MK^tP.

**Single-source** (Fig 14) on complementarity; triangulated with Fig 8 :37, :39 on self-certification.

### T7 - The bargain

Fig 5 :42-43 "The acceptance test is a bargain, not a threshold."

→ "Usefulness s", "largeness 1/2" and "promise-P" are conventions that must be named and paid, not assumed. The gap parameter δ is the price: usefulness n-δ-3 falls as the gap widens. A statement at one δ is not a statement at another (this is why the source quantifies over all constants C).

**Single-source** (Fig 5).

### T8 - Per-object reading

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."
Fig 2 :40-41 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool"
Fig 13 :36 "If two members drew on the same underlying fact, their agreement would carry no information, and one of them would be redundant rather than minimal."

→ K^t, Levin's Kt, pKt, KT; promise-P and promise-BPP; worst case and average case: each is read separately. MKTP's lower bounds are not MK^tP's.

### T9 - Where the Tether is silent

No figure says whether Gap M(c)K^tP is in promise-P, in promise-BPP, or NP-hard; none says whether the Chain Rule holds; none says which circuit class the natural property is ultimately against. The figures govern the **shape** of the claim (a found inside object vs an absent outside one) and the **route**. That is a gap for Isaiah; the world below corroborates, never decides.

---

## WORLD

Each source read, with author, venue, year. At most five web searches were used. Sources are kept per object.

### W1 - Kabanets & Kolokolova: the definitions, the pins, the Chain Rule

Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089, revision 1, 13 March 2026 (original 10 July 2025); STOC 2026. Opened at ECCC and read in full (56 pp.).

**Notation warning.** The paper writes "Kt" for the measure the task calls **K^t**: "we define t-time-bounded Kolmogorov complexity of x given y (with respect to U) as K^t_U(x | y) = min_{p∈{0,1}^*} { |p| | U(p,y) outputs x in at most t steps }" (Section 2.1). This is *not* Levin's Kt = min{|p| + ⌈log t⌉}, and not Allender et al.'s KT. Below I write K^t for the paper's Kt and keep Levin's Kt named explicitly.

**Q1 - the problem.**

Definition 3.1: "For a polynomial τ and a function δ : N × N → N, Gap_{τ,δ} MKtP is the following promise problem: Π_yes = {(x,1^s,1^t) | K^t(x) ≤ s}, Π_no = {(x,1^s,1^t) | K^{τ(t)}(x) > s + δ(|x|,t)}."

Definition 3.2: the same for McK^tP with K^t(x|y): "Π_yes = {(x,y,1^s,1^t) | K^t(x|y) ≤ s}, Π_no = {(x,y,1^s,1^t) | K^{τ(t)}(x|y) > s + δ(|x|,t)}."

So the gap is **two-dimensional**: a time gap (t vs τ(t)) and an additive length gap δ. It is a *promise* problem - no requirement on instances between the sets.

Lemma 3.3: "Gap_{τ,δ} McK^tP ∈ promise-P iff there is a polynomial-time algorithm K̃ such that, for all x ∈ {0,1}^n and y ∈ {0,1}^m and every large enough integer t, K^{τ(t)}(x|y) - δ(n,t) ≤ K̃(x,y,1^t) ≤ K^t(x|y)." (The unconditional version is (7), identical with y = ε.)

→ **What a promise-P algorithm would look like:** a deterministic poly-time K̃ that approximates K^t(x|y) additively within δ, sandwiched between the slow-time lower bound and the fast-time upper bound. It is *not* an exact algorithm; it is an approximation with a one-sided promise. A promise-BPP algorithm is the same with randomness (the pKt case, Theorem 1.2).

**Q2 - the natural-property pin.**

Definition 2.12: "A P-computable natural property for µ ∈ {Kt,pKt} on n-bit inputs, with usefulness s(n,t), for some s(n,t) < n, is a polynomial-time algorithm A satisfying the following: For some polynomial p, we have for all sufficiently large n ∈ N and t ≥ p(n) that 1. for all x ∈ {0,1}^n, if µ(x) ≤ s(n,t), then A(x,1^t) = 1, and 2. Pr_{x∈{0,1}^n}[A(x,1^t) = 0] ≥ 1/2."

Lemma 3.4 (Average-to-Worst-Case Reductions for (conditional) Kt): "• If, for some polynomial τ and a function δ : N → N, Gap_{τ,δ} McKtP ∈ promise-P, then there is a P-computable natural property for conditional Kt(x|y) on n-bit strings x with usefulness s(n,t) = n - δ(n,t) - 3. • Similarly, if Gap_{τ,δ} MKtP ∈ promise-P, then there is a P-computable natural property for Kt(x) on n-bit strings x with usefulness s(n,t) = n - δ(n,t) - 3."

Proof, verbatim: "For s(n,t) = n - δ(n,t) - 2, define an algorithm A as follows: 'On input (x,y,1^t), accept iff K(x,y,1^{s(|x|,t)},1^t) accepts.' For correctness, observe that all x ∈ {0,1}^n and y ∈ {0,1}^m with Kt(x|y) ≤ s(n,t) are accepted because (x,y,1^{s(|x|,t)},1^t) ∈ Π_yes. For every y, we have by Lemma 2.2, for at least 1/2 of random x ∈ {0,1}^n, pK(x|y) > n - 3. Hence, for these random x, K^{τ(t)}(x|y) ≥ pK(x|y) > n - 3 = s(n,t) + δ(n,t), and so (x,y,1^{s(|x|,t)},1^t) ∈ Π_no."

→ **Does it have to be LARGE?** Yes. Largeness is condition 2 of the definition: at least half of all strings are rejected. It is not an optional strengthening; Lemma 3.4's proof gets it from K^t(x|y) being close to n for most x (Lemma 2.2), so the rejected strings are the random ones, of high Kt.

→ **Against which circuit classes?** The property is a property of **Kt**, not of Boolean functions. Its usefulness is s = n-δ-3. In the source's own circuit-size framework, usefulness s(N) is measured in truth-table length N = 2^n: Definition 2.9 and Theorem 2.10 ("Let R be a natural property for circuit size for truth tables of length N = 2^n with usefulness s(N) ≥ N^ε, for some 0 < ε < 1. Then 1. ZPEXP^R ⊄ P/poly, and 2. ZPP^R/1 ⊄ SIZE[n^k] and promise-ZPP^R ⊄ SIZE[n^k] for all k ∈ N."). Here n - δ is **linear in n = log N**, far below N^ε. So the property from Lemma 3.4 does not meet the hypothesis of Theorem 2.10; it is useful against "strings of Kt ≤ s", i.e., a linear-threshold class in the Kt currency, not against P/poly. The paper's own concluding remarks keep the stronger question open: "Can one prove better circuit lower bounds from the assumed chain rule for pKt? Under that assumption, we can show that BPEXP ⊄ P/poly. Is it possible to show, under the same assumption, that BPEXP ⊄ SIZE[2^{o(n)}]?" (I did not verify in Section 6 the route from the pKt chain rule to BPEXP ⊄ P/poly; recorded as OWED, G4.)

Lemma 3.5 (Worst-to-Average-Case Reductions for (conditional) Kt): "Assume E ⊄ io-SIZE[2^{o(n)}]. • If there is a P-computable natural property for conditional Kt(x|y) on n-bit strings x with usefulness s(n,t) = n - δ(n,t), then for some polynomial τ, we have Gap_{τ,δ'} McKtP ∈ promise-P, where δ'(n,t) = δ(3n,2t) + O(log(nt)). • Similarly [...] for Kt(x) [...] Gap_{τ,δ'} MKtP ∈ promise-P [...]."

Corollary 3.6: "Assume E ⊄ io-SIZE[2^{o(n)}]. The following are equivalent: • For any C > 1, there is a polynomial τ such that Gap_{τ,δ} M(c)KtP ∈ promise-P, for δ(n,t) ≤ n/C. • For any D > 1, there is a P-computable natural property for (conditional) Kt on n-bit strings x with usefulness s(n,t) = n - n/D."

→ The two directions are **asymmetric**: algorithm ⇒ property is unconditional (Lemma 3.4); property ⇒ algorithm needs the circuit lower bound E ⊄ io-SIZE (Lemma 3.5). That lower bound is what makes the equivalence a "ckt-lb &" statement.

**Q3 - the Chain Rule.**

Theorem 7.2 (Equivalence for Kt): "ckt-lb & prop-Kt ⇔ chain-Kt ⇔ ckt-lb & gap-MKtP." The assumptions: "prop-Kt: for any constant C > 1, there is a P-computable natural property P for Kt with usefulness s(n,t) = n - n/C"; "gap-MKtP: for any constant C′ > 1, there is a polynomial τ such that Gap_{τ,δ′} MKtP ∈ promise-P, where δ′(n,t) = n/C′"; "chain-Kt: for any constant D > 1, for some polynomial p, for any ℓ ∈ N, for any x1,...,xℓ ∈ {0,1}^*, with N = Σ|x_i|, and all sufficiently large t [...], Kt(x1,...,xℓ) ≥ Σ K^{p(t)}(x_i | x1,...,x_{i-1}) - ℓ·O(log t) - N/D." Theorem 7.1 is the same for the conditional measure: "ckt-lb & prop-cKt ⇔ chain-cKt ⇔ ckt-lb & gap-McKtP."

The abstract: "Chain Rule for conditional K^t with error e(N,t) ≤ o(N) is equivalent to the conjunction of the following two statements: (a) E ⊄ io SIZE[2^{o(n)}], and (b) Gap McK^tP ∈ promise-P, where Gap McK^tP is a promise problem to distinguish between inputs (x,y,1^s) with K^t(x|y) ≤ s and those with K^{poly(t)}(x|y) > s + o(|x|)." And: "Assuming Gap McKtP is NP-hard (which is true under cryptographic assumptions [Huang et al., STOC'23]), the equivalence above would simplify to ``the Chain Rule for conditional K^t with error e(N,t) ≤ o(N) holds iff NP = P''."

Theorem 7.6: "Suppose that, for any large c > 1 and any polynomial τ, the problem Gap_{τ,n/c}McKtP is NP-hard. Then the following are equivalent: • NP = P, and • [the Chain Rule for conditional Kt]." Its proof: "In the forward direction, NP = P implies E ⊄ io-SIZE[2^{o(n)}] [Kan82], as well as a P-computable natural property for conditional Kt with usefulness s(n,t) = n - o(n). Hence we can apply Theorem 7.1 to get the Chain Rule for conditional Kt, as required."

→ **Is the Chain Rule known true, false, or open?** For the time-bounded measure K^t: **open**, and exactly pinned to (E ⊄ io-SIZE) ∧ (Gap ∈ promise-P). For the time-unbounded K: **true**, with O(log n) error (Kolmogorov-Levin; the paper proves it in Appendix A: "SoI for K is universally regarded as one of the most beautiful and useful results in classical Kolmogorov complexity. (For completeness, we prove SoI for K in Section A of the appendix.)"). For Levin's Kt: **false** unconditionally (see W2). For pKt: equivalent to Gap McpKtP ∈ promise-BPP (Theorem 7.4: "prop-pKt ⇔ chain-pKt ⇔ gap-MpKtP").

→ **What would a gap algorithm say about it?** With E ⊄ io-SIZE, it proves the multi-string Chain Rule for K^t (Theorem 7.2). It also implies the Chain Rule's lower-bound factor: Theorem 7.2's direction "chain-Kt ⇒ ckt-lb" is by Theorem 6.2 - the Chain Rule itself implies E ⊄ io-SIZE. So the algorithm side and the lower-bound side are locked together by the source's own equivalence, not by an extra assumption. (No P vs NP claim is made here; the source's "iff NP = P" is a conditional on unproven NP-hardness.)

**Related work, as read:** "SoI for Kt implies that there are no one-way functions [LM93; LW95], and that SoI for Kt is implied by the assumption P = NP [LW95]." "Thus, SoI for Kt is sandwiched between two average-case assumptions: that any one-way function candidate can be efficiently inverted on average, and that NP is easy on average." "Unconditionally, Ronneburger [Ron04] proved that SoI does not hold for Levin's version of the time-bounded Kolmogorov complexity measure Kt."

**Concluding remarks, as read:** "A very interesting open question is whether Gap_{poly,o(n)}McKtP (or Gap_{poly,o(n)}McpKtP) can be shown NP-hard unconditionally (without any cryptographic assumptions). Such a result would provide an extremely clean equivalence: the chain rule for conditional Kt (or pKt) is equivalent to P = NP (or NP ⊆ BPP)." And: "One specific technical challenge is to try to derive a polynomial-time computable natural property, say for Kt, from the assumed SoI for Kt. It is possible to get a 2^{O(n/log n)} computable natural property from SoI for Kt (see Appendix C), but it is not clear how to get time, say 2^{O(√n)}."

### W2 - Goldberg, Hu, Lu, Lyu, Oliveira: what is known about SoI for time-bounded measures

Goldberg, H., Hu, J., Lu, Z., Lyu, J., Oliveira, I. C., "Asymmetry and Complexity of Nondeterministic Computations", arXiv:2610.20188v1 [cs.CC], 14 Oct 2026 (University of Warwick / Victoria / Michigan). Read at the HTML full text, introduction.

- "The classical proof of SoI relies on exhaustive search and does not extend to time-bounded computations."
- "Its validity for polynomial-time measures is connected to the P versus NP problem [51, 33], the existence of one-way functions [21, 23], and the feasibility of learning [26, 27]. Collectively, these connections provide strong evidence that SoI fails for polynomial-time measures such as K^t, rK^t, and pK^t, although proving this unconditionally would resolve longstanding open problems."
- "Ronneburger [63] proved unconditionally that SoI fails for Levin's Kt complexity, and more recently [36] established the same conclusion for its randomized analogue rKt." (Here "Kt" is Levin's |p|+log t measure, not the K^t of W1.)
- "[24] showed that one-way functions exist if and only if SoI fails on average for pKt"; "under the widely-believed assumption that one-way functions exist, SoI fails on average for pKt (and for related notions such as Kt and rKt)."
- "For deterministic and randomized time-bounded measures, the standard evidence against SoI comes from the asymmetry created by cryptographic hardness."

→ **Per object:** W1's K^t is not W2's Levin Kt and not rKt. The unconditional failures are for Levin's Kt and rKt; for K^t/pKt the failure is conjectural (strong evidence, no unconditional proof). This is exactly the measure split the Tether's per-object discipline demands.

### W3 - Razborov & Rudich: natural proofs

Razborov, A. A., Rudich, S., "Natural Proofs", Journal of Computer and System Sciences 55(1):24-35, 1997. I did **not** open the original; I read its definitions and theorem through W1 and a read of the Wikipedia overview (which itself cites the original). This is recorded honestly: RR97 is quoted as a secondary account.

From W1's related work: "Roughly, a natural property for circuit size S(n) is a predicate on inputs of size N = 2^n that accepts all truth tables of n-input Boolean functions of circuit complexity at most S(n) (all "easy" strings), and rejects at least 1/2 of random N-bit strings; the first condition (of accepting "easy" strings) is called usefulness. It was shown in [RR97] that an efficiently computable natural property (of appropriate usefulness) yields an efficient algorithm for inverting well on average any given candidate one-way function, and so the existence of one-way functions would imply the non-existence of efficiently computable natural properties."

From the Wikipedia overview (read, not authoritative): "A property is useful against a complexity class C if every sequence of boolean functions having the property infinitely often defines a language outside of C. A natural proof is a proof that establishes that a certain language lies outside of C and refers to a natural property that is useful against C." And: "assuming pseudorandom functions exist with 'exponential hardness' [...], Razborov and Rudich show that these proofs cannot separate certain complexity classes. Notably, assuming pseudorandom functions exist, these proofs cannot separate the complexity classes P and NP."

→ The RR argument is about **usefulness against a circuit class**. It is a barrier, not a theorem that no natural property exists: OWFs ⇒ none of the strong kind. It says nothing against a natural property whose usefulness is a linear threshold in a meta-complexity measure.

### W4 - The Chain Rule ledger (from W1 and W2)

| Object | Status |
|---|---|
| K (time-unbounded), SoI / Chain Rule | TRUE, O(log n) error (Kolmogorov-Levin; W1 App. A) |
| Levin's Kt = min(|p|+log t), SoI | FALSE unconditionally (Ronneburger, as read in W1 and W2) |
| rKt (randomized), SoI | FALSE unconditionally (W2, citing [36] = HMO26) |
| pKt, worst-case multi-string Chain Rule | Equivalent to Gap McpKtP ∈ promise-BPP (W1 Thm 7.4) |
| pKt, average-case SoI | Fails iff OWFs exist (Liu-Pass; W2) |
| K^t (W1's Kt), multi-string Chain Rule, error o(N) | OPEN; ⟺ (E ⊄ io-SIZE) ∧ (Gap McK^tP ∈ promise-P) (W1 Thm 7.1) |
| K^t, SoI (ℓ=2) | OPEN; implied by P = NP (LW95); implies no OWFs (LM93, LW95) |

No row is averaged with another.

---

## TRIANGULATE

**Figures' verdict (triangulated on the shape, single-source on the split):** the gap algorithm is a **verdict** question (Fig 9 :6-8); the algorithm is the **found-inside** branch (Fig 9 :17); the lower-bound engine is the **absent-outside** branch (Fig 9 :18-20), and an inside search cannot prove absence (Fig 8 :39; Fig 9 :44; Fig 6 :49). The property is an instrument (Fig 6 :32) that composes inside the closure (Fig 6 :21). The strong "constructive + large + universal" property is excluded (Fig 14 :139-141), and the limit cannot be self-certified (Fig 14 :151-152). The parameters are a bargain, not a threshold (Fig 5 :42-43).

**World: corroborates the shape, adds the pin, conflicts nowhere.**

| figure claim | world source | match |
|---|---|---|
| a gap algorithm is a found object, not an absence proof | W1 Lemma 3.3 (poly-time K̃ approximation) and Lemma 3.4 (property) | corroborates |
| absence needs an import / a ceiling fact | W1 Lemma 3.5 (property ⇒ algorithm needs E ⊄ io-SIZE); Thm 7.2 (chain rule ⇒ ckt-lb) | corroborates |
| the two branches are one object (the strain) | W1 Lemma 3.4 + Cor 3.6 (gap ⟺ natural property) | corroborates the identification, not the branch split |
| constructive + large is excluded for the universal reader | W3 RR97 (OWFs ⇒ no efficient natural property) | corroborates |
| the parameters are a bargain | W1 Cor 3.6 (all constants C/D), Def 3.1-3.2 (two-dimensional gap) | corroborates |
| per object, never average | W2 (Kt vs rKt vs K^t vs pKt are different measures) | corroborates |
| a Chain Rule is open on the K^t side | W1 Thm 7.1-7.2; W4 ledger | corroborates |
| the Chain Rule is consistent with P = NP | W1 (P = NP ⇒ SoI, LW95; Thm 7.6 forward direction) | corroborates |

**What the world adds that the figures do not:** the exact definitions (Def 3.1, 3.2, 2.9, 2.12); the sandwich K^{τ(t)} - δ ≤ K̃ ≤ K^t (Lemma 3.3); the usefulness n-δ-3 (Lemma 3.4); the conditional converse (Lemma 3.5); the all-constants equivalence (Cor 3.6); the Chain Rule pin (Thm 7.1-7.2); the conditional NP-hardness collapse (Thm 7.6); the unconditional SoI failures for Levin's Kt and rKt; and the OWF connections.

**Tension recorded, not a conflict:** the world identifies the gap algorithm with the natural property (one object); the figures keep "found inside" and "absent outside" apart (two branches). The resolution offered by the numbers is that the property's usefulness is n-δ-3, linear in n = log N, so it is not the universal/strong property the figure excludes. The identification is real, but the lower-bound strength it carries is weak. Whether that is the *right* resolution is a reading, not a theorem.

**Single-source:** the complementarity (Fig 14); the bargain (Fig 5); the Chain Rule pin (W1 alone); the SoI failure for rKt (W2 citing one paper).

---

## THE LEGO LIST

Narrowed pieces. **HELD** = met as stated, with the source. **OWED** = the missing piece, named. **UNREACHABLE** = under a named reading, no route from inside. **GAP** = the evidence sits between two readings held apart.

### HELD (proven unconditionally, or quoted as proven)

- **H1 (Q1) - the gap is a promise problem with a two-dimensional gap.** Def 3.1-3.2: yes iff K^t ≤ s; no iff K^{τ(t)} > s+δ. (W1)
- **H2 (Q1) - a promise-P algorithm is a poly-time additive approximation.** Lemma 3.3: Gap ∈ promise-P ⟺ ∃ poly-time K̃ with K^{τ(t)} - δ ≤ K̃ ≤ K^t. (W1)
- **H3 (Q2) - a gap algorithm yields a P-computable, LARGE natural property.** Lemma 3.4: usefulness s = n-δ-3; largeness Pr[A=0] ≥ 1/2. (W1)
- **H4 (Q2) - the converse under ckt-lb.** Lemma 3.5: E ⊄ io-SIZE + property with s = n-δ ⟹ Gap_{τ,δ′} ∈ promise-P, δ′ = δ(3n,2t)+O(log nt). (W1)
- **H5 (Q2) - the all-constants equivalence.** Cor 3.6: [(∀C>1) gap δ≤n/C] ⟺ [(∀D>1) property usefulness n-n/D], given E ⊄ io-SIZE. (W1)
- **H6 (Q3) - the time-unbounded Chain Rule is true.** SoI for K with O(log n) error (Kolmogorov-Levin; W1 App. A).
- **H7 (Q3) - the two-sided average-case sandwich for SoI.** P = NP ⟹ SoI [LW95]; SoI ⟹ no OWFs [LM93; LW95]; DistNP ⊆ AvgP ⟹ SoI [Hir22; GK22]. (W1, quoted)
- **H8 (Q3) - unconditional failures elsewhere.** SoI fails for Levin's Kt [Ronneburger] and for rKt [HMO26]. (W1, W2)
- **H9 (Q3) - the Chain Rule pin.** Thm 7.2: ckt-lb & prop-Kt ⇔ chain-Kt ⇔ ckt-lb & gap-MKtP; Thm 7.1 for conditional Kt. (W1)
- **H10 (Q4) - natural property vs OWFs.** An efficient natural property of appropriate usefulness inverts OWFs on average, so OWFs ⟹ no efficient natural property [RR97]. (W1's account, W3)
- **H11 (Q4) - average-case MKtP vs OWFs.** MKtP is hard on average iff OWFs exist [LP20]; extended to McKtP [LP22b]. (W1, W2)
- **H12 (Q1/Q5) - the conditional collapse.** Thm 7.6: if Gap_{τ,n/c}McKtP is NP-hard for all large c and all τ, then "NP = P" ⟺ the Chain Rule. (W1) - quoted as a conditional, not a claim.
- **H13 (Q5) - crypto NP-hardness.** Theorem 7.5 [HIR23]: assuming subexponentially-secure witness encryption for NP, a gap version of conditional K^t is NP-hard under randomized poly-time black-box reductions. (W1; the abstract also cites Huang et al., STOC'23.)
- **H14 (Q2) - the usefulness does not reach the circuit-size theorem.** n-δ is linear in n = log N, while Theorem 2.10 needs s(N) ≥ N^ε. (Comparison of W1's Def 2.12/2.9 with Thm 2.10.)

### OWED (named, not proven)

- **O1 (Q5) - the single-constant rung.** Gap_{τ,δ}MK^tP ∈ promise-P for δ = n/2 (one constant, the easiest gap), unconditional. By Cor 3.6 this gives a natural property with usefulness n/2.
- **O2 (Q5) - the family.** Gap_{τ,δ}M(c)K^tP ∈ promise-P for **every** C > 1. This is what Cor 3.6/Thm 7.1-7.2 need for the full Chain Rule; O1 is one member.
- **O3 (Q5) - the probabilistic rung.** Gap McpKtP ∈ promise-BPP (Thm 7.4) - no circuit lower bound needed, but a larger class.
- **O4 - unconditional NP-hardness of the gap.** Open; the source's concluding remarks name it.
- **O5 - BPEXP ⊄ SIZE[2^{o(n)}]** from the pKt chain rule. Open; the source reports BPEXP ⊄ P/poly and asks for the stronger.
- **O6 - MK^tP ∈ P (exact).** Strictly stronger than the gap algorithm; by Liu-Pass it implies no OWFs (as in the prior loop).
- **O7 - transfer of the KT/pKt lower bounds to K^t.** MKTP and MK^tP are different measures (W2; W4).

### UNREACHABLE (named reading)

- **U1 (Q4) - a P/poly-useful natural property while OWFs exist.** Under RR97 (W3): if OWFs exist, no efficient natural property of appropriate usefulness. Named reading, not a verdict about anyone.
- **U2 (Q5) - "Gap ∉ promise-P" proved from inside the meta-complexity closure without an import.** Under Fig 9 :18-20 ("the witness is always imported"), Fig 6 :23 ("No frame escapes its own closure"), Fig 8 :39 ("a search that finds nothing is never a proof of absence"). This is a verdict about the route, not about the gap problem.
- **U3 - MK^tP ∉ P from inside.** Carried over from the prior loop (Fig 9 :18-20; Fig 8 :39).
- **U4 (Q2) - the complete complementarity statement.** Fig 14 :145-146: "The complete statement is what is open"; only partial complementarity theorems are named.

### GAP

- **G1 (Q3) - the measure.** K^t (W1) vs Levin's Kt (Ronneburger) vs pKt vs KT. The unconditional SoI failures are for Levin's Kt and rKt; none transfers to K^t. (W2; W4)
- **G2 (Q2) - the usefulness currency.** n-δ in the Kt measure vs N^ε in circuit size. No source converts one to the other. (W1)
- **G3 (Q5) - the quantifier.** Whether one constant C suffices for the whole Chain Rule. Cor 3.6 and Thm 7.1-7.2 quantify over all C; I did not find a statement that one C implies all.
- **G4 - the route from the pKt chain rule to BPEXP ⊄ P/poly.** Stated in the concluding remarks; I did not verify Section 6.
- **G5 - promise-P vs promise-BPP.** The K^t side needs E ⊄ io-SIZE; the pKt side does not (Thm 7.1 vs 7.3-7.4). Different derandomization prices for the same shape.
- **G6 - the input convention.** t unary vs binary changes what "poly-time" means; no source I read pins it for the worst-case question.
- **G7 - does the Chain Rule imply no OWFs?** SoI is the ℓ=2 case and SoI ⟹ no OWFs [LM93; LW95], so it does by that route; but the source does not state the implication for the multi-string Chain Rule verbatim. Derived, not quoted.

---

## VERDICT

**1. What Gap MK^tP is, and what a promise-P algorithm would look like.** Gap_{τ,δ}MK^tP is the promise problem: yes if K^t(x) ≤ s, no if K^{τ(t)}(x) > s+δ(n,t) (Def 3.1); Gap McK^tP is the same with K^t(x|y) (Def 3.2). A promise-P algorithm is a deterministic poly-time decider that accepts every yes instance and rejects every no instance, with no requirement in the gap. Equivalently (Lemma 3.3) it is a poly-time K̃ with K^{τ(t)}(x|y) - δ ≤ K̃(x,y,1^t) ≤ K^t(x|y): an additive-error approximation sandwiched between the fast upper bound and the slow lower bound. It is not an exact algorithm and not a decision procedure for MK^tP.

**2. The natural-property pin; largeness; circuit classes.** If the gap is in promise-P, then A(x,y,1^t) := [gap accepts (x,y,1^{n-δ-2},1^t)] is P-computable, accepts every x with Kt(x|y) ≤ n-δ-2, and rejects at least half of all x (those with pK(x|y) > n-3), so it is a natural property with usefulness n-δ-3 (Lemma 3.4). Largeness is required by the definition - yes, it must be large. But it is large in the weak sense: usefulness is linear in n, and in the truth-table currency N = 2^n that is log N - δ, far below the N^ε that Theorem 2.10 needs for a P/poly lower bound. Against circuit classes: it is not, at this usefulness, a property useful against P/poly; it is useful against the Kt-threshold class. The paper's pKt side reports BPEXP ⊄ P/poly and leaves BPEXP ⊄ SIZE[2^{o(n)}] open.

**3. The Chain Rule: true, false, or open.** Time-unbounded K: true (SoI, O(log n)). Levin's Kt and rKt: false unconditionally. pKt: worst-case multi-string chain rule ⟺ Gap McpKtP ∈ promise-BPP; average-case SoI fails iff OWFs exist. K^t: open, exactly equivalent to (E ⊄ io-SIZE) ∧ (Gap McK^tP ∈ promise-P). A gap algorithm would, with E ⊄ io-SIZE, prove the Chain Rule (Thm 7.1-7.2); conversely the Chain Rule implies E ⊄ io-SIZE. If the gap problem were NP-hard, the source's conditional makes the Chain Rule equivalent to "NP = P".

**4. Coexistence with OWFs.** The natural property from Lemma 3.4 is P-computable and large but only linearly useful, so it is not the kind RR97 excludes under OWFs; in that weak form it can coexist with OWFs. At Chain-Rule strength the picture changes: SoI for Kt implies no OWFs [LM93; LW95], and OWFs make average-case SoI fail for pKt [LP20]. The source's own summary is that SoI is "sandwiched between two average-case assumptions: that any one-way function candidate can be efficiently inverted on average, and that NP is easy on average." It is not confined to restricted classes - the measure is unrestricted meta-complexity - but its strong lower-bound reading is exactly what RR97 blocks in a world with OWFs. The restricted-class lower bounds (AC0[p], branching programs, SZK-hardness) belong to MKTP, a different object.

**5. The smallest live piece.** On the algorithm side it is the single-constant gap rung **O1**: Gap_{τ,δ}MK^tP ∈ promise-P with δ = n/2 (some fixed τ), which by Cor 3.6 gives a P-computable natural property with usefulness n/2. The full Chain Rule needs the family **O2** over every C > 1; the pKt rung **O3** (promise-BPP) is the smallest that needs no circuit lower bound. None of these is MK^tP ∈ P (O6), which is strictly stronger and already carries the no-OWF consequence; none is NP-hardness of the total problem (O4), which is barrier-blocked. The smallest live *lower-bound* piece remains O-F from the prior loop (MK^tP ∉ TC0/NC1), held apart.

**Tether verdict (from the figures):** the gap algorithm is a *found inside* composition (Fig 9 :17), not an absence proof (:18-20); the natural property is an instrument (Fig 6 :32) that composes inside the closure (Fig 6 :21); the strong constructive-and-large property is excluded (Fig 14 :139-141); and the limit cannot be self-certified (Fig 14 :151-152). The world's Lemma 3.4 identifies the found object with the lower-bound engine - that identification is the room, and the paper's own numbers (usefulness n-δ-3, not N^ε) keep the identification weak.

**Cost if wrong:** the corridor would treat the linear-usefulness natural property as a circuit lower bound engine, or treat the gap algorithm as a P/poly separation, and would misplace O1 as a rung toward P/poly when it is only a linear-threshold property. **Undoable:** yes - this is a reading, not a record edit. **Reversed by** any one of:
- an unconditional proof that Gap McK^tP is NP-hard (O4), or a poly-time algorithm for it (O1/O2);
- a proof that BPEXP ⊄ SIZE[2^{o(n)}] from the pKt chain rule (O5);
- a proof that the multi-string Chain Rule fails for K^t (a Chain Rule disproof; the source's open question at the end of Section 9 suggests concrete parameter regimes to try);
- a P/poly-useful natural property for Kt, or a transfer of MKTP's restricted lower bounds to MK^tP (O7);
- a proof that one constant C in Cor 3.6 implies all C (G3 would close).

None is in the sources. This loop makes no claim about P vs NP and attempts no lower bound against any circuit class.

---

## SOURCES

Read in this loop:

- Kabanets, V., Kolokolova, A., "Kolmogorov's Approach to P vs. NP: Chain Rules for Time-Bounded Kolmogorov Complexity", ECCC TR25-089, revision 1 (13 March 2026); STOC 2026. Read in full from the ECCC PDF (Definition 2.9, 2.12, 2.13; Definition 3.1, 3.2; Lemma 3.3, 3.4, 3.5; Corollary 3.6, 3.8; Theorem 2.10; Theorem 7.1-7.9; related work; concluding remarks). <https://eccc.weizmann.ac.il/report/2025/089/>
- Goldberg, H., Hu, J., Lu, Z., Lyu, J., Oliveira, I. C., "Asymmetry and Complexity of Nondeterministic Computations", arXiv:2610.20188v1 [cs.CC], 14 Oct 2026. Read at the HTML full text (introduction: SoI failures for Levin's Kt and rKt; OWF connections; strong evidence for K^t/pKt). <https://arxiv.org/abs/2610.20188>
- Razborov, A. A., Rudich, S., "Natural Proofs", Journal of Computer and System Sciences 55(1):24-35, 1997. **Not opened directly** (ScienceDirect returned an error). Read through Kabanets-Kolokolova's related-work account and the Wikipedia overview "Natural proof" (read 2026-12-15). <https://doi.org/10.1006/jcss.1997.1494>

Tether figures: `watson/FIGURES_TEXT.md` (Fig 1 :22; Fig 2 :40-41; Fig 5 :42-43; Fig 6 :21, :23, :26, :32, :49; Fig 8 :32, :39, :40-43, :54; Fig 9 :6-8, :17, :18-20, :21-22, :44, :54-58, :60; Fig 13 :36-39, :115; Fig 14 :137-141, :145-146, :151-152).

Prior loop: `PvNP-Lean/papers/loop_mktp.md` (Run 1464; names O-E, the gap problem on the algorithm side).
