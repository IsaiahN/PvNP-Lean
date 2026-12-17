# ROOM AW — the Boolean-side analogue of degree: a size-respecting collapse handle

```
DECIDES:     WATSON pass, the user's sharpened question - in arithmetic, degree is the feature that
             counteracts the input's structure (size s => degree <= s gives a finite comparable space
             C(n+d,d); shifted partial derivatives turn hardness into a dimension inequality, cheap
             witness at the permanent). Find the BOOLEAN-side feature that plays that role: a
             size-respecting handle that maps every poly-time algorithm into a bounded, ordered/measurable
             space, so the forall over algorithms collapses into a comparable measurement, with a cheap
             witness at a fixed explicit family. If a candidate handle exists in opened sources -> name it,
             state its size-respecting law, its bounded space, its cheap witness/measurement, and the
             six-gate tests (non-relativizing, non-algebrizing, non-natural, per-object, general-grade,
             right terminus); hand to a later kernel build. If none -> close as NO-BOOLEAN-DEGREE-IN-OPENED-SOURCES,
             atom OWED, NOT FOUND never ABSENT. A = B -> do not run it.
HOURS:       one document pass; web reads marked NOT SEARCHED on failure.
PRIOR CASE:  Room AM 1560 [arithmetic reachability: degree as the six-enabler handle]; the ANF-rank refutation
             [size=>rank FALSE - the failed Boolean handle]; Rooms C/F [measure dead, bulk]; Room AS 1566
             [five-attribute filter - a real counterweight is not a min/bulk/conditional]; Room AQ 1564
             [edge inventory]; the user's analogy: algorithmic circuits had features counteracting input
             structure that Boolean lacked; Fig 6 :21/:23, Fig 1 :27/:28.
ANALOGUE:    degree-in-arithmetic is the template [actors / currency / anchor = the model-side handle /
             bounded comparable measurement / the fixed cheap witness]. Ask what plays that role for Boolean algorithms.
LIMIT:       a real counterweight must be size-respecting (small algorithm => small handle) and give a bounded space + cheap witness;
             min/bulk/conditional candidates are already refuted; no circuit lower bound banked (route ceiling - do not build the
             bound, price the handle); two grades never merged; NOT FOUND never ABSENT; no kernel build in this room.
```

Status: WATSON pass / REGISTERED / OPEN / UNBANKED. This file writes only its own artifact; it appends nothing to the record, builds nothing, commits nothing. Scope: NO P=NP or P≠NP claim; NO circuit lower bound attempted or banked (route ceiling — the handle is priced, the bound is not built); two grades never merged; NOT FOUND is never ABSENT; the kernel is the arbiter.

---

## 1. QUESTION

In effect terms. In arithmetic the universal statement *"no small circuit computes the permanent"* collapses: size ⇒ degree ≤ s hands you a finite ordered space of dimension C(n+d,d), shifted partial derivatives turn hardness into a dimension inequality, and the permanent is a cheap witness whose span is larger than any small circuit's (Room AM, Run 1560, six enablers E1–E6). The user asks for the BOOLEAN-SIDE FEATURE that plays that role for poly-time algorithms:

> a size-respecting handle mapping every poly-time algorithm into a bounded, ordered/measurable space, so the ∀ over algorithms collapses into ONE comparable measurement, with a cheap witness at a fixed explicit family.

Four tests, applied **per object, never averaged (Fig 1 :19/:22/:28)**:

- **(L) SIZE-RESPECTING LAW.** small algorithm (poly size s) ⇒ small handle (bounded as a function of s). Degree has deg ≤ s. The banked ANF refutation — *"ANF tensor rank ≤ L for a size-L circuit is FALSE"* (record, TETHER_VPVNP_TRANSFER_RECORD.md :101–120) — kills the obvious Boolean candidate and is the standing controller: **measure present, bond false**.
- **(S) BOUNDED SPACE.** the handle puts algorithms into a finite/ordered geometry you can measure (C(n+d,d)-like). A bulk/measure-class reading is not enough: Rooms C/F showed EXP-completeness fixes bulk readings (the measure route died there).
- **(W) CHEAP WITNESS.** a fixed explicit family whose **violation** of the handle is a cheap check (the permanent's dimension gap). If the witness is the expensive object — a min (circuit size, proof size, description length), a bulk average, a lower bound one must first prove — it fails PASS-1/PASS-2 of the Run 1566 filter and cannot close a ∀ (Fig 9 :60, Fig 10 :42).
- **(G) SIX-GATE TEST.** non-relativizing (BGS), non-algebrizing (AW), non-natural **or** a crypto premise named (RR), per-object not bulk (Fig 1 :28), general-grade by construction (not a toy merge), terminates at OWF/P≠NP — not derandomization, not a restricted-class separation, not an arithmetic bound.

Each outcome: all four PASS ⇒ name the feature with law/space/witness/six-gate verdict and hand to a later kernel build; any FAIL ⇒ REJECTED with the specific failing gate named. If every class fails ⇒ **NO-BOOLEAN-DEGREE-IN-OPENED-SOURCES**, atom OWED, NOT FOUND never ABSENT, and a precise statement of which property (L/S/W/G) killed each class.

**STUCK AT: the cheap-witness step (W).** The Room AM audit already has a size-respecting measure (ANF degree, F2-degree) and bounded integer measures (Fourier sparsity, treewidth, rank) — what it has never had is a non-producing witness at a *fixed explicit family* that makes the ∀ over algorithms a finite comparison at general grade. A reading taken at the witness step is the only reading that matters here; a handle without a cheap violation is a filter, not a verdict (Fig 9 :60).

**A = B check.** Room AM (Run 1560) asked *why arithmetic reached a verdict*; Room AN (1562) asked direct collapse↔bridge isomorphism; Room AP (1563) asked a single two-bond intermediate; Room AQ (1564) asked a first upward implication; Room AR (1565) asked bridge-reachability at depth; Room AS (1566) abstracted the five-attribute filter. None asked **which structural feature of a poly-time algorithm is itself size-respecting and bounded — the intrinsic Boolean analogue of degree**. A ≠ B at the room level; the room runs. Most candidates resolve to banked closures; the new content is the explicit four-test battery applied per opened object and the per-class kill-map, not new reach (inert-vocabulary failure watched in §8).

---

## 2. DOMAIN CENSUS (per candidate, never averaged — Fig 1 :19/:22/:28)

| object | actors | currency | anchor |
|---|---|---|---|
| **T0 the template (degree in arithmetic)** | s-gate arithmetic circuit / permanent / derivative span | subspace dimension in C(n+d,d) | Room AM E1–E6; deg ≤ s + dimension inequality + permanent gap |
| **C1 ANF degree / F2-degree** | Boolean circuit / unique multilinear ANF | ANF degree (integer ≤ n) | deg ≤ s (subadditive/submultiplicative); envelope vacuous |
| **C2 ANF flattening / tensor rank** | Boolean circuit over B_n=F₂[x]/(x²−x) | F₂-rank across a cut | ANF refutation row :101–120; rank multiplies, size adds |
| **C3 Fourier sparsity / spectral norm (general circuits)** | Boolean circuit / Fourier spectrum | \|\|f̂\|\|₀, \|\|f̂\|\|₁ | AND_n: size ~n, sparsity 2ⁿ−1 (no law); log-rank line |
| **C4 Fourier concentration for AC⁰ (LMN / Tal)** | size-m depth-d circuit / Fourier tail | tail mass at level ≥ k | Tal CCC 2017 abstract: 2^{−Ω(k/log^{d-1}m)}; depth-restricted handle |
| **C5 Fourier dimension / decision-tree rank** | function given oracle / Fourier support | dim = O(√s log s); rank ≈ log tree size | Sanyal ToC 2019; Ehrenfeucht–Haussler 1989 via TCS 2023 |
| **C6 treewidth / pathwidth / d-pathwidth of circuits** | circuit / underlying graph | tw, pw, cpw_d (integers) | de Oliveira Oliveira STACS 2016; Razgon ECCC TR24-160 |
| **C7 intersection / cover complexity (fusion method)** | function set / set family | D_∩, ρ (a minimum) | Cavalar–Oliveira TOCT 2025 / arXiv:2503.14117 |
| **C8 circuit complexity itself / formula size** | function / truth table | min gates (a minimum) | MCSP literature; self-scoring (Fig 1 :27) |
| **C9 K^t / MINKT / conditional Kt / computational depth** | string / time-bounded program | min description length; K^t−K | HKLO CCC 2024; GKLO CCC 2022; Runs 1463/1464, Room AS |
| **C10 SoS proof degree for MCSP** | Boolean function / SoS refutation | SoS degree (must be LARGE) | Austrin–Risse CCC 2023; an anti-handle |
| **C11 gate-elimination explicit lower bounds** | explicit F∈P / B₂ circuit | gate count (linear) | Mishra–Santhanam ECCC TR26-260 2026; a bound, not a handle |
| **C12 "Incompressibility of Truth" (preprint)** | truth table / Chaitin Ω | description length (min) | arXiv:2511.21738 2025; non-computable "family" |

**Partition, not union.** C1–C12 are different objects with different currencies (an integer degree, an F₂-rank, a Fourier norm, a Fourier tail, a width, a set-cover min, a gate min, a description min, a proof degree, a gate count). Their shared "complexity-measure" surface is convergence at one vocabulary (Fig 8 :50-51), not identity; averaging them into "the literature has measures" would be the Fig 1 :22 error. **R's arity:** five slots per candidate (L, S, W, G, grade). **R's symmetry:** asymmetric and ordered — the size⇒handle bond and the handle⇒witness bond are *productions* (Fig 12 :74-79), not identities; a reverse inequality is a different object. **R's scale:** general grade throughout; no restricted-class or toy result promoted (Fig 12 :117).

**Order by dependency (Fig 3 :20-23):** fix T0's template and the four tests (§1) → disposition C1–C5 (degree/rank/Fourier candidates named by the task) → disposition C6–C12 (opened by targeted search) → read the barrier rows as controls. A verdict taken before the template and four tests are fixed is a reading of nothing.

---

## 3. TETHER (verbatim BEFORE any verdict — quoted in §6 and §7)

### 3.1 Required lines, verbatim

- **Fig 6 :21** — "MINT composes inside the closure and can never add an atom." → the Boolean handle, if it exists, is mintable inside the algorithm closure; OWF/P≠NP is not (it is a registered bridge node). The handle cannot be *minted into existence* by this pass; it must already be in an opened source or be imported (Fig 6 :23).
- **Fig 6 :23** — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs." → a Boolean handle that merely re-expresses circuit size stays inside the algorithm closure and moves no wall; the counterweight must come from a frame whose closure differs (the arithmetic frame is such a frame, but its receipt does not transfer — Room AM LIMIT).
- **Fig 1 :27** — "They are frame-internal. A frame cannot score itself with a quantity it also produces." → the handle must be a quantity the algorithm-side frame does not produce. A measure read off the algorithm's own min (circuit size, description length, proof size) is self-scoring — the ANF/MINKT cautionary case in one line. This is the size-respecting-law trap: "small circuit ⇒ small min" is tautological and cannot discharge a ∀.
- **Fig 1 :28** — "The gap is measured per object, not per step. A system that averages across objects has thrown away the only signal that says where to look." → the four tests are per candidate, never averaged over "the complexity-measure literature"; bulk/average readings (Rooms C/F) lose the explicit witness.
- **Fig 12 :117** — "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." → a candidate with a "degree" that is a min, a bulk Fourier norm, or a width shares atoms with the collapse handle but carries a different bond; the bond (size⇒bounded⇒cheap-violation), not the atom inventory, decides (ANF controller).
- **Fig 9 :60** — "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." → the handle's cheap violation is a witness; a bulk hardness average, a large proof degree, a linear gate count, and a random-graph density are filters. Only a cheap per-object violation may hand the verdict.
- **Fig 8 :39** — "So a search that finds nothing is never a proof of absence." → the negative is **NOT FOUND**, never ABSENT; sources opened only at abstract/excerpt grade are NOT SEARCHED at body grade. The CCC-2017 Tal PDF direct fetch failed (unsupported content type) → that source is opened at abstract/intro-excerpt grade (DROPS HTML + search excerpt), NOT SEARCHED at full-PDF grade; the TCS-2023 decision-tree-rank ACM fetch returned 403 → that source is opened at abstract grade only, authors NOT SEARCHED, never ABSENT.

### 3.2 Supporting lines (verbatim)

- **Fig 10 :42** — "A verifier that can reconstruct the claim cannot verify it." → the ∀ is discharged only by a non-producing measurement; a lower bound one must first prove (C7/C8/C10/C11) is produced, not witnessed.
- **Fig 9 :19–20** — "the witness is always imported" / "→ 'it is not in here' cannot be proved from inside" → the handle, if absent from opened sources, is an import; its absence is not provable from inside the algorithm closure.
- **Fig 12 :74–79** — "⇒ / production / A produces B; B did not exist before / no / is there a B before A fires? No." → size⇒handle and handle⇒violation are productions; an identity/re-naming of circuit size (C8) is not a handle.
- **Fig 12 :125–130** — "A composition costs in two currencies, and they do not add." / "Bits price the description. Actions price finding out whether it holds." / "Summing them into one figure is the error this names, not the fix for it." → a cheap witness is cheap in actions; a min is the expensive object being decided. Currency mismatch is bond mismatch.
- **Fig 13 :112** — "composition never leaves the closure it started in, and only an import moves that wall" → a filter cannot supply the witness (Room AS used this line).
- **Fig 2 :40–41** — "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" → repeated Fourier-sparsity/testing citations are one evidence pool, not multiple handles.
- **Fig 14 :48–51** — "read by = how the instrument DISTINGUISHES the perceived unit (operational: time is what a clock reads; the clock does not produce time) - never a construction claim." → degree is a measurement clause on the circuit's cost-ordering, not a construction; the Boolean handle must likewise read the algorithm from outside (Room AM E1).

### 3.3 Strain tests (a line governing a different quantity forces re-census; none did)

- Fig 1 :27 governs measurement-vs-production; applied only to min-based candidates (C7–C9, C12). Refused as "no min is ever useful" — mins are measures, just the expensive/self-scoring kind here. No strain.
- Fig 1 :28 governs per-object-vs-average; applied to bulk candidates (C3 Fourier norm over random functions; C7 random-graph cover density; C9 average-case K^t). Refused as a complexity claim about P vs NP. No strain.
- Fig 9 :60 governs witness-vs-filter; applied to the witness step. Considered for C11's explicit linear bound ("a bound is the witness") and **REFUSED** — a linear gate count is a filter on how much size, not a cheap ∀-discharge; the technique's own source says it is not expected to scale. No strain.
- Fig 12 :117 governs bond-vs-atoms; applied to "degree-like" candidates (C1/C4/C10 all have a "degree"). Refused as saying degree is irrelevant — only that sharing the atom does not transfer the bond. No strain.
- Fig 8 :39 governs absence-claims in search; applied only to the verdict's epistemic status (NOT FOUND ≠ ABSENT; fetch failure ⇒ NOT SEARCHED ≠ ABSENT). Refused as saying a handle exists. No strain.
- Fig 6 :21/:23 govern mint-vs-import; applied to the possibility that this pass could manufacture a handle. Refused as "a handle is impossible" — it says this pass cannot create one, not that none exists. No strain.

**Triangulation:** Fig 6 (mint/import) + Fig 1 (per-object, non-self-scoring) + Fig 12 (bond/isomer, production, two currencies) + Fig 9 (witness/filter) + Fig 8 (search≠absence) + Fig 10 (non-producing verifier) + Fig 14 (measurement clause) — seven lines, low overlap, all governing a quantity actually decided here. TRIANGULATED. World only corroborates (Fig 2 :40-41): the opened sources are evidence, never a flip of the figure verdict.

---

## 4. THE TEMPLATE (fixing the tests before testing — Fig 3 discipline)

The handle to be found is typed, before any source is ranged against it:

- **Premise (algorithm side):** a poly-time algorithm of size s supporting the whole bundle — `B-size→handle` (L), `B-bounded-envelope` (S), `B-cheap-violation` (W) — whose violation is a **cheap non-producing witness** and whose ∀ is finished by a **finite per-object comparison** (Fig 9 :60 / Fig 10 :42). Load-bearing phrase: *small algorithm ⇒ small handle in a bounded ordered space, violated cheaply by one fixed explicit family.* Everything failing this is a filter, a min, a bulk density, a lower bound one must first prove, or a restricted-class artifact.
- **Conclusion (verdict side):** the ∀ over algorithms collapses into a *comparable measurement* — the raw material for an eventual OWF/P≠NP production (Fig 12 :74-79). **No such production is banked in this room** (route ceiling: price the handle, do not build the bound).
- **Grade:** general grade throughout (P/poly-scale), not a finite-band/restricted-depth result promoted (Fig 12 :117). Two grades never merged.

**Verdict table.** Per candidate: `L ∈ {PASS, FAIL}`, `S ∈ {PASS, FAIL}`, `W ∈ {PASS, FAIL/PASS-1-min, FAIL/PASS-2-bulk, FAIL/no-gap}`, `G ∈ {PASS, FAIL/<gate>}`; all PASS ⇒ name the feature + hand to build; any FAIL ⇒ disposition with the failing test named. No averaging across candidates (Fig 1 :22).

---

## 5. WORLD (secondary — opened sources with author / venue / year + verbatim quotes)

Honesty clause. All fetches succeeded **except** the two recorded in §3.1 (Tal PDF content-type failure; TCS-2023 ACM 403). Portions of PDFs not visible in returned text are **NOT SEARCHED at full-PDF grade**, never ABSENT (Fig 8 :39). Author/venue/year are given per source; a source whose authors could not be resolved is marked NOT SEARCHED on that field.

### 5.1 The template's own anchor (banked, read not re-derived)

- **Room AM / Run 1560 (`arithmetic_verdict_reachability.md`)** — six enablers; the handle = `size⇒degree` + bounded envelope C(n+d,d) + rigid formal identity + VNP-completeness + shifted-partial-derivative span + ∀ by counting. Verbatim: *"size⇒degree, bounded envelope, rigid formal identity, VNP-completeness, shifted-partial-derivative span dimension, ∀ by counting; 'Boolean has no handle, which is why the atom stays OWED and the import must come from a differing closure (Fig 6 :23).'"*
- **TETHER_VPVNP_TRANSFER_RECORD.md :101–120 (the ANF controller)** — verbatim: *"Deliberate construction: g = sum_{i=1}^p x_i y_i, h = sum_{j=1}^p u_j v_j, with DISJOINT variable blocks … ANF flattening rank MULTIPLIES (Kronecker): rank(g)=p, rank(h)=p, rank(f)=p². Circuit size only ADDS: size = (p AND + p-1 XOR)*2 + 1 mult = 4p-1. … So the claim 'ANF tensor rank <= L for a size-L circuit' is FALSE. … CONSEQUENCE: item 1 (the rank lemma) is not merely unproved -- it is REFUTED. … This is a REFUTED term in the Tether sense."*
- **Runs 1463–1466 and 1566 (record)** — 1463 (K^t hardness: obstruction is the base; worst-case total MK^tP unknown; smallest live piece one unconditional lower bound); 1464 (MK^tP No-case is a ∀ shaped like a circuit lower bound; partial variants NP-hard; in P/poly implies no OWF); 1465 (TC0 blocked: *"the polynomial method's separating function is MAJORITY, which TC0 CONTAINS, so the degree measure cannot separate TC0"*; MKTP TC0-hard, not in AC0[p]; no source proves MK^tP/MKTP not in TC0); 1466 (Gap MK^tP in promise-P ⇒ a *linear* P-computable natural property, usefulness n−δ−3 — far from the N^ε a P/poly bound needs); 1566/AS (five-attribute filter: PASS-1 not a min, PASS-2 per-object not bulk, PASS-3 proved premise, PASS-4 general-grade, PASS-5 right terminus).

### 5.2 Opened this pass by targeted search (author / venue / year, verbatim quotes)

1. **Avishay Tal, "Tight Bounds on the Fourier Spectrum of AC⁰," 32nd Computational Complexity Conference (CCC 2017), LIPIcs 79, pp. 15:1–15:31; ECCC TR14-174 (2014/2017).** Verbatim abstract: *"We show that AC^0 circuits on n variables with depth d and size m have at most 2^{-Omega(k/log^{d-1} m)} of their Fourier mass at level k or above. Our proof builds on a previous result by Hastad (SICOMP, 2014) … Our result improves the seminal result of Linial, Mansour and Nisan (JACM, 1993) and is tight up to the constants hidden in the Omega notation."* Intro excerpt: *"for any circuit f of size m and depth d, ∑_{|S|≥k} f̂(S)² ≤ m · 2^{−Ω(k^{1/d})}."* **Full-PDF body NOT SEARCHED** (content-type fetch failure), abstract + intro excerpt grade only.
2. **Bruno P. Cavalar and Igor C. Oliveira, "Boolean Circuit Complexity and Two-Dimensional Cover Problems," ACM Trans. Comput. Theory 17(2), Art. 13, June 2025; arXiv:2503.14117 (18 Mar 2025).** Opened in full HTML. Verbatim: *"We reduce the problem of proving deterministic and nondeterministic Boolean circuit size lower bounds to the analysis of certain two-dimensional combinatorial cover problems … combining results of Razborov (1989), Karchmer (1993), and Wigderson (1993) … with the graph complexity framework of Pudlák, Rödl, and Savický (1988)."* And: *"ρ(A,B) ≤ D_∩(A|B) ≤ ρ(A,B)²"*; *"We show that random graphs have linear graph cover complexity, and that explicit super-logarithmic graph cover complexity lower bounds would have significant consequences in circuit complexity."* Also: *"it is not expected that this technique can lead to much better bounds, let alone super-linear circuit size lower bounds"* (of gate elimination).
3. **A. Gopalan, R. O'Donnell, R. Servedio, A. Shpilka, K. Wimmer? (log-rank/Fourier line; lead authors as cited: Gopalan, O'Donnell, Servedio, Shpilka, Wimmer), "Fourier Sparsity, Spectral Norm, and the Log-Rank Conjecture," IEEE CCC 2013 (document 6686202).** Verbatim abstract: *"The rank of the communication matrix M_f for such functions is exactly the Fourier sparsity of f. Let d = deg₂(f) be the F₂-degree … We show … D^CC(f·⊕) = O(d||f̂||₁) = O(√(rank(M_f)))."* Author list resolved at excerpt grade only (full author string NOT SEARCHED).
4. **Swagato Sanyal, "Near-optimal Upper Bound on Fourier dimension of Boolean Functions in terms of Fourier sparsity," ECCC TR14-088 rev.1 (2014); Theory of Computing 15 (2019).** Verbatim: *"the Fourier dimension of any Boolean function with Fourier sparsity s is at most O(√s log s). This bound is tight up to a factor of O(log s) since the Fourier dimension and sparsity of the address function are quadratically related."* Defines *"log₂ sparsity(f) ≤ dim(f) ≤ sparsity(f)."*
5. **Mateus de Oliveira Oliveira, "Size-Treewidth Tradeoffs for Circuits Computing the Element Distinctness Function," STACS 2016, LIPIcs 47, Art. 56.** Verbatim: *"any circuit of treewidth t computing the element distinctness function δ_n … must have size at least Ω(n² / 2^{O(t)} log n)."*
6. **Daniel Lokshtanov, Ivan Mikhailin, Ramamohan Paturi, Pavel Pudlák, "Beating Brute Force for (Quantified) Satisfiability of Circuits of Bounded Treewidth," SODA 2018 (preprint 2017).** Verbatim: *"the treewidth of a circuit C is defined as the treewidth of the underlying undirected graph of C, after the vertices corresponding to input gates have been removed. Thus, boolean formulae correspond to circuits of treewidth 1."*
7. **Igor Razgon, "The splitting power of branching programs of bounded repetition and CNFs of bounded width," ECCC TR24-160 (2024).** Verbatim: *"we introduce two new structural graph parameters d-pathwidth and clique preserving d-pathwidth … We prove that a d-SMNBP representing ψ(G) is of size at least Ω(c^{pw_d(G)}) … an exponential lower bound … ψ(K_n) … This lower bound is tight in the sense ψ(K_n) can be represented by a poly-sized n-SMNBP."*
8. **Shuichi Hirahara, Valentine Kabanets, Zhenjian Lu, Igor C. Oliveira, "Exact Search-To-Decision Reductions for Time-Bounded Kolmogorov Complexity," CCC 2024, LIPIcs 300, Art. 29; ECCC TR24-059.** Verbatim: *"the problem of checking if a string x can be generated by a t-time bounded program of description length s, is a long-standing open problem that dates back to the 1960s"*; *"Under the assumption that E requires exponential size circuits, we design polynomial-time average-case search-to-decision reductions for K^t"* (computed depth lemma: *"K^{t*}(x) − K^{p_dpt(t*)}(x) ≤ O(n/log n)"*).
9. **H. Goldberg, V. Kabanets, Z. Lu, I. C. Oliveira, "Probabilistic Kolmogorov Complexity with Applications to Average-Case Complexity," CCC 2022, LIPIcs 234, Art. 16.** Verbatim: *"every x ∈ {0,1}^n has the computational depth at most O(n/log n) for a time bound t ≤ 2^{O(n/log n)}."*
10. **Per Austrin and Kilian Risse, "Sum-Of-Squares Lower Bounds for the Minimum Circuit Size Problem," CCC 2023, LIPIcs 264, Art. 31.** Verbatim: *"SoS requires degree Ω(s^{1−ε}) to prove that f does not have circuits of size s (for any s > poly(n)). As a corollary we obtain that there are no low degree SoS proofs of the statement NP ⊄ P/poly."*
11. **Om Swostik Mishra and Rahul Santhanam, "An Explicit 3.5^n−o(n) / 4^n−O(log n) Size Lower Bound against General Boolean Circuits," ECCC TR26-260 (2026).** Verbatim: *"We give a 4^n − O(log n) lower bound on the size of Boolean circuits over the B₂ basis computing an explicit Boolean function F ∈ P … The proof of the lower bound uses the gate elimination technique … The main conceptual innovation is to consider substitutions on an underlying space of independent parameters."*
12. **Ran Raz, "A Note on Natural-Proofs for Super-Linear Lower Bounds for Linear Functions," ECCC TR26-008 (rev. 2026).** Verbatim: *"recent works on trapdoored matrices … imply that, assuming (strong but plausible) cryptographic assumptions, natural proofs cannot establish circuit lower bounds higher than n·polylog(n) for linear functions."*
13. **"On (simple) decision tree rank," Theoretical Computer Science (2023), DOI 10.1016/j.tcs.2023.114177.** Abstract read (ACM body fetch 403 → authors NOT SEARCHED). Verbatim: *"the minimal rank of the decision tree, first introduced by Ehrenfeucht and Haussler in 1989 … is closely related to the logarithm of the size, but is not polynomially related to depth … characterised by the value of a Prover-Delayer game first proposed by Pudlák and Impagliazzo in the context of tree-like resolution proofs."*
14. **"On parity decision trees for Fourier-sparse Boolean functions," ACM Trans. Comput. Theory (2024), DOI 10.1145/3647629.** Verbatim: *"there exists a parity decision tree of depth O(√k) that computes f … (Tsang, Wong, Xie, and Zhang, FOCS'13)."* Author list NOT SEARCHED (excerpt grade).
15. **arXiv:2511.21738, "On the Incompressibility of Truth With Application to Circuit Complexity" (2025).** Verbatim: *"we construct the Boolean function family {f_{Ω_n}}, where each Boolean function f_{Ω_n} … has its output bits equal to the first 2^n bits of Chaitin's constant Ω … Theorem 4.1. The boolean function family … requires 2-fan-in circuits of Ω(2^n/n) gates."* (Included as a cautionary pseudo-candidate, not a handle; see §6.12.)

Sources 3/14 (partial author strings) and 13 (403) were opened at excerpt/abstract grade; marked NOT SEARCHED on the unresolved fields, never ABSENT.

---

## 6. VERDICT per object (never averaged — all four tests applied)

### 6.1 C1 — ANF degree / F2-degree — REJECTED
- **(L) law:** PASS, but vacuous. deg(f_C) ≤ s holds (XOR adds degrees, AND multiplies; subadditive/submultiplicative), so small circuit ⇒ small ANF degree.
- **(S) space:** FAIL. Every multilinear ANF already has degree ≤ n, so the "envelope" is the whole 2^{2^n} function space — exactly Room AM enabler-2's Boolean failure. There is no C(n+d,d)-like finite comparable envelope; degree ≤ n is universal.
- **(W) witness:** FAIL. No fixed explicit family has an ANF degree above n; degree cannot be the cheap violation. (The rank version is C2.)
- **(G) gates:** FAIL algebrizing (AW) — the F₂-ANF polynomial method is the algebraic technique AW excludes; natural (RR) — low-degree-ANF absence is a bulk property.
- **Decision: REJECTED at S + W.** Reverser (R-C1): an ANF-derived handle whose envelope strictly excludes a target with an explicit low-degree-violating family — none opened; the envelope is the whole space by construction.

### 6.2 C2 — ANF flattening / tensor rank — REJECTED (the standing controller)
- **(L) law:** FAIL. Rank does not respect size in the usable direction: banked counterexample rank(f)=p² with size=4p−1 (violation at p=4); earlier *"rank ≤ L for a size-L circuit"* is **REFUTED**. Small circuit does not ⇒ small rank.
- **(S) space:** ranks are ordered integers — a bounded space exists in form — but the law failure empties it.
- **(W) witness:** FAIL. The ANF refutation is precisely the absence of a cheap gap: small circuits already reach rank ~size², so no fixed family has a rank violation small circuits cannot match. measure present, bond false.
- **(G) gates:** FAIL algebrizing (AW) + FAIL general-grade (the construction works over B_n for all n but yields no separation).
- **Decision: REJECTED at L + W.** Reverser (R-C2): a rank-like measure with a proved size⇒rank *upper* bound strictly below an explicit family's rank — the ANF counterexample forbids this form.

### 6.3 C3 — Fourier sparsity / spectral norm (general circuits) — REJECTED
- **(L) law:** FAIL. Size does not bound Fourier sparsity: AND_n has 2ⁿ−1 nonzero Fourier coefficients with O(n) gates (fan-in-2 basis); a size-s circuit can have full (2ⁿ) Fourier support. Source 2 (Sanyal): sparsity ranges up to 2ⁿ.
- **(S) space:** sparsity ∈ {1,…,2ⁿ} is ordered/bounded — but 2ⁿ is far too loose vs 2^{2ⁿ} functions, and the law is false, so the order cannot be used as a size knob.
- **(W) witness:** FAIL. Explicit small-circuit families (AND_n) already maximize sparsity; no cheap violation. Large sparsity is the *bulk* (random functions have ~2ⁿ), so any "large sparsity" property is large/natural (RR).
- **(G) gates:** FAIL natural (RR) + FAIL algebrizing (AW) + FAIL per-object (it is a norm of the function, not a handle on the algorithm). The log-rank line (source 3) targets communication complexity, not P/poly circuit lower bounds — FAIL terminus.
- **Decision: REJECTED at L + W + G.** Reverser (R-C3): a size-bounded sparsity theorem for unbounded-depth poly-size circuits with an explicit low-sparsity hard family — none opened; the AC⁰ positive is depth-restricted (C4).

### 6.4 C4 — Fourier concentration for AC⁰ (LMN / Tal) — REJECTED (the best restricted handle)
- **(L) law:** PASS (depth-restricted). Tal CCC 2017: size-m depth-d circuit has Fourier tail ≤ 2^{−Ω(k/log^{d−1}m)} above level k. This is a genuine size⇒handle law — the closest thing in the opened sources to a Boolean degree.
- **(S) space:** PASS (restricted). f is ε-concentrated on ≤ 2^{O(log log m · log^{d−1} m · log(1/ε))} Fourier coefficients — a finite ordered envelope, smaller than the truth table for constant d.
- **(W) witness:** PARTIAL. PARITY has all its Fourier mass at level n (a cheap explicit violation for AC⁰) — but that is a *restricted-class* witness; it does not violate at P/poly grade.
- **(G) gates:** FAIL general-grade (only depth-d AC⁰; the concentration degrades to vacuous as d grows, so it cannot reach P/poly). FAIL terminus: separates AC⁰, not P vs NP. Corroborated by banked Run 1465: the polynomial-method separating function MAJORITY is itself in TC⁰, so the degree measure cannot separate TC⁰ — the handle ceiling sits strictly below the target.
- **Decision: REJECTED at W(general-grade) + G.** This is the **nearest miss** and the one to price if a later frame changes the grade. Reverser (R-C4): a size⇒concentration law whose envelope remains bounded at *unbounded* depth with an explicit family outside it at P/poly grade — none opened; Tal's exponent is specifically log^{d−1} m.

### 6.5 C5 — Fourier dimension / decision-tree rank — REJECTED
- **(L) law:** FAIL. dim(f) = O(√sparsity(f) log sparsity(f)) (Sanyal) bounds dimension by *sparsity*, not by algorithm size; decision-tree rank ≈ log tree size bounds rank by *decision-tree* size, not circuit size. Neither is size⇒handle for poly-time algorithms.
- **(S) space:** PASS (integer measures, ordered, bounded by 2ⁿ / tree size).
- **(W) witness:** PARTIAL. The address function gives a quadratic sparsity–dimension gap; Prover-Delayer gives cheap rank certificates — but the witness is for query/communication complexity, not a ∀ over algorithms.
- **(G) gates:** FAIL terminus (query/decision-tree/communication, not P vs NP) + FAIL per-object-as-algorithm-handle (the measure is of a function given oracle, not of an algorithm).
- **Decision: REJECTED at L + G.** Reverser (R-C5): a dimension measure proved ≤ poly(circuit size) with an explicit family exceeding it — none opened.

### 6.6 C6 — treewidth / pathwidth / d-pathwidth — REJECTED
- **(L) law:** FAIL. A poly-size circuit can have large treewidth (up to its size); bounded treewidth is an extra structural promise, not a consequence of being poly-time. Source 5/6/7: the lower bounds are tradeoffs for low-treewidth/read-once/restricted models.
- **(S) space:** PASS (tw ∈ {1,…,n}, ordered, bounded).
- **(W) witness:** FAIL. Element distinctness has a size–treewidth *tradeoff* (source 5), but computing the minimal treewidth of a circuit is itself an optimization (a min) — no cheap violation check at an explicit family; and the witness is representation-dependent (not a function invariant), so it fails per-object (Fig 1 :28).
- **(G) gates:** FAIL general-grade (read-once/monotone/bounded-repetition models) + FAIL per-object (representation-dependent).
- **Decision: REJECTED at L + W + G.** Reverser (R-C6): a size⇒treewidth bound for general poly-size circuits plus an invariant (not representation-dependent) explicit violation — none opened.

### 6.7 C7 — intersection / cover complexity (fusion method, Cavalar–Oliveira 2025) — REJECTED
- **(L) law:** N/A as a handle — D_∩ and ρ are defined as **minima** over constructions; "small circuit ⇒ small D_∩" is tautological (the circuit *is* the construction). Self-scoring (Fig 1 :27).
- **(S) space:** PASS in form (integer minima, ordered).
- **(W) witness:** FAIL PASS-1. The expensive object is the min; the framework's own conclusion is that *"explicit super-logarithmic graph cover complexity lower bounds would have significant consequences"* — i.e., the violation is a lower bound one must first prove (produced, Fig 10 :42), and the only cheap density result is for *random* graphs (*"random graphs have linear graph cover complexity"*) — bulk, not per-object (Fig 1 :28, Fig 9 :60).
- **(G) gates:** FAIL terminus (it is a circuit-lower-bound program; banking it is forbidden by the route ceiling) + FAIL non-natural (a constructive large property would be natural; the sources themselves cite the Natural Proofs barrier).
- **Decision: REJECTED at W(min/bulk) + G.** Reverser (R-C7): a cover measure with a cheap non-producing per-object violation at an explicit graph/function — none opened; the paper explicitly leaves matching gate-elimination bounds open.

### 6.8 C8 — circuit complexity itself / formula size — REJECTED
- **(L) law:** PASS only tautologically — the "handle" is the size itself; deg ≤ s has no analogue because there is no semantic collapse. It reads the algorithm's own min (Fig 1 :27).
- **(S) space:** FAIL — no bounded envelope smaller than the truth table; the min ranges over all functions.
- **(W) witness:** FAIL PASS-1 (the min is the expensive object; MCSP on a truth table is self-scoring) — exactly Room AN C2 / Room AP, the ANF cautionary case generalized.
- **(G) gates:** FAIL non-natural (RR) + FAIL terminus.
- **Decision: REJECTED at S + W.** Reverser (R-C8): a size measure that is cheap to evaluate *outside* the min and bounded — none; MCSP's hardness is equivalent to the premise.

### 6.9 C9 — K^t / MINKT / conditional K^t / computational depth — REJECTED
- **(L) law:** FAIL as a handle on algorithms — K^t is a min over *programs generating a string*, not a function of an algorithm's size; the "small program ⇒ small K^t" direction is definitional, not a collapse.
- **(S) space:** FAIL — description lengths are integers but no finite envelope excludes a target; the ∀ over programs is not finitely discharged (Runs 1463/1464).
- **(W) witness:** FAIL PASS-1 + PASS-2 — definitional min + bulk average-case hardness; "computational depth K^t−K ≤ O(n/log n)" (sources 8/9) is an *averaging* upper bound over all x, a bulk reading (Fig 1 :28), and is defined via mins.
- **(G) gates:** FAIL per-object + FAIL non-natural/crypto-premise — K^t hardness ⇔ OWF is a conditional premise, not a handle; average-case currency is a filter (Room AS A2/A3).
- **Decision: REJECTED at W(PASS-1/2) + G.** Reverser (R-C9): a time-bounded measure that is not a min, is per-object, and has a cheap explicit violation — none opened; the OWF equivalences point up but their premise is a min (Room AQ U3–U7; one evidence pool).

### 6.10 C10 — SoS proof degree for MCSP — REJECTED (an anti-handle)
- **(L) law:** FAIL — the "degree" is the SoS *proof* degree, and the theorem says it must be **large** (≥ Ω(s^{1−ε})) to refute Circuit_s(f). A large-where-you-need-small measure is the opposite of a size-respecting handle.
- **(S) space:** FAIL as a handle — no bounded envelope is handed to the algorithm; the result is a barrier on refutations.
- **(W) witness:** FAIL — *"there are no low degree SoS proofs of NP ⊄ P/poly"* is a prohibition, not a cheap violation at an explicit family. It kills the premise rather than witnessing it.
- **(G) gates:** FAIL terminus (a proof-complexity barrier) + FAIL non-producing verifier (Fig 10 :42).
- **Decision: REJECTED at L + W.** Reverser (R-C10): a proof measure where small algorithms force small degree and an explicit family forces large degree — not opened; the cited theorem is the opposite direction.

### 6.11 C11 — gate-elimination explicit lower bounds (Mishra–Santhanam 2026) — REJECTED
- **(L) law:** N/A — a gate count is size itself, not a handle derived from size.
- **(S) space:** FAIL — a linear count 4n−O(log n) supplies no bounded ordered *space* into which the ∀ over algorithms collapses; it is one number for one function.
- **(W) witness:** FAIL — the explicit F∈P is the expensive object whose lower bound is proved by gate elimination, not a cheap check; and the source says *"it is not expected that this technique can lead to much better bounds."*
- **(G) gates:** FAIL general-grade ceiling (linear bounds only, not super-polynomial) + FAIL terminus (a circuit lower bound is banned by the route ceiling; this pass prices the handle, it does not bank the bound).
- **Decision: REJECTED at S + W + G.** Reverser (R-C11): a gate-elimination-style invariant that is a cheap per-object handle and yields a bounded envelope — none; the technique tops out at Cn.

### 6.12 C12 — "Incompressibility of Truth" (arXiv:2511.21738) — REJECTED (cautionary non-source)
- **(L) law:** FAIL — description length of a truth table is a min; no size⇒handle law for algorithms.
- **(S) space:** FAIL — no bounded envelope.
- **(W) witness:** FAIL — the "explicit family" is the first 2ⁿ bits of Chaitin's Ω, which is **non-computable**, hence not an explicit family in the P/poly sense; the argument is a counting/incompressibility min (Fig 1 :27). A preprint claiming exponential lower bounds from an uncomputable family is a fallacy, not a handle.
- **(G) gates:** FAIL explicitness + FAIL non-natural + FAIL terminus (it "proves" a lower bound that cannot be banked here).
- **Decision: REJECTED at W + G.** Kept as a named cautionary item so a later pass does not re-open it; NOT SEARCHED at full body grade beyond the abstract/Theorem-4.1 excerpt.

### 6.13 Controls (barriers, kept — not handle candidates)
- **Fig 1 :27 / Room AS:** the natural-proofs barrier is the *symptom* of having no non-producing measurement, not a handle. **Raz 2026 (source 12)** extends the barrier to linear functions under crypto assumptions, confirming the RR gate for any large+constructive measure.
- **Rooms C/F (banked):** resource-bounded measure reads bulk; EXP-completeness fixes the readings — the "space" a measure gives is not a handle on a fixed explicit family.

### 6.14 Overall decision

**CLOSE AS NO-BOOLEAN-DEGREE-IN-OPENED-SOURCES.** No opened source supplies a feature of poly-time algorithms that is simultaneously (L) size-respecting, (S) a bounded ordered space, (W) violated cheaply at a fixed explicit family, and (G) passes all six gates at general grade terminating at OWF/P≠NP. The nearest miss is C4 (Tal/LMN Fourier concentration): a genuine size⇒bounded-envelope law, but depth-restricted, with a restricted-class witness and a ceiling (TC⁰ contains the polynomial method's separator) strictly below the target. Every other class fails a specific test: the ANF family fails L/W (refuted rank, vacuous degree); Fourier-norm/rank/dimension/treewidth fail L or W; all min/lower-bound/bulk/counting candidates fail W (PASS-1/2) and G.

- **cost if wrong:** declaring any min/lower-bound candidate the handle would bank the expensive object as the witness (the very thing unproved, and forbidden by the route ceiling) or average a shared "measure" surface into a bond the ANF controller shows is false; declaring C4 general-grade would merge two grades (restricted AC⁰ vs P/poly).
- **undoable:** yes — a verdict, revisable on new evidence without touching the record.
- **reversed by (named, all imports not mints, none banked):** (R-C4) a size⇒bounded-envelope law with a cheap explicit violation at *unbounded* depth / general grade; (R-new) any handle with a proved L+S+W bundle on P/poly algorithms and a six-gate-clean cheap witness; (R-import) a frame whose closure contains a Boolean-degree analogue (source gate + non-producing shadow test, Fig 6 :23, Fig 8 :26-28). ALL are imports; body-grade portions not opened are NOT SEARCHED, never ABSENT.

### 6.15 Six-gate table (per object — never summed)

| object | non-rel (BGS) | non-alg (AW) | non-natural / premise (RR) | per-object (Fig 1 :28) | general-grade | terminus OWF/P≠NP | verdict |
|---|---|---|---|---|---|---|---|
| C1 ANF degree | — | FAIL (algebrizing) | FAIL (natural) | PASS | FAIL (envelope vacuous) | FAIL | REJECTED S+W |
| C2 ANF rank | — | FAIL | FAIL | PASS | FAIL | FAIL | REJECTED L+W (controller) |
| C3 Fourier norm | — | FAIL | FAIL (bulk) | FAIL | FAIL | FAIL (log-rank) | REJECTED L+W+G |
| C4 AC⁰ concentration | PASS (structure-based) | FAIL (Fourier/algebraic) | PASS (not natural) | PASS | FAIL (depth-d only) | FAIL (AC⁰ only) | REJECTED G — nearest miss |
| C5 dimension/rank | — | FAIL | PASS | FAIL (function-level) | FAIL | FAIL (query) | REJECTED L+G |
| C6 treewidth | PASS | PASS | PASS | FAIL (representation-dep.) | FAIL (read-once) | FAIL | REJECTED L+W+G |
| C7 cover/fusion | — | PASS | FAIL (min + RR) | FAIL (random bulk) | FAIL | FAIL (lower bound) | REJECTED W+G |
| C8 circuit min | — | — | FAIL | FAIL | FAIL | FAIL | REJECTED S+W |
| C9 K^t / depth | — | — | FAIL (crypto premise) | FAIL (bulk) | FAIL | FAIL (min bridge) | REJECTED W+G |
| C10 SoS degree | — | FAIL | PASS | FAIL | FAIL | FAIL (barrier) | REJECTED L+W |
| C11 gate elimination | PASS | PASS | PASS | PASS | FAIL (linear) | FAIL (bound not handle) | REJECTED S+W+G |
| C12 Ω-incompressibility | — | — | FAIL | FAIL (non-computable) | FAIL | FAIL | REJECTED W+G |

"PASS" on a gate means the candidate does not fail *that* gate; it never rescues a candidate that fails another. Two currencies (cheap-in-actions witness vs expensive min) are never summed (Fig 12 :125–130).

---

## 7. SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, how far?** Started at "find the Boolean feature playing degree's role for poly-time algorithms." Now: the handle is typed into four ordered tests (§1/§4), twelve candidate objects are dispositioned per object (§6), a per-class kill-map is produced (§6.14), the six gates are applied per object (§6.15), and the nearest miss (C4) is priced. Residual NARROWED: the failure is not a single missing gate but a uniform *bond* failure — either the law fails (no size⇒handle), or the space is vacuous, or the witness is the expensive/bulk object; the atom is unchanged (OWED).
2. **What traction held?** Seven required figure lines quoted verbatim before any verdict (§3.1), supporting lines (§3.2), six strain tests (§3.3), per-object currency/anchor census (§2), four tests fixed before testing (§4), fifteen opened sources with author/venue/year and verbatim quotes (§5), two marked NOT SEARCHED on the unresolved fields, per-object verdicts with named reversers (§6), and the barrier controls (§6.13). Refused terms with what refused them: ANF rank (banked refutation), bulk measure (Rooms C/F, Fig 1 :28), min/description length (Fig 1 :27, PASS-1), lower-bound-as-witness (Fig 9 :60 / Fig 10 :42), restricted-grade concentration (Fig 12 :117), non-computable "explicit" family (§6.12).
3. **What is still open, what closes it?** A general-grade Boolean handle with a cheap non-producing explicit-family violation (R-C4 / R-new), or an import from a frame whose closure contains one (R-import) — all imports (Fig 6 :23), kernel-validated when built, body-grade sources not opened NOT SEARCHED. Nothing here closes them. The atom stays OWED.
4. **What did the aggregate surface (unbundled)?** (a) ANF degree is size-respecting but its envelope is the whole space; (b) ANF rank is refuted (small circuits already have large rank); (c) general-circuit Fourier sparsity/norm is not bounded by size; (d) AC⁰ Fourier concentration IS a size⇒bounded-envelope law but depth-restricted with a restricted-class witness; (e) Fourier dimension/decision-tree rank bound by sparsity/tree size, not algorithm size; (f) treewidth is representation-dependent and not forced by poly-size; (g) cover complexity is a min whose violation is a lower bound; (h) circuit/complexity minima are self-scoring; (i) K^t/computational depth are mins + bulk averages; (j) high SoS degree is a barrier, not a witness; (k) gate elimination gives linear bounds and is not expected to scale; (l) Chaitin-Ω "explicit" family is non-computable; (m) natural proofs blocks large constructive measures; (n) bulk measure is fixed by EXP-completeness; (o) NOT FOUND ≠ ABSENT, NOT SEARCHED ≠ ABSENT; (p) cheap-in-actions witness and expensive min are two currencies. Sixteen distinct results, one line each, never merged.
5. **Each one's status?** MUST-REMAIN-TRUE: (a)–(p) as readings under the cited sources/figures; OWED: the general-grade handle (R-C4/R-new/R-import); EXCLUDED: any candidate lift in the opened sources, any ABSENCE claim, any banked circuit lower bound, any P=NP/P≠NP claim, any merged grade. No slot promoted across grades.
6. **Which is a room?** None new this pass. Re-opening Room AM/AN/AP/AQ/AR/AS or the AC⁰ concentration result would be repetition (failure #5). A future OUTWARD must name a frame whose closure contains a size-respecting bounded handle for poly-time algorithms with a cheap non-producing explicit-family violation (source gate + shadow test), with all four tests stated before it runs; no kernel build is handed here.

---

## 8. FIVE-NAMED-FAILURES CHECK

1. **Renamed closure.** Closure searched = structural size-respecting bounded measures of Boolean functions / poly-time algorithms in opened sources; atom hoped = a Boolean-degree candidate. Not a rename of Room AM (why arithmetic reached), AN (isomorphism), AP (single intermediate), AQ (first upward link), AR (bridge depth), or AS (filter). Most candidates resolve to banked closures, so no new reach is claimed; genuine new content is the four-test battery, the per-class kill-map, and the six-gate table. Not spent.
2. **Anchor read too narrowly.** The handle anchored to Room AM's six enablers / §4 and Fig 9 :60 / Fig 10 :42; law to deg ≤ s and the ANF refutation; space to C(n+d,d)-like ordered finite geometry; witness to "cheap violation at a fixed explicit family" (not any named complexity measure); grade to P/poly (not restricted depth/treewidth). All four constraints named; none over-claimed. Unresolved author fields and fetch failures marked NOT SEARCHED, never ABSENT.
3. **Inert vocabulary.** Every operative term cites its decider: *collapse handle* (Room AM enablers; §4), *size-respecting law* (deg ≤ s; ANF refutation), *bounded envelope* (Room AM E2), *cheap witness vs min/filter* (Fig 9 :60; PASS-1/2), *isomer/bond* (Fig 12 :117), *per-object vs bulk* (Fig 1 :28), *mint/import* (Fig 6 :21/:23), *general-grade* (Fig 12 :117), *NOT FOUND / NOT SEARCHED* (Fig 8 :39). Delete any and a step collapses; none inert.
4. **Descriptive pricing.** No numeric "handle score" invented. Each candidate typed in its own currency with source: degree (ANF, §5.1), F₂-rank (ANF refutation), Fourier sparsity/norm (Gopalan et al. CCC 2013), Fourier tail/concentration (Tal CCC 2017), dimension (Sanyal ToC 2019), treewidth (de Oliveira Oliveira STACS 2016; Lokshtanov et al. SODA 2018; Razgon 2024), cover min (Cavalar–Oliveira TOCT 2025), K^t/depth (HKLO CCC 2024; GKLO CCC 2022), SoS degree (Austrin–Risse CCC 2023), gate count (Mishra–Santhanam 2026). Two currencies never summed (Fig 12 :125–130).
5. **Repetition as traction.** One loop per distinct question. No second pass on Room AM (1560), AN (1562), AP (1563), AQ (1564), AR (1565), or AS (1566) is claimed as reach; all are references. C4's AC⁰ concentration is priced as the nearest miss, not promoted across grades; the barrier rows are controllers, not reach.

---

## 9. NEXT PIECE (no kernel-build spec — no candidate survived)

**No kernel build is handed, and no kernel-build spec is written.** This is a WATSON pass; the kernel build is a separate later pass, and no surviving handle exists to hand to it. The room closes **NO-BOOLEAN-DEGREE-IN-OPENED-SOURCES**; the atom stays **OWED**: a feature of poly-time algorithms with a proved **size⇒handle law**, a **bounded ordered envelope** (C(n+d,d)-like), and a **cheap non-producing violation at a fixed explicit family**, passing all six gates (non-relativizing, non-algebrizing, non-natural/crypto-premise named, per-object, general-grade by construction, terminating at OWF/P≠NP) — OR its import: a frame whose closure contains such a handle with provenance + non-producing shadow test (Fig 6 :23; Fig 8 :26–28), all four tests stated before it runs. All are imports, not mints; no circuit lower bound banked (route ceiling — the handle is priced, never the bound built); two grades never merged. Until one fires, the ∀ over poly-time algorithms stays a search, not a finite comparison. NOT FOUND, never ABSENT; body-grade portions not opened are NOT SEARCHED (Fig 8 :39).

**Precise kill-map (which property killed each class), as required by the closure:**
- **Law (L)** killed: C2 (ANF rank — refuted: rank multiplies, size adds), C3 (Fourier norm — AND_n: size ~n, sparsity 2ⁿ), C5 (dimension/rank — bounded by sparsity/tree-size, not algorithm size), C6 (treewidth — not forced by poly-size), C9 (K^t — a program min, not an algorithm-size function), C10 (SoS degree — must be large, the wrong direction), C12 (Ω-description — a min).
- **Space (S)** killed: C1 (ANF degree — envelope is the whole 2^{2ⁿ}), C8 (circuit min — no sub-truth-table envelope), C11 (gate count — one number, no space).
- **Witness (W, PASS-1/2)** killed: C2 (no gap — small circuits already reach rank ~size²), C7 (min + random-graph bulk), C8 (self-scoring min), C9 (min + bulk average), C10 (barrier, no violation), C11 (proved lower bound, expensive), C12 (non-computable "explicit" family).
- **Gate (G)** killed: C1/C2/C3 (algebrizing AW + natural RR), C4 (general-grade + terminus — the nearest miss, depth-d only, TC⁰ contains the separator), C5 (terminus: query/communication), C6 (general-grade + per-object), C7/C8/C9 (terminus/natural), C10 (terminus barrier), C11 (general-grade ceiling + terminus), plus barrier controls (natural proofs Raz 2026; bulk measure Rooms C/F).

P VS NP: OPEN. NO CLAIM ANYWHERE. NO CIRCUIT LOWER BOUND ATTEMPTED OR BANKED. TWO GRADES NEVER MERGED. VERDICT: NO-BOOLEAN-DEGREE-IN-OPENED-SOURCES — ATOM OWED, NOT FOUND NEVER ABSENT; SOURCES OPENED AT EXCERPT/GRADE-ONLY ARE NOT SEARCHED AT BODY GRADE, NEVER ABSENT. VALIDATION SEAT = THE KERNEL PLUS THE MATH/SCIENCE COMMUNITY. THE KERNEL IS THE ARBITER.
