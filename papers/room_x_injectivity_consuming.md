# ROOM X — the injectivity-consuming-reduction question (Room W's named piece)

Document-only WATSON loop. One room, one artifact. No builds; no Lean; no record append; no commit; no other writer's file touched. No P=NP or P!=NP claim is made or implied. No lower bound against any circuit class is attempted or banked (the route-ceiling clause): the only lower bounds quoted are lower bounds on CLASSES OF REDUCTIONS (GSV18's q-query bound on black-box amplification proofs), never on circuits. Two grades (formal / protocol) never merged; every conditional premise stays formally open; the kernel is the arbiter.

Seat header, verbatim from `papers/room_registrations.md` (ROOM X):

```
DECIDES: if an injectivity-consuming, non-generic reduction CAN be exhibited or designed at a named grade [the unnamed empty class Room W found: reductions whose correctness/benefit genuinely uses the one-to-one structure, which no banked closure bars and nobody has built] -> register the design and price the formalization; if the literature or a census shows the class cannot be named without collapsing into a banked closure [or the bar CAN be extended to injective-specific reductions, closing the route permanently] -> close accordingly [EXTENDED-BAR or NO-NAMED-ROUTE], keep R1 OWED. A = B -> do not run it.
HOURS: one document pass; web reads marked NOT SEARCHED on failure.
PRIOR CASE: Run 1530 (Room W: technique-renamed; thirteen classes dispositioned; the unnamed empty class named), Runs 1437-1439 (the atom OWED), Run 1514 (the gates).
ANALOGUE: an injectivity-consuming reduction is a reduction that breaks on any non-injective map [actors / currency / anchor = the reduction / the one-to-one structure / the XOR atom].
LIMIT: a design sketch is not an exhibit; state which property each proposed reduction consumes and whether GSV18's template covers it.
```

---

## QUESTION

Room W (Run 1530) dispositioned thirteen named technique classes and found them all re-entering banked closures or re-keying the statement. Its refinement: the atom's actual home is an **UNNAMED AND EMPTY class** — *injectivity-consuming, non-generic reductions* — which no banked closure bars (GSV18's bar covers function-generic black-box reductions; Viola 2026's refutation is for general non-injective f) and which nobody has named or built.

This room runs the question in its two horns, per the DECIDES clause:

- **Horn P (exhibit/design):** can a reduction be exhibited or *designed* at a named grade — a grade being a stated class of f (e.g., all injective one-way f), a currency (correlation advantage at fixed polynomial circuit size), and a target (c·δ² / α₁² with the 1/p removed) — whose correctness or benefit **genuinely uses the one-to-one structure**?
- **Horn B (extend the bar):** can GSV18's lower bound be extended to reductions guaranteed only on injective f, closing the route permanently?

Discipline enforced throughout (the registration's LIMIT): **a design sketch is not an exhibit.** For every candidate reduction below, two things are stated: (i) WHICH PROPERTY the reduction consumes, and (ii) whether GSV18's template covers it. Per the task's search brief, the census hunted injectivity-specific constructions under the headings: "injective one-way function XOR", "unique-input hardness amplification", "lossy functions injective amplification", post-2024, plus the identification of GSV18 itself and the [Wic18] fetch. Failures are marked NOT SEARCHED, never ABSENT.

The atom (inherited, not re-derived): for injective one-way f, can α₂ ≤ α₁² + 1/p (GNW95/Levin, banked) be sharpened to α₂ ≤ α₁² (or o(1)-additive) **at fixed polynomial size loss**; equivalently the two-instance inequality H1 ⟹ H2 at c·δ² (Run 1437). General f is pruned twice: dream-XOR refuted (Viola 2026), black-box proofs barred (GSV18 via Shaltiel TR20-094).

---

## DOMAIN CENSUS

**R: the residual.** The gap between {the candidate reductions/constructions that could populate the unnamed class, typed by their consumed property} and {one that survives typing at the atom's named grade}. The atom's arithmetic residual (α₁² + 1/p vs α₁²) is inherited from Runs 1438-1439.

- **arity 4**: (the candidate design or construction; the **consumed property** — the one thing that must be one-to-one-ness for the class to be populated; the closure set it is tested against {GSV18's template; the Viola-2026 shape; the route ceiling; the DJMW-style injective realization}; the **currency** of the statement produced {correlation advantage at fixed circuit size / fine-grained TIME / bit-security / worst-case-averageness}). The fourth slot is kept explicit because Room W's census showed currency re-keying is how a candidate dodges contact without reaching the atom.
- **symmetry**: the census is a **partition by consumed property** (the bond the reduction exploits), not by paper name. Two constructions sharing one consumed property are one class (isomers collapsed); two properties in one paper are two rows. The decisive isomer pair of this pass: consuming *one-to-one-ness* vs consuming *invertibility-of-a-linear-operator* — same atom list (a bijection is involved in both), different bond, different substance (Fig 12 :117).
- **scale**: one reading per (candidate, closure, currency, grade). Never averaged (Fig 1 :19, :42). Denominator stated per verdict row; the NOT SEARCHED list is explicit.

**Domains by actors / currency / anchor:**

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the candidate design space | the candidate reductions/constructions typed by consumed property (X1-X3 below; the named neighbor classes) | consumed property yes/no, per candidate, plus the currency of what is proved | a proof (the ground) |
| D2 the closures | GSV18's template (as stated at abstract level); the Viola shape; the route ceiling; the DJMW-style realization | re-entry yes/no, per candidate | the banked proofs |
| D3 the atom | injective one-way f, t = 2, fixed polynomial size | α₂ vs α₁² in the correlation currency | the ground, which does not update |
| D4 the verdict | register-and-price vs EXTENDED-BAR vs NO-NAMED-ROUTE | - | the ground |

Dependency order: candidate → consumed property → closure → atom → verdict. **Partition, not union**: the candidates are partitioned by consumed property; the closures are tested against each candidate independently; each re-entry is recorded, never merged. The two horns (P and B) are separate objects, never averaged: an unfinished Horn B does not soften a Horn P refusal, and vice versa.

---

## TETHER (primary, verbatim, quoted BEFORE concluding, per domain)

### T-X1 — D2: composing more proofs inside one closure cannot mint the atom; only a differing closure can

Fig 6 :21-23 "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: governs D2. A design whose proof mechanism stays inside the function-generic black-box template re-enters GSV18's closure no matter how it is dressed; only a mechanism whose closure genuinely differs (code-reading, structure-consuming at a load-bearing step) can carry the atom. Strain test: this line governs *where a new atom can come from*, not whether any specific template coverage holds — the coverage question against GSV18 is empirical (body-level), stated below with its own status. Supported.

### T-X2 — D1: enumerate the habitat before composing; what an injective OWF actually carries is read off, not assumed

Fig 11 :43-44 "The habitat is enumerated, never composed." — "List everything in contact with the residual, then what is in contact with those, and outward until the cascade stops mattering."

READING: governs D1's method. Before designing an "injectivity-consuming" reduction, enumerate what an injective one-way f actually SUPPLIES to a reduction: (a) each image y has exactly one preimage; (b) inversion is a total, well-defined functional problem on the image; (c) efficiently computable forward map; and — the negative face — (d) NO efficient way to sample a preimage of a chosen image (that is inverting f itself), hence NO efficient witness-preserving rerandomization on the image side for a generic injective f. The enumeration is what the verdict turns on. Strain test: Fig 11 governs habitats (actors/conditions/relations); applied here as the enumeration discipline over the reduction's available handles. Supported.

### T-X3 — D1: same atoms, different bond, different substance

Fig 12 :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

READING: governs the pass's central isomer pair. A reduction over invertible linear maps (x ↦ Mx) and a reduction over an arbitrary injective f both involve "a bijection" — same atom list. But the named self-amplification reductions consume the ALGEBRAIC bond (low-rank updates preserving solutions; the self-correction identity), and one-to-one-ness alone carries no such bond. Two entries with an identical ingredient set are different things. Strain test: Fig 12 :117 is the isomer definition; the typing below applies it per candidate. Supported.

### T-X4 — D3/D1: the currencies of the neighbors and of the atom are two readings, held apart

Fig 12 :125 "A composition costs in two currencies, and they do not add."

Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

READING: the pass's strongest new neighbor (hardness self-amplification for linear systems) states its price in fine-grained TIME (overhead O(1/α) in runtime) with an almost-everywhere-worst-case guarantee; the atom is stated in the correlation-advantage currency at fixed polynomial circuit size. A neighbor's success in its currency is not progress on the atom's; a neighbor's linear overhead is not the atom's 1/p. Held apart, never merged. Supported.

### T-X5 — D3: the averaging step is where the slack lives, and the neighbors still pay an averaging-flavored price

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

READING: inherited (banked at Runs 1438-1439): the 1/p is born in the averaging/coordinate-extraction step. The pass adds a corroborating datum: the best named non-generic amplification (self-amplification) achieves overhead **inverse-linear in the success probability** — the same order as the naive repetition-like aggregation — not the sharp square the atom demands. The field's best structure-consuming reduction still pays the aggregate-shaped price. Strain test: Fig 1 governs per-slot bookkeeping; extended as banked to the proof's extraction step. Supported (banked reading, one new corroborating row).

### T-X6 — D4: a search that finds nothing is never a proof of absence; the close is scoped to the named space

Fig 8 :39 "So a search that finds nothing is never a proof of absence."

Fig 8 :40-43 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

READING: governs D4. Whatever close is stamped, it is a statement about the space the searches reached: the named candidates, the identified neighbor classes, and the identified template scope. It is never a proof that injectivity-consuming reductions are impossible. The honest close names its own boundary. Strain test: Fig 8 :39 governs absence claims; the close below is a naming-route verdict, not an impossibility theorem. Supported.

### T-X7 — D2/D3: the counterexample side is imported, never derived inside

Fig 9 :19 "the witness is always imported"

READING: the threat to the atom (an injective realization of a Viola-shaped witness) is an imported construction, conditional on an object nobody has (an explicit XOR-bad hard predicate). It is registered as the standing reverser with its condition named; it is not derived here and not banked as a refutation. Strain test: Fig 9 :19 governs witnesses; applied to the counterexample's provenance. Supported.

**Tether status.** The reading — "only a differing closure can mint (T-X1); enumerate what injective f supplies before designing (T-X2); the linear-invertibility isomer is not injectivity-consumption (T-X3); the neighbor currencies are held apart (T-X4); the named non-generic amplifications still pay an aggregate-shaped price (T-X5); the close is scoped to the searched space (T-X6); the counterexample is imported and conditional (T-X7)" — is triangulated across Fig 1, 6, 8, 9, 11, 12 (low overlap). Two strains recorded: (i) Fig 3 :27 ("A link with no instrument is not a link that works. It is a link nobody has looked at.") was considered for the unnamed-class question and REJECTED as governing the loop's chain links, not technique classes — not used to decide any row; (ii) Fig 13 :47 (banked at Run 1439 for the general-case wall) was NOT re-used here — the realization threat is typed through T-X7 instead. No row was decided by a strained line.

---

## WORLD (sources actually opened in this pass; every quote with author, venue, year; failures marked NOT SEARCHED)

### 1. Grinberg, Shaltiel, Viola, *Indistinguishability by adaptive procedures with advice, and lower bounds on hardness amplification proofs*, FOCS 2018 / ECCC TR18-061. Opened: the ECCC report page with the full abstract (all revisions); **the PDF body was NOT fetched** (ECCC download returned an unsupported content type; two attempts). GSV18 — the bar Room W cited second-hand — is identified and quoted at abstract level.

- "We use the second, fixed-set lemma to prove lower bounds on black-box proofs for hardness amplification that amplify hardness from δ to 1/2−ε. Specifically:"
- "Reductions must make q = Ω(log(1/δ)/ε²) queries, implying a ``size loss factor'' of q. We also prove the lower bound q = Ω(log(1/δ)/ε) for ``error-less'' hardness amplification proofs, and for direct-product lemmas. These bounds are tight."
- "Reductions can be used to compute Majority on Ω(1/ε) bits, implying that black box proofs cannot amplify hardness of functions that are hard against constant depth circuits (unless they are allowed to use Majority gates)."

READINGS: (a) the bound is on a CLASS OF REDUCTIONS (q queries, size-loss factor q) — a reduction-class lower bound, quoted within the route-ceiling clause, never a circuit bound; (b) **whether the template covers reductions guaranteed only on injective f is a BODY-level question and is NOT READ this pass** — the abstract states the class as "black-box proofs for hardness amplification" without stating the reduction's guarantee scope. Horn B therefore stays open at exactly this point: the named obligation is *one full-text read of TR18-061's Definition section, asking whether the bad-instance construction requires f to range over all functions or can be confined to injective ones*. (c) The bound is stated for amplification δ → 1/2−ε — a DIFFERENT regime from the atom's exponential-α₁ regime; the bridge runs through the banked GSV18-via-TR20-094 statement ("cannot reach ε = 1/k^{ω(1)}"), not re-derived here.

### 2. Couteau, Melissaris, Sajith, *Hardness Self-Amplification in Linear Algebra and Fine-Grained Cryptography*, arXiv:2611.04680 (3 Nov 2026, cs.CC). Opened: full HTML (abstract, introduction, technical overview through the low-rank walk and Fourier sections). **The pass's strongest new source.**

- Abstract: "Our main technical contribution is a hardness self-amplification method based on random low-rank updates: we show how to turn an algorithm that solves an inverse-polynomial fraction of random linear systems into a solver which succeeds for every right-hand side of almost every matrix. Our reduction increases the runtime only linearly in the inverse of the original success probability."
- On the field's own escape from the black-box negative: "Brzuska and Couteau [19,20] pursued this goal for strong forms of average-case hardness in 𝖭𝖯: they asked whether the nonexistence of FGOWFs would imply algorithms slightly faster than brute-force for all 𝖭𝖯 problems on average, when amortizing over multiple instances. Unfortunately, their main result is negative, ruling out black-box reductions achieving this win-win result. Therefore, we pursue a different route: rather than aiming for speedups for general 𝖭𝖯 problems ..., we seek to find useful win-win results from concrete problems for which faster algorithms would have far-reaching consequences."
- The mechanism, verbatim: "Using random low-rank shifts is a natural idea: computing N = M + uv⊤ for random u, v ∈ 𝔽q^n takes O(n²) operations. Furthermore, when M and N are invertible, the Sherman–Morrison formula recovers M⁻¹y from N⁻¹y and N⁻¹u with only O(n) additional operations: a solver for N gives a solver for M using two calls."
- The consumed structure, verbatim: "we seek a rerandomization with two features: first, given the fixed solver 𝒪, there should be an efficient way to apply the rerandomization while preserving the ability to recover the solution. Second, starting from *most* matrices, a short sequence of these rerandomization steps should reach matrices on which 𝒪 succeeds."
- Table 1 row (linear systems): "O((T + n^{2+o(1)})/α)" — the overhead is **inverse-linear in the success probability α**.
- "Our additive walk is a lazy walk on the classical bilinear forms graph, in which two matrices are adjacent when their difference has rank one."
- The open problem, verbatim: "The two reductions above ... leave open the goal of proving an unconditional fine-grained worst-case to average-case reduction for solving linear systems. We view it as the main open problem of our work. ... this goal appears to be out of reach of the techniques recently developed in unconditional reductions for matrix multiplication and linear problems, as solving linear systems lacks the ''low-degree'' structure of these problems."

READINGS: (a) this is a NAMED, BUILT, post-2024 instance of the genus Room W left unnamed — a **non-generic, structure-consuming reduction**: it does not work for all functions; it works because the object is a linear map over a field, and its correctness step (solution-preserving low-rank rerandomization via Sherman–Morrison, with the det(I + uv⊤) = 1 + v⊤u invertibility check) **consumes invertibility of the linear operator, i.e. one-to-one-ness of the specific map x ↦ Mx**; (b) but the property the reduction LOAD-BEARINGLY consumes is *efficient witness-preserving rerandomization*, which is bought by the algebraic bond (rank-one updates), not by one-to-one-ness as such — the same reduction breaks on non-injective maps AND on injective-but-non-linear maps alike; per the census's partition it is the algebraic class, not the injectivity class (isomer, T-X3); (c) its currency is fine-grained TIME with an almost-everywhere-worst-case guarantee — a different object from the atom (T-X4); (d) its overhead is inverse-linear O(1/α) — the aggregate-shaped price, not the sharp square (T-X5); (e) its own account confirms Room W's reading of BC25: the black-box negative is real, and the field's response was to go structure-keyed and CONCRETE, not to build injectivity-consuming generic reductions.

### 3. Kondapaneni, Lu, Tyner, Wichs, *Counterexamples to Hardness Amplification of Inefficiently Verifiable Puzzles and NIZK Soundness*, IACR ePrint 2026/3142, published ASIACRYPT 2026. Opened: the ePrint landing page (full abstract). PDF body NOT fetched (403 on eprint.iacr.org; mirror transport error).

- "Starting with the work of Yao (FOCS '82), it is known that such hardness amplification indeed holds for efficiently verifiable puzzles (e.g., inverting a one-way function). On the other hand, Canetti, Halevi and Steiner (TCC '05) gave a counterexample showing that hardness amplification fails for inefficiently verifiable puzzles, assuming non-malleable commitments. But their puzzles crucially need to allow for solutions of a priori unbounded size. What if we only consider the more natural case of puzzles with some fixed polynomial bound on the solution size? We give new counterexamples to hardness amplification for such inefficiently verifiable puzzles."
- Authors: Manu Kondapaneni; George Lu (NTT Research); LaKyah Tyner (Aarhus); **Daniel Wichs** (Northeastern, NTT Research).
- From the body as surfaced by search indexing (search-returned snippet, PDF unread): "Assuming subexponential DDH, LWE, injective one-way functions, and Conjecture 5.21, there ..." — injective OWFs appear as an INGREDIENT of a counterexample construction.

READINGS: (a) the atom's puzzles (inverting an injective f; predicting a hardcore bit) are **efficiently verifiable** — in this regime amplification HOLDS (Yao '82, per the paper's own opening); the 2026 counterexamples live in the INEFFICIENT-verification regime, so they do not expand the atom's counterexample space; (b) the ingredient pattern repeats the banked BIKSW shape: a counterexample construction that CONSUMES an injective OWF as an ingredient while the refuted amplification statement is about a different (here: inefficiently verifiable) object — ingredient ≠ refuted-instance, kept apart; (c) **[Wic18] provenance sharpened**: the 2026 amplification-counterexample line is led by the same author name (Wichs) that Room W could not resolve in [Wic18]; the thread is live and consequential, but [Wic18] itself remains UNOPENED (see NOT SEARCHED).

### 4. Hirahara, Shimizu, *Hardness Self-Amplification from Feasible Hard-Core Sets*, FOCS 2022. Opened: title/venue only, via CMS's reference list and search (FOCS 2022 proceedings listing). Body NOT READ — NOT SEARCHED beyond this.

- From the quantum successor's text (arXiv 2510.15721, read only as a snippet in search): "More recently, Hirahara and Shimizu [HS23] proposed a fundamentally different and significantly simpler framework for hardness self-amplification. Instead of relying on additive combinatorics, they ..."
- From CMS's related-work: "Hirahara and Shimizu [41] extend this direction to binary matrices with integer products, using expander walks in an encoding for approximate list decoding."
- From the FOCS 2022 title itself: self-amplification is keyed on a **feasible hard-core set** — a structural hypothesis about WHERE the hardness lives.

READING: a second named instance of the non-generic, structure-consuming genus — keyed on the hardcore-set hypothesis (the very machinery whose set-learning step births the 1/p in GNW95). Its direction is worst-case → average-case, the OPPOSITE of the atom's pair → single direction; recorded as a named neighbor with its direction stated, never averaged with the atom. NOT SEARCHED: full text, and any possible bridge from feasible hard-core sets to the two-instance inequality.

### 5. *Worst-Case to Average-Case Reductions for Linear Algebra: Optimal, Simple, and General*, arXiv 2612.21504 (Dec 2026). Opened: search-returned abstract snippet only.

- "inputs in time O(T/α + n² log(1/α)/α). This greatly generalizes the work of Hirahara and Shimizu [STOC '23] from matrix multiplication to arbitrary polynomials in matrices (and their transposes)."

READING: the self-amplification line is ACTIVE post-2026 (a generalization within weeks of CMS); same genus, algebraic grade, inverse-linear-overhead family. Census row only; NOT SEARCHED further.

### 6. STOC 2024 proceedings table of contents. Opened (full TOC page, grep). The search brief's candidate ("assuming injective one-way functions ... parallel repetition ... mirror the classical results of Bellare") **could not be located in the opened TOC excerpts** — the snippet appears stitched from another page. The candidate paper is NOT SEARCHED (unlocated, not absent).

### 7. Lossy-function line (light census, snippets only): *Targeted Lossy Functions and Applications* (PKC 2021, via par.nsf.gov snippet: "The above only achieves lossiness of 1 bit, but can amplify the lossiness arbitrarily via parallel repetition"); Peikert's lossy TDFs (web.eecs.umich.edu snippet: "We show that lossy trapdoor functions imply injective (one-to-one) trapdoor functions in the traditional sense"); ePrint 2026/1210 snippet (lossy mode / injective mode). READING: the lossy-functions line amplifies a structure that injective functions LACK (lossiness, rank deficiency) — the mirror image of the census's question, recorded as a boundary marker; NOT SEARCHED further.

### 8. ePrint 2026/3176, *Succinct Interactive Commitments and Arguments for NP from Exponentially Hard Regular One-Way Functions* (snippet). READING: regular OWFs ("every image point has the same known number of preimages; injective one-way functions are a special case") — a construction paper keyed to regularity, adjacent to but not the atom. Census row; NOT SEARCHED further.

### Read at the parent loops only, not re-opened (banked; cited for state, never re-derived)

- GNW95 (ECCC TR95-050): "We do not know how to remove this slackness" (Run 1438/1439).
- Viola 2026 (ECCC TR26-033/TR26-096): Theorem 1, the quadratic-polynomial witness; "All available proofs incur a similar loss of γ" (Run 1439; Room W).
- Shaltiel TR20-094 quoting GSV18: "these limitations cannot be circumvented by black-box reductions" (Run 1439).
- LTW05 Theorem 1 (permutation black-box near-optimality); DJMW 2012 (non-injective counterexamples); HL18 (the two avenues, "necessarily non-black-box"); BIKSW ITC 2022 (DreamXOR counterexample consuming injective OWFs as ingredients) — Runs 1435-1439, 1530.
- TR11-016 (Artemenko-Shaltiel): the Ω(1/ε)-query bound for non-uniform adaptive reductions, and the [GSTS07/Ats06] escape hatch — reductions guaranteed only for efficient D (Run 1530; Room W).

### NOT SEARCHED (failures marked, never ABSENT)

- **[Wic18]** — the single most consequential unopened source for the atom's refutability (Room W's flag; carried). This pass attempted the fetch SIX further ways (ePrint PDF: 403; author-site PDF: 522/401; four reference-hunt searches incl. Semantic Scholar API: rate-limited; OpenAlex reference-list pull: Cloudflare challenge; jina text proxy: blocked). The reference is UNRESOLVED; the recorded hypothesis is that it is a 2018 item by Daniel Wichs (talk/note/personal communication) — the same author who now leads the 2026 amplification-counterexample line (source 3). NOT SEARCHED — never ABSENT; the fetch stays the top open obligation.
- **GSV18's full text (TR18-061 body)** — the reduction-class Definition and the bad-instance construction are unread (PDF unfetchable this pass). This is Horn B's named obligation (see Verdict).
- **Hirahara-Shimizu FOCS 2022 / STOC 2023 full texts** — the feasible-hard-core-set framework and its possible bridge to the two-instance inequality. NOT SEARCHED.
- **BC25 (Brzuska-Couteau, J. Cryptology 2025) primary text** — opened ONLY at second hand through CMS's own account of it (quoted above); the primary's theorem statement and its black-box model's exact scope NOT SEARCHED.
- **KLTW26 body (2026/3142 PDF)** — the DDH/LWE/injective-OWF+Conjecture-5.21 construction's details. NOT SEARCHED.
- **STOC 2024 candidate paper** — unlocated in the opened TOC. NOT SEARCHED.
- **"unique-input hardness amplification"** — the search brief's heading: three searches returned no named amplification concept for OWFs under that term (noise hits only: unique-input points in cellular automata, unique input operands in circuit design, UI challenges in proofs-of-work-adjacent work). NOT FOUND ≠ ABSENT.

**Denominators.** Sources opened this pass: 6 (GSV18 abstract-level; CMS full; KLTW26 abstract-level; STOC TOC partial; 2612.21504 snippet; eprint 2026/3176 snippet) plus 2 light-census snippet clusters (lossy line; regular-OWF line) and the four banked parent-loop readings. Searches run: ~14. Every "only N" below carries these denominators.

---

## VERDICT (per object, never averaged)

### The candidate table — what was typed, which property it consumes, what the template does

| candidate (design or named construction) | consumed property (the load-bearing step) | GSV18 template coverage (as stated at abstract level) | currency of what is proved | disposition |
|---|---|---|---|---|
| **X1** unique-preimage extraction (design sketch: use that each y has exactly one preimage to extract a single inverter from the pair-predictor without the mixture step) | *claimed*: unique preimages. *Typed*: the step where injectivity would have to pay (hardcore-set learning / averaging over the second coordinate) is distribution-generic; injectivity is not consumed at any load-bearing step | a reduction of this shape works for ALL f — function-generic — inside the template's stated scope | correlation (the atom's currency) — but the proof mechanism re-enters the averaging step the banked reading forbids | **collapse into the function-generic template; refused as injectivity-consuming** |
| **X2** witness-preserving rerandomization transplanted to injective f (the CMS pattern: rerandomize samples cheaply while preserving the solution, then walk to where the solver succeeds) | *typed honestly*: efficient witness-preserving rerandomization — which for a generic injective f is UNAVAILABLE: sampling a uniform preimage of a chosen image point IS inverting f. The named instances (CMS; HS22/23; 2612.21504) buy it with the ALGEBRAIC bond (rank-one updates + Sherman–Morrison; the self-correction identity) | not covered by GSV18 (the named instances are not XOR-lemma reductions) — but also not the atom's statement | fine-grained TIME, almost-everywhere-worst-case guarantee (T-X4) | **alive at the algebraic grade as a named class; EMPTY at the generic injective grade by handle-absence; not the atom** |
| **X3** injective realization of a Viola-shaped witness (design of a COUNTEREXAMPLE, not a reduction: for any one-way permutation f and any explicitly computable predicate g that is α₁-hard yet has pair-XOR correlation ≫ α₁² against size-s circuits, set b(x) := g(f(x)); then b is hardcore for f at level α₁ and the pair-XOR advantage of b is exactly g's) | none — it consumes an explicit hard XOR-bad predicate, whose existence is a P≠NP-grade open object (Viola's witness is existential, not efficient) | not a reduction; a refutation candidate | correlation (the atom's currency) | **registered as the standing reverser, sharpened from the banked horn "make Viola's witness injective and one-way"; conditional; no explicit g exists in anything opened** |
| **N1** hardness self-amplification (CMS 2026; the named class) | invertibility of a linear operator + the algebraic bond | not an XOR-lemma reduction; the template question is out of scope for it | fine-grained time | **named neighbor; not injectivity-consuming (isomer, T-X3)** |
| **N2** feasible-hard-core-set self-amplification (Hirahara-Shimizu FOCS 2022) | the hardcore set's feasibility (a structural hypothesis on where hardness lives) | not read (full text NOT SEARCHED) | worst-case → average-case for Boolean functions — the OPPOSITE direction to the atom's | **named neighbor; direction-reversed; one read owed** |
| **N3** KLTW26's 2026 counterexamples | nothing consumed about injectivity — inefficient verification is the keying | out of scope (different verification regime; amplification HOLDS for efficiently verifiable puzzles per the paper's own opening) | puzzle-hardness / NIZK soundness | **does not expand the atom's counterexample space; injective OWFs appear as ingredients only (banked pattern)** |
| **N4** lossy-function amplification | lossiness — the structure injective functions LACK | out of scope | lossiness bits | **mirror-image marker, not a candidate** |

### Per-question verdicts

**Q1 — Horn P: can an injectivity-consuming, non-generic reduction be exhibited or designed at the atom's named grade?** **NO, at the searched space, with the mechanism named.** Both design sketches typed (X1, X2) fail typing: X1's claimed property is not consumed at any load-bearing step (the reduction is function-generic and re-enters the template plus the banked averaging objection); X2's real consumed property (efficient witness-preserving rerandomization) is exactly what one-to-one-ness ALONE does not supply — for a generic injective f there is no efficient way to act on the image side without inverting f — and the named reductions that do consume a structure buy it algebraically (N1, N2), at a different grade, object and currency. The class at the generic grade ("all injective one-way f, correlation currency, fixed size") therefore cannot be POPULATED by any design found or constructed in this pass: every route to a consumed property either collapses into the function-generic template (banked closure) or into the algebraic structure-keyed neighbor class (a different object). Scoped per T-X6: this is a census of the searched space, not an impossibility proof.

**Q2 — Horn B: can GSV18's bar be extended to injective-specific reductions?** **NOT ESTABLISHED, and the obligation is now precisely located.** No source extends the bar (nothing opened states it; no search surfaced it); this pass neither attempts nor prices the extension as a proof. What the pass adds: GSV18 is now identified and quoted at source (TR18-061/FOCS 2018, abstract level), and the extension question is reduced to ONE body-level check — whether the fixed-set-lemma bad-instance construction can confine f to injective maps. That check is named as the next piece. EXTENDED-BAR is therefore not available; the route is not closed permanently by the bar.

**Q3 — status per question (must-remain-true / possibly-true / excluded):**
- For efficiently verifiable puzzles, hardness amplification holds — **must-remain-true** (KLTW26's own opening, quoting Yao '82; the atom's puzzles are in this regime).
- The dream form is false for general f — **must-remain-true** (banked, Viola 2026).
- GSV18's q-query lower bound holds for the black-box amplification class as it defines it — **must-remain-true** (opened abstract); its coverage of injective-restricted reductions — **possibly-true either way, body-level, NOT READ**.
- A generic injective f supplies no efficient witness-preserving rerandomization — **must-remain-true** as arithmetic (sampling a uniform preimage of a chosen image is inverting f); the census claim that no named reduction consumes one-to-one-ness per se — **possibly-true, search-bounded**.
- An injectivity-consuming reduction exists (is designable) — **possibly-true** (nothing excludes it; the close of Q1 is scoped).
- The atom holds for injective f — **possibly-true**; the atom fails for injective f via X3 — **possibly-true** (requires an explicit XOR-bad hard predicate; nothing opened exhibits one); the two are held as the live fork, never averaged.
- The named non-generic amplifications pay an aggregate-shaped price (inverse-linear overhead, not the sharp square) — **possibly-true as a generalization** from the opened instances (CMS's O(1/α); HS22/23's framework), one read owed on HS22.

**Q4 — name the reverser.** Four events would re-open or overturn this close: (i) opening [Wic18] and finding a real injective-OWF repetition failure — moves the atom toward UNREACHABLE; (ii) an explicit XOR-bad hard predicate g (efficiently computable, α₁-hard, pair-XOR correlation ≫ α₁²) — X3 then kills the atom at the permutation grade, R1 closes UNREACHABLE; (iii) a body-level reading of TR18-061 showing the bad-instance construction admits injective f — Horn B succeeds, the route closes permanently (EXTENDED-BAR); (iv) any reduction exhibited whose correctness uses one-to-one-ness at a load-bearing step at fixed polynomial size — Horn P succeeds, the class registers and the mint prices. Any one of these re-opens the room.

**The one-sentence verdict:** at the searched space, the unnamed class stays unnamed AND unpopulated — the only named non-generic reductions that "consume a bijection" consume it through the algebraic bond (hardness self-amplification, CMS 2026 / Hirahara-Shimizu 2022-2023 / 2612.21504), at a different grade, object and currency, while one-to-one-ness alone supplies unique preimages and no efficient handle — so the room closes **NO-NAMED-ROUTE** (the class cannot be named into an exhibit at the atom's grade without collapsing into the function-generic template or into the structure-keyed neighbor class), R1 stays **OWED**, Horn B stays open at one body-level check, and the two conditional threats (the [Wic18] evidence; the explicit-predicate realization X3) are registered as the standing reversers.

---

## THE SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, and how far have you come?** Started: Room W's named residual — an unnamed, empty class of injectivity-consuming non-generic reductions, with two horns (exhibit, or extend the bar) and one unopened source ([Wic18]). Now: the class is typed against four candidates and four named neighbors; GSV18 is identified at source (TR18-061) and Horn B is reduced to one body-level check; the neighbor genus ("hardness self-amplification") is NAMED with three post-2024/2026 instances; the counterexample space is bounded (efficient verification amplifies; the 2026 counterexamples are for the inefficient regime); [Wic18]'s provenance hypothesis sharpened (Wichs leads the 2026 counterexample line) but still unopened.
2. **What traction has been found?** (a) GSV18 opened at source with its exact lower-bound statements — the bar is now a quoted object, not a second-hand name; (b) CMS 2026 — a built, named, structure-consuming non-generic reduction family, with its consumed property (solution-preserving low-rank rerandomization), its currency (fine-grained time), and its overhead (inverse-linear) all read; (c) the handle-absence observation: one-to-one-ness supplies unique preimages but no efficient rerandomization — the reason the unnamed class resists population; (d) the KLTW26 regime boundary: amplification holds for efficiently verifiable puzzles, so the atom's counterexample space was NOT expanded by 2026's counterexample wave; (e) X3 — the banked reverser sharpened into a conditional design with its exact missing ingredient named (an explicit XOR-bad hard predicate).
3. **What is still open, and what would close it?** (a) Horn B — closed by one full-text read of TR18-061 (does the bad-instance construction admit injective f?); (b) [Wic18] — closed by opening it (still the top evidence for/against the injective case); (c) the atom itself — closed by an exhibit (registers the class) or by an explicit predicate (refutes it) or by the bar extension (closes the route); (d) the HS22 feasible-hard-core-set bridge — one read.
4. **What did the aggregate surface?** Unbundled, one per line: (a) GSV18-at-source; (b) the named neighbor genus with its three instances; (c) the isomer pair (invertibility-consumption vs injectivity-consumption); (d) the handle-absence mechanism; (e) the currency split (fine-grained time vs fixed-size correlation); (f) the regime boundary (efficient vs inefficient verification); (g) the X3 conditional; (h) the [Wic18] provenance hypothesis.
5. **What is each one's status?** (a) must-remain-true at abstract level, body unread; (b) must-remain-true as named instances (opened); (c) possibly-true as a typing, arithmetic-backed on the negative face; (d) must-remain-true as arithmetic, possibly-true as a census claim; (e) must-remain-true (Fig 12 :125-130); (f) must-remain-true (KLTW26's own opening); (g) possibly-true, conditional; (h) unresolved, NOT SEARCHED.
6. **Which of them is a room?** Two, named not run this beat: **the GSV18-template room** (one full-text read of TR18-061; Horn B's whole content) and **the [Wic18] fetch** (carried from Room W; now with the Wichs-line hypothesis recorded). The HS22 read is a third small candidate; the neighbor genus (N1/N2) is a named class worth a census of its own only if the GSV18-template room returns "template does not cover" — name it then, do not open it now.

---

## THE FIVE NAMED FAILURES CHECK

1. **Rooms that rename a closure** — the closure searched is named (the design space for injectivity-consuming reductions, plus the bar-extension route) and is Room W's own named residual, run here for the first time; the neighbor genus surfaced is typed as a DIFFERENT object (isomer, currency-split), not adopted as a rename of the atom. Not a rename, not a second pass.
2. **The anchor read too narrowly** — the anchor is a proof; every claim is document-grade with author/venue/year; the one second-hand attribution (BC25 through CMS) is marked as exactly that; GSV18 is marked abstract-level with the body-level gap named rather than papered over.
3. **Inert vocabulary** — every figure line used decides a step: Fig 6 :21-23 types the closure coordinate; Fig 11 :43-44 fixes the enumeration method that produced the handle-absence observation; Fig 12 :117 types the isomer pair; Fig 12 :125-130 holds the currencies apart; Fig 1 :19/:22 types the aggregate-shaped price; Fig 8 :39-43 scopes the close; Fig 9 :19 types the counterexample's provenance. Deleting any of these changes a verdict row. Two candidate lines were strain-tested and REJECTED (Fig 3 :27; Fig 13 :47) and are recorded as unused.
4. **Pricing that is descriptive** — per candidate, the consumed property and the template coverage are stated (the table); where a contact is unpriced it is WRITTEN as unpriced: Horn B's body-level check is named as an obligation, not priced as a proof; the formalization price of a hypothetical exhibit is unpriced because no candidate survives typing; the HS22 bridge is unpriced (full text unread). The two currencies are never summed.
5. **Repetition as traction** — no other room ran this closure; Room W censused TECHNIQUE CLASSES, this room typed DESIGN CANDIDATES and the bar-extension route against the consumed-property partition; the new faces (GSV18-at-source, the self-amplification genus, the handle-absence mechanism, the X3 sharpening, the KLTW26 regime boundary) are not re-derivations of banked gaps. The [Wic18] fetch is a carried obligation whose attempts are counted, not replayed as progress.

---

## THE NEXT PIECE

1. **The GSV18-template room (Horn B's whole content):** one full-text read of ECCC TR18-061 — locate the Definition of the black-box amplification proof (the reduction class) and the bad-instance construction; ask the single question: does the construction require f to range over all functions, or can it be confined to injective maps? If it can be confined, the bar extends, the route closes permanently (EXTENDED-BAR), and R1 keeps only its non-black-box residue; if it cannot, Horn B stays open and the unnamed class stays live.
2. **Open [Wic18]** (carried; now with the recorded hypothesis that it is a 2018 Daniel Wichs item — the author who leads the 2026 amplification-counterexample line, ePrint 2026/3142). A failure of parallel repetition for an injective OWF family would move the atom toward UNREACHABLE; one more fetch attempt, then NOT SEARCHED stands.
3. **Open Hirahara-Shimizu FOCS 2022** (*Hardness Self-Amplification from Feasible Hard-Core Sets*): direction-reversed relative to the atom, but keyed on the exact machinery (hardcore sets) whose learning step births the 1/p — whether a feasible-hard-core-set hypothesis can carry the two-instance inequality is one read away.
4. Not run this beat: the CMS/2612.21504 neighbor genus as its own room (only if the GSV18-template room returns "template does not cover"); the X3 conditional (an explicit XOR-bad hard predicate is a P≠NP-grade open object — named as the standing reverser, never attempted here).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
