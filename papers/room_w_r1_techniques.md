# ROOM W — the R1 technique census: the proof-technique space for the injective one-way sharp t=2 XOR

Document-only WATSON loop. One room, one artifact. No builds; no Lean; no record append; no commit. No P vs NP claim is made or implied, and no lower bound against any circuit class is attempted or banked (route-ceiling clause): the only lower bounds quoted are lower bounds on classes of *reductions* (LTW05; Artemenko-Shaltiel TR11-016), never on circuits. Two grades never merged; every conditional premise stays open.

Seat header, verbatim from `papers/room_registrations.md` (ROOM W):

```
DECIDES: if a named technique class exists that can prove the injective one-way sharp t=2 XOR [remove the 1/p at fixed polynomial size; Run 1439's surviving atom] without re-entering {black-box [GSV18-barred], the refuted dream-XOR form [Viola 2026], the route ceiling} -> register the class and price the contact; if every candidate technique re-enters one of those closures -> close as TECHNIQUE-RENAMED, keep R1 OWED. A = B -> do not run it.
HOURS: one document pass; web reads marked NOT SEARCHED on failure.
PRIOR CASE: Runs 1437-1439 (the state: the two-instance inequality, the sharp XOR, the 1/p pruning - the atom OWED), Run 1514 (Room N: the gates), the seat/bridge split (Run 1515).
ANALOGUE: a technique census after a no-go sweep [the Run 1499 pattern: the survivors are the candidate space].
LIMIT: 'plausible for injective f' is not a technique; state which barrier each candidate technique contacts.
```

---

## QUESTION

The atom (Run 1439's only survivor): for an **injective one-way** f (in particular a one-way permutation), can the XOR-lemma bound at t = 2 be sharpened from the best proved

α₂ ≤ α₁² + 1/p at size loss s/poly(n, 1/p)  (GNW95, Levin's proof)

to an o(1)-additive or exact form **at fixed polynomial size loss** — or, equivalently for the permutation case, can the two-instance inequality (H1 ⟹ H2 at c·δ², `papers/loop_two_instance.md`) be proved? The general case is pruned twice over: the dream XOR lemma is REFUTED (Viola 2026, ECCC TR26-033/TR26-096), and black-box proofs are BARRED (GSV18 via Shaltiel TR20-094: black-box reductions cannot reach ε = 1/k^{ω(1)}).

This room does not try to prove the atom. It censuses the **technique space**: every named proof-technique class for hardness amplification / XOR lemmas / direct products, and asks, per class, exactly the registration's question — *can it prove the injective atom without re-entering {the black-box bar, the refuted dream-XOR form, the route ceiling}?* Per class, two things are stated: (i) **WHICH BARRIER it contacts**, and (ii) **WHAT INJECTIVITY WOULD BUY IT**. "Plausible for injective f" is recorded as no technique at all.

---

## DOMAIN CENSUS

**R: the residual of the census.** The gap between {the named technique classes, dispositioned} and {a class that contacts the atom without re-entering the three closures}. The atom's own arithmetic residual (α₁² + 1/p vs α₁²) is inherited from Runs 1438-1439 and is not re-derived here.

- **arity 3**: (the technique class, the closure set it is tested against {GSV18 black-box bar; the Viola-2026 dream-XOR refutation; the route ceiling}, the atom's regime: injective one-way f, t = 2, exponential α₁, fixed-polynomial size loss). A fourth slot — the **statement's currency** (correlation advantage α vs bit-security/Rényi advantage vs uniform-complexity class) — is kept explicit, because re-keying the currency is one of the ways a candidate avoids contact without reaching the atom.
- **symmetry**: the census is a **partition by proof mechanism** (the bond between the two copies), not by paper name. Two papers sharing one mechanism are one class (isomers collapsed, Fig 12 :117); two mechanisms in one paper are two rows. A technique class that agrees with another about the atom while drawing on the same evidence (same averaging step, same reduction template) is ONE witness (Fig 2 :18-21), not two.
- **scale**: one reading per (class, closure, currency, regime). Never averaged (Fig 1 :19, :42). The census denominator is stated per row: what the searches actually surfaced, with the NOT SEARCHED list explicit.

**Domains by actors / currency / anchor**:

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the technique space | the named technique classes for amplification (the census rows T1-T13) | reduction efficiency (size loss) vs additive error, at fixed size | a proof (the ground) |
| D2 the closures | the three banked negative rows: GSV18's bar; Viola 2026's refutation; the route ceiling | re-entry yes/no, per class | the banked proofs |
| D3 the atom | injective one-way f, the t = 2 XOR, fixed polynomial size | α₂ vs α₁² in the CORRELATION currency | the ground, which does not update |
| D4 the verdict | register-and-price vs TECHNIQUE-RENAMED | - | the ground |

Dependency order: technique → closure → atom → verdict. Partition, not union: the technique classes are partitioned by mechanism; the closures are tested against each class independently (a class can re-enter more than one closure; each re-entry is recorded, never merged).

---

## TETHER (primary, verbatim, per domain; quoted BEFORE concluding)

### T-W1 — D2: a technique inside the black-box closure cannot mint the atom; only a differing closure can move the wall

Fig 6 :21-23 "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: this governs D2 exactly. Every technique whose proof mechanism is a function-generic black-box reduction lives inside ONE closure; composing more of them (new proofs inside the template) never adds the atom. The atom can come only from a class whose closure differs — which is the census's organizing question, not a verdict. Strain test: this line governs *where a new atom can come from*, not whether any specific class holds it. Supported.

### T-W2 — D3: the slack lives in the averaging step, which is the forbidden aggregation

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

READING: inherited from Runs 1438-1439 (banked): the 1/p is born in the averaging/coordinate-extraction step (GNW95's own words; Arora-Barak's mixture decomposition, Thm 19.2). Any technique that extracts one coordinate by averaging re-pays it. A candidate that does NOT average would have to extract the coordinate by a different bond — that is the structural signature the census looks for. Strain test: Fig 1 governs the per-object bookkeeping; it forbids the averaging step as *evidence*, and the banked reading extends it to the proof's extraction step. Supported (banked at 1438, not re-derived).

### T-W3 — D3: the general case is a real wall, not only a proof artifact

Fig 13 :47 "space has directedness. If the whole carries a property neither part has, the whole is not the parts arranged."

READING: Viola 2026's counterexample is this line made theorem: some f genuinely have f^{⊕2} correlation ≫ ε², witnessed by a quadratic polynomial. The census must therefore treat the general-case closure as proved, not as an open conjecture; the only unpruned case is the injective one-way one, because injectivity blocks the known counterexamples (DJMW/DreamXOR are non-injective — banked at Run 1437). Strain test: the line governs composition of kinds; applied here as the general principle "whole may exceed parts". Supported (banked at 1439).

### T-W4 — D1/D3: two currencies — a candidate that re-keys the currency has not paid the atom

Fig 12 :125 "A composition costs in two currencies, and they do not add."

Fig 12 :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them and will not notice the shortfall."

Fig 12 :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart."

READING: the atom is stated in the correlation-advantage currency. A technique that proves an isomer in a DIFFERENT currency (bit-security loss in bits, Rényi advantage, uniform-complexity class) has produced a different object, and the two readings must be held apart, never merged. This is the census's tool for classifying the re-keying candidates (T7, T8, T11). Strain test: the line governs price-accounting; used here to type each candidate's output statement. Supported.

### T-W5 — D1: the witness is imported; a barrier census cannot self-certify its own completeness

Fig 9 :19 "the witness is always imported"

Fig 14 :152 "Neither is readable from inside one instrument: the limit cannot be self-certified; the witness is always imported. (Fig 8 :37, :19)"

READING: this census can show that every NAMED class re-enters a closure; it CANNOT show that no class exists. "Technique-RENAMED" is a statement about the named space, bounded by the searches run; it is never a proof of absence (Fig 8 :39: "So a search that finds nothing is never a proof of absence"). The close below is therefore scoped: every NAMED candidate dispositioned; the atom stays OWED; the unnamed space is the residual, named. Strain test: Fig 14 :152 governs limits read from inside one instrument; the census is one instrument (the named literature). Supported — and it is what scopes the verdict.

### T-W6 — D2: underivable vs unreachable-at-budget

Fig 8 :40-43 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions. Underivable: go outside. Unreachable-at-budget: the term is already in the closure and was not found, so the remedy is more search, not another atom."

READING: for the injective atom, the census shows the atom is NOT in any named class's reachable set as those classes stand. Whether it is unreachable-at-budget inside the black-box template (more search there is dead by GSV18) or underivable there (a new class needed) is exactly the split the census sharpens: GSV18's bar says the function-generic black-box route is a wall, which pushes the atom OUTWARD — to a class whose closure differs. Supported.

**Tether status.** The reading — "the atom can come only from a differing closure (T-W1); every averaging-based class re-pays the slack (T-W2, banked); the general case is a proved wall (T-W3); currency re-keyings are different objects, held apart (T-W4); the census is not a proof of absence and its close is scoped to the named space (T-W5); the wall pushes the atom outward, so the census's honest product is a named unnamed-space, not a registered class (T-W6)" — is triangulated across Fig 1, 6, 8, 9, 12, 13, 14 (low overlap). One strain recorded: Fig 8 :56-57 ("relativization barriers are a KNOWN union-surplus case … 'not tested forward'") governs barrier *fittedness*, not technique classes — it was NOT used to decide any row; the closures used are proved theorems (GSV18, Viola 2026, LTW05, Artemenko-Shaltiel), not fitted analogies.

---

## WORLD (sources actually opened in this pass; search-returned full text where the PDF fetch was blocked, marked per source)

### 1. Viola, *Revisiting the XOR lemma*, ECCC TR26-033 rev. 1 (Aug 2026). Opened: search-returned full text (PDF fetch not needed; text read).

- "At least four different proofs of the XOR lemma are available, see [GNW95, Vio26, Vio]. Levin [Lev87, GNW95] proves it for k = 2, then iterates. He shows that f^{⊕2} has correlation ≤ ε² + γ with circuits of size (γ/n)^c s − n^c, for any γ. Every occurrence of 'c' denotes a possibly different real > 0. All available proofs incur a similar loss of γ in circuit size."
- "They credit Rudich for the observation that this dream version is false for black-box proofs."
- Impagliazzo 1995's closing question, quoted verbatim in the paper: "Why in all Yao-style arguments is there a trade-off between resources and probability, rather than a real increase in the hardness in the problem? If f is hard for resources R, the parity of many copies of f should still be hard for resources R, not just some slightly smaller bound."
- "Variants of the dream XOR lemma have been studied in many other works including [BGI08, BIK+22, BC25, BCS24, TYY11, DJMW12]. In this paper we show that the dream XOR lemma is false."

READINGS: (a) the refutation is unconditional and general; (b) the four-plus available proofs all pay the γ loss — the named proof space is closed against the dream form; (c) the reference list names the post-2024 dream-XOR-variant literature: **BC25** = Brzuska-Couteau, *On building fine-grained one-way functions from strong average-case hardness*, J. Cryptology 38(1), Art. 8, 2025; **BCS24** = Bauer-Couteau-Sadeghi, *Fine-grained non-interactive key exchange, revisited*, CRYPTO 2024, LNCS 14921, pp. 286-312. Both are fine-grained constructions from average-case hardness — construction papers, not proofs of the atom; listed, not opened (NOT SEARCHED, see below).

### 2. Viola, *The dream XOR lemma is false*, ECCC TR26-096 rev. 2 (June 2026). Opened: search-returned full text.

- Theorem 1 verbatim: "Let n and k be even and let S be a set of functions from [2]^n to [2]. There is f : [2]^n → [2] that has correlation ≤ 2^{−n/2}·c log(2^{n/2}·|S|) with any function in S, but f^{⊕k} has correlation ≥ (2^{−n/2})^{k/2} with a quadratic polynomial modulo 2 in kn variables."

READING: the witness is a quadratic polynomial — the counterexample shape is *low-degree*, which is what makes it unconditional. f is [2]^n → [2], not injective, not an inversion problem. Same content as TR26-033 rev. 1 (the two reports merged there); kept as two citations, one object.

### 3. Holmgren-Lombardi, *Cryptographic Hashing from Strong One-Way Functions (Or: One-Way Product Functions and their Applications)*, ePrint 2018/385 full version / FOCS 2018. Opened: full text (ePrint PDF and IEEE page).

- "Although their counterexample heavily relies on the fact that there are multiple permissible solutions to each instance x, there is also evidence that parallel repetition sometimes fails to increase the security of *injective* one-way functions [Wic18]."
- "Moreover, one-way product functions may exist even if parallel repetition does not amplify the hardness of *any* function f beyond negligible. In particular, f_1, …, f_k may not all be the same function, and may be sampled from a joint distribution on k-tuples of functions."
- The two named avenues: (1) "any 'natural' δ-secure injective OWF family also serves as a candidate one-way power family with security roughly δ^k" — a CANDIDATE, not a proof; (2) "It may be possible to 'fortify' any one-way function family F into a related family F′ whose security *does* amplify" — a CONSTRUCTION of a new family.
- "proving (with necessarily non-black-box techniques) that parallel repetition amplifies the hardness of specific one-way functions -- for example, all one-way permutations -- suffices to directly bypass Simon's impossibility result."

READINGS: this is the atom's named frame (the two-instance inequality = symmetric 2-OWPF). Three census-bearing facts: (a) HL18's *own* words flag [Wic18] as evidence of failure for injective OWFs — injectivity does NOT block everything, only the known counterexamples (strain banked; [Wic18] NOT SEARCHED); (b) the two "avenues" change the OBJECT (a joint-sampled family; a fortified related family) — they are constructions, not proofs of f^{⊕2}'s sharpness for a given f, so they cannot witness the atom; (c) "necessarily non-black-box" is HL18's own named requirement for the amplification proof.

### 4. Lombardi, MIT PhD thesis (DSpace@MIT, 2022). Opened: full text.

- Definition 7.18/7.19 (symmetric k-OWPF vs one-way power families); the same [Wic18] passage; the discrete-log multiple-instance support (CK18) — an algebraic-structure exhibit, not a technique for arbitrary injective OWFs; "these optimal parallel repetition results are far stronger than what is required".

READING: the thesis confirms no technique class for the atom surfaced between HL18 and 2022; the candidate route is assumption-keyed (specific families), not mechanism-named.

### 5. Lin-Trevisan-Wee, *On Hardness Amplification of One-Way Functions*, TCC 2005 (ECCC TR04-096; Trevisan's page full text). Opened (also opened at the parent loop; re-read here).

- Theorem 1: "Let F^{(·)} be a fully black-box construction of ε(n)-secure functions from (1−δ(n))-secure permutations … Then q ≥ Ω((1/δ)·log(1/ε)) and ℓ ≥ n + Ω(log 1/ε) − O(log q)."
- "Finally, we prove that any 'weakly black-box' construction with parameters q(n) and ℓ(n) better than the above lower bounds implies the unconditional existence of strong one-way functions (and, therefore, the existence of a weakly black-box construction with q(n) = 0)."

READING: a lower bound on a CLASS of proofs (fully black-box; and weakly black-box beyond the bound ⟹ unconditional OWFs). At k = 2 the black-box direct product cannot reach exponential security. This is a reduction-level bound, not a circuit bound — quoted within the route-ceiling clause. What injectivity would buy this class: nothing in the theorem's scope — the class is defined on permutations already (the theorem is ABOUT permutations), so injectivity is fully inside its coordinates and it still pays.

### 6. Artemenko-Shaltiel, *Lower bounds on the query complexity of non-uniform and adaptive reductions showing hardness amplification*, ECCC TR11-016 rev. 1 (2011). Opened: full text.

- "All hardness amplification results in the literature suffer from 'size loss' meaning that s′ ≤ ε · s."
- "We show that every non-uniform reduction must make at least Ω(1/ε) queries to its oracle (even if the reduction is *adaptive*). This implies that proofs by non-uniform reductions must suffer from size loss."
- "It was pointed out in [GTS07] that the techniques of [GSTS07, Ats06] … are not black-box in a sense that we now explain. … The reductions used in [GSTS07, Ats06] are only guaranteed to perform in case D is efficient, and are therefore not captured by Definition 1.2."

READING: the strongest named closure for the *advice/adaptive* candidates: every non-uniform reduction (adaptive, advice-carrying, function-specific-allowed in one variant) must suffer size loss. The paper's own escape-hatch — reductions guaranteed only for EFFICIENT D — is the corridor's non-black-box coordinate, named at [GSTS07/Ats06] and NOT developed into an XOR-atom technique anywhere in what I read.

### 7. Watanabe-Yasunaga, *Bit-Security Preserving Hardness Amplification*, ePrint 2023/795 (TCC 2024). Opened: abstract + proof-structure pages.

- "the hardness is amplified from mildly hard (close to 1) to very hard 1/2 + ε by inducing ε² multiplicative decrease of the circuit size. Translating such a statement in terms of the bit-security framework … may cause a bit-security loss of log(1/ε). To resolve this issue, we derive a new variant of the XOR lemma in terms of the Rényi advantage, which directly characterizes the bit security."
- "we prove a new variant of the hardcore lemma in terms of the conditional squared advantage; our proof uses a boosting algorithm that may output the ⊥ symbol in addition to 0 and 1".
- The loss accounting read from the text: L^amp(n) = O(log(1/δ)).

READING: the post-2024 XOR-lemma improvement with the least size loss — but in a DIFFERENT currency (Rényi/bit-security advantage), and the proof mechanism is still hardcore-lemma-by-boosting (an averaging-flavored extraction). The KAKEN 2024 project report for this work states the open face in the authors' own words: "下界について検討する。特に、ブラックボックス的な証明技法の枠組み内での下界を明らかにし" — i.e. the optimality question is expected to be decided by black-box lower bounds. Contact: currency re-key (T-W4); the correlation-currency atom is not paid; the underlying mechanism re-enters the GSV18 bar for that currency.

### 8. Healy-Vadhan-Viola, *Using Nondeterminism to Amplify Hardness*, ECCC TR04-087 (2004). Opened: full text.

- "We note that most results on hardness amplification against circuits, including ours, are black-box (though there have been some recent results using non-black-box techniques in hardness amplification against uniform algorithms; see [IW2, TV])."
- Negative: "no monotone 'black-box' hardness amplification can amplify unbalanced functions of unknown bias".

READING: the pointer to the one genuinely non-black-box amplification line (Impagliazzo-Wigderson-style, Trevisan-Vadhan) — against UNIFORM algorithms. The class exists and its closure differs (code/derandomization-using); but its proved statements are uniform-grade (BPP vs P, PRG constructions), not the circuit-correlation atom at fixed poly size. Statement-shape re-key.

### 9. Ben-David-Blais, *Direct Product Theorems for Randomized Query Complexity*, FOCS 2025 (arXiv 2512.08268). Opened: full text.

- "Both of these direct product theorems are obtained by taking a new approach. Instead of directly analyzing the query complexity of algorithms, we introduce a new measure of complexity of functions that we call *discounted score*. We show that this measure satisfies a number of useful structural properties, including tensorization, that make it particularly suitable for the study of direct product questions."
- Theorem 1 (optimal direct product): R_{γ^n}(f^n) ≥ Ω(n · \bar{R}_γ(f)) with \bar{R}_γ the *maximum distributional* query complexity — "no such characterization in terms of average-case query complexity can hold".

READING: the one post-2024 NEW MECHANISM in the direct-product space: define a measure that tensorizes, bypassing reductions entirely. Proved in the QUERY model. The circuit analogue — a size measure for predictors that tensorizes — is exactly an unnamed mint; no such measure exists in what I read, and injectivity is not a hypothesis of any of their theorems (they hold for arbitrary f), so injectivity would buy this class nothing on the import side.

### 10. *A Strong Direct Sum Theorem for Distributional Query Complexity*, CCC 2024 (LIPIcs vol. 300, art. 16). Opened: abstract page.

- "A key idea in our work is the first use of the Hardcore Theorem (Impagliazzo 1995) in the context of query complexity. We prove a new resilience lemma that accompanies it, showing that the hardcore of f^{⊗k} is likely to remain dense under arbitrary partitions of the input space."

READING: same mechanism family (measure/density tensorization over the hardcore), same model restriction. Corroborates row 9 as the mechanism's direction of motion; not a circuit technique.

### 11. Badrinarayanan-Ishai-Khurana-Sahai-Wichs, *Refuting the Dream XOR Lemma via Ideal Obfuscation and Resettable MPC*, ITC 2022 (LIPIcs vol. 230, art. 10). Opened: Dagstuhl abstract + excerpt pages (also opened at the parent loop).

- Theorem 3 (informal): "Assuming the existence of public-coins differing-inputs obfuscation (PCdiO), extended second-preimage resistant (ESPR) hash functions, and injective one-way functions there exists an explicit counterexample to the dream XOR lemma."

READING: the dream-XOR-variant class (obfuscation-hardcoded structure) is refuted-in-form; note the counterexample CONSUMES an injective OWF as an ingredient while the refuted f itself is non-injective (banked at Run 1437). The class re-enters the dream-XOR closure.

### 12. Viola-Wigderson, *Local Expanders*, ECCC TR16-129 rev. (2016). Opened: report page + abstract.

- "(3) more efficient error reduction for randomized algorithms, and (3) more efficient hardness amplification of one-way permutations."

READING: the expander-walk derandomization line for permutation amplification — improves constants, stays black-box. Re-enters the GSV18 bar.

### 13. Jaiswal, *A note on the relation between XOR and Selective XOR Lemmas*, ECCC TR19-105 (2019). Opened: full text.

- "We give a reduction from the Selective XOR lemma to the standard XOR lemma. Our reduction gives better quantitative bounds for certain choice of parameters and does not require the assumption of being able to sample (x, f(x)) pairs."

READING: a form-to-form reduction between XOR variants — bookkeeping inside the black-box closure; no new mechanism.

### Read at the parent loops only, not re-opened (banked, cited for state not verdict)

- GNW95 *On Yao's XOR-Lemma* (ECCC TR95-050 rev. 2010) — the slackness passage ("We do not know how to remove this slackness"), the dream form, the hard-core Lemma 6 (Run 1439).
- Shaltiel TR20-094 (ECCC, rev. 2023) quoting GSV18 FOCS 2018 — "these limitations cannot be circumvented by black-box reductions"; class-reduction extensions (Run 1439).
- Arora-Barak Ch. 19 Theorem 19.2 — the mixture decomposition, where the slack is born (Run 1439).

### NOT SEARCHED (failures marked, never ABSENT)

- **[Wic18]** — the reference HL18 cites as "evidence that parallel repetition sometimes fails to increase the security of injective one-way functions". Two searches on the reference did not resolve the document (it appears to be a talk/survey; the citation graph check on the Conjura-harvested problem page found only two citing papers, neither relevant). NOT SEARCHED — and this is the single most consequential unopened source for the atom's refutability.
- **BC25 (Brzuska-Couteau, J. Cryptology 2025)** and **BCS24 (Bauer-Couteau-Sadeghi, CRYPTO 2024)** — identified from Viola's reference list; fine-grained-construction papers, NOT SEARCHED (their relevance to the atom, if any, is as assumption-keyed constructions — same object-change pattern as HL18's avenues).
- **TYY11**, **BGI08** — identified from the same list; NOT SEARCHED.
- Goldreich-Levin STOC 1989; Impagliazzo 1995 hardcore-set paper full text (its closing question read only through Viola's quotation); Impagliazzo-Wigderson (IW2) and Trevisan-Vadhan (TV) originals — NOT SEARCHED (the uniform-grade class read only through Healy-Vadhan-Viola's own pointer and its negatives).

The census denominator: 13 classes dispositioned from 13 opened documents plus the three banked parent-loop readings. Every "only N" in the verdict below carries this denominator: the named literature surfaced by the searches, capped by the document pass.

---

## VERDICT (per object, never averaged)

### The census table — T1-T13, with barrier contact and what injectivity buys

| class (mechanism) | named instances opened | barrier contacted | what injectivity would buy | disposition |
|---|---|---|---|---|
| **T1** Levin's averaging / GL hard-core extraction | GNW95; Viola 2026's "four proofs … all available proofs incur a similar loss of γ" | **GSV18 bar** (the class IS the function-generic black-box reduction; Rudich: dream version false for black-box proofs) | nothing — the extraction is function-generic by design; injectivity is not a hypothesis the averaging step consumes | re-entry |
| **T2** Fourier / norm-comparison | GNW's "Three XOR lemmas" exposition (stat(π) ≤ √N·maxbias(π), read via the survey) | GSV18 bar; worse size loss (√N) | nothing — basis-change arithmetic, no structure of f consumed | re-entry (corroborates T1's closure; ONE evidence pool, one witness) |
| **T3** list-decoding / uniform direct product | IJKW10 (SICOMP 2010, banked at parent: "optimal to within constant factors"); STV line | GSV18 bar (constant slack irreducible in-class) | nothing — agreement algorithms are function-generic | re-entry |
| **T4** derandomized products / expander walks | IKW02; Viola-Wigderson TR16-129 (permutation-specific!) | GSV18 bar — note: TR16-129 is permutation-specific and still inside the template | improved constants only; injectivity already assumed (permutations) and the γ loss stands | re-entry |
| **T5** non-uniform reductions with advice / adaptive | Shaltiel-Viola STOC 2008; Artemenko-Shaltiel TR11-016 | **the class carries its own proved lower bound**: Ω(1/ε) queries even adaptive ⟹ size loss unavoidable | nothing — the lower bound holds for adaptive, advice-carrying, and function-specific reductions | re-entry (barrier INSIDE the class) |
| **T6** dream-XOR / obfuscation-hardcoded structure | BIKSW ITC 2022 (PCdiO + ESPR + injective OWFs); the BGI08/BC25/BCS24 variant line | **the dream-XOR closure** — refuted unconditionally for general f (Viola 2026), conditionally counterexampled in-form (BIKSW) | nothing — the class's mechanism (embed a hard instance behind an obfuscated gate) is exactly what injective-permutation f lacks (no gate, no witness structure) | re-entry |
| **T7** Rényi-advantage / bit-security re-normalization | Watanabe-Yasunaga TCC 2024 (ePrint 2023/795) | currency re-key (T-W4): the correlation atom is not paid; underlying boosting mechanism re-enters GSV18 for the correlation currency; the authors' own KAKEN note expects black-box lower bounds to settle optimality | nothing — a change of normalization is not a change of mechanism; Fig 12 :125-130: the currencies are held apart, never converted | re-keyed object, not the atom |
| **T8** non-black-box UNIFORM-grade amplification | IW2 / TV as named by Healy-Vadhan-Viola TR04-087 ("non-black-box techniques in hardness amplification against uniform algorithms") | no GSV18 contact (the closure genuinely differs — code/derandomization-using), but the proved statements are uniform-grade (BPP vs P; PRG constructions) | the class could in principle consume f's code (f's code is available to the prover) — but no named instance produces the fixed-poly-size circuit-correlation statement; the shape is re-keyed | re-keyed statement, not the atom |
| **T9** OWPF-family manufacture / fortification | HL18's two avenues (candidates; "fortify" F into F′); Lombardi thesis Defs 7.18-7.19 | **object-change**: it manufactures a NEW family (joint-sampled or fortified) rather than proving f^{⊕2} sharp for the given f; a construction, never a proof of the atom | everything — but spent on a different object; HL18's own words: "may exist even if parallel repetition does not amplify the hardness of any function" | object-change, excluded for the atom |
| **T10** measure-tensorization / discounted-score | Ben-David-Blais FOCS 2025; CCC 2024 strong direct sum (query model) | **no contact yet**: the mechanism (a measure that tensorizes, bypassing reductions) has no circuit analogue named — the size measure for predictors that tensorizes IS the unnamed mint; GSV18's bar is dodged by the mechanism but the atom is not reached | nothing visible — the theorems hold for arbitrary f; injectivity is not consumed by measure-tensorization | import unpriced; no named contact |
| **T11** meta-complexity OWF characterizations | Liu-Pass K^t; Hirahara-Lu-Oliveira TR24-136 (pKt, read via search); Liu-Pass ITCS 2026 (boundary-MINK, read via search) | class-level re-key: characterizes OWF EXISTENCE; the atom is a fixed-family amplification statement | the transfer bridges move EXISTENCE claims, never per-object bounds (Run 1473: no direct edge) | re-locates, not the atom |
| **T12** quantum parallel repetition | efficient quantum parallel repetition (ePrint 2023/1783, read via search: "the classical 2-message counterexample by … [DJMW12] generalizes to the post-quantum setting, thus the negligible term is inherent") | different model; corroborates DJMW's shape, not the atom | nothing — quantum-model results do not lift (Room L, banked NO-LIFT-ROUTE) | out of scope |
| **T13** hardness magnification | banked at Run 1431 ("magnification [lands in circuit lower bounds]") | **route ceiling** — excluded by the DECIDES clause itself | - | excluded by clause |

### Per-question verdicts

**Q1 — is there a named technique class that can prove the atom without re-entering the three closures?** **NO.** Every NAMED class dispositioned above re-enters a closure (T1-T6), re-keys the statement, currency or object so that the atom is not what is proved (T7-T9, T11-T12), is excluded by the clause (T13), or is an import with no named contact (T10). Denominator: the 13 classes from the opened sources; NOT SEARCHED list stated above.

**Q2 — the honest refinement the census surfaces.** The closures, as banked, cover *function-generic* black-box proofs (GSV18's reductions are defined for all f) and the *general* dream form (Viola's f is a Boolean function, non-injective). A **third coordinate exists that NO named class occupies and NO banked closure bars**: an injectivity-consuming, non-generic reduction — a proof that reads f's injective structure (or the code of the XOR-predictor) and extracts a single inverter at c·δ² with only fixed-polynomial size loss. HL18's "necessarily non-black-box" names the frame; TR11-016's escape-hatch (reductions guaranteed only for efficient D, [GSTS07/Ats06]) names the nearest existing relative; [Wic18] flags that even the injective case may FAIL. This class is **UNNAMED — empty in the literature as far as the searches reached** — a GAP (Fig 8 :39: searching and finding nothing proves nothing), not a registered technique and not a verdict of absence.

**Q3 — status per question (must-remain-true / possibly-true / excluded):**
- The sharp form is FALSE for general f — **must-remain-true** (Viola 2026, Theorem 1 verbatim; banked).
- Every averaging-based named proof re-pays the 1/p at fixed size — **must-remain-true within the named space** (GNW95's "we do not know how to remove this slackness"; Viola 2026: "all available proofs incur a similar loss"; TR11-016's size-loss lower bound for non-uniform reductions).
- A proof of the atom would be non-black-box — **must-remain-true in the refined form**: it cannot be a function-generic black-box reduction (GSV18); the refined residual is that an injectivity-specific black-box reduction is NOT literally barred by GSV18 and is named by nobody — the unnamed class of Q2.
- Injectivity blocks the known counterexamples — **must-remain-true** (DJMW/DreamXOR non-injective; banked at Run 1437) — **with the strain**: HL18's own words flag [Wic18] as evidence of injective-OWF repetition failure; [Wic18] NOT SEARCHED; the strain is recorded, not resolved.
- The atom is provable — **possibly-true** (nothing excludes it).
- The atom is refutable even injectively — **possibly-true** (nothing excludes it; [Wic18] points this way, unopened).
- Every named class re-enters a closure or fails to reach the atom — **possibly-true**, search-bounded (T-W5: not self-certifiable as absence).

**Q4 — name the reverser.** Three events would reverse this close: (i) an injective-OWF counterexample (some injective one-way f with f^{⊕2} correlation ≥ α₁^{1+o(1)} against small circuits) — kills the atom, R1 closes UNREACHABLE; (ii) a named injectivity-consuming reduction proving c·δ² at fixed polynomial size — registers the class, R1's mint prices; (iii) a circuit analogue of the discounted-score measure (a size measure for predictors that tensorizes) — makes T10 a live route with the atom as a target theorem. Any one of these re-opens the room.

**The one-sentence verdict:** the technique space for the injective sharp t=2 XOR partitions, under the searches run, into classes that re-enter the banked closures (averaging, Fourier, list-decoding, derandomized products, advised/adaptive reductions, obfuscation-hardcoding), classes that re-key the statement or its currency and so prove a different object (Rényi normalization, uniform-grade non-black-box amplification, family fortification, meta-complexity characterization, quantum repetition), one class excluded by the clause (magnification), and one genuine post-2024 mechanism with no named contact in this model (query-model measure-tensorization) — so the room closes **TECHNIQUE-RENAMED**, and R1 stays **OWED**, with the refined residual being the unnamed injectivity-consuming class and the unopened [Wic18] evidence.

---

## THE SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, and how far have you come?** Started: R1 named OWED at Run 1439 with the technique space unexplored ("what technique could remove the slack" unanswered). Now: the technique space is censused — 13 classes dispositioned per row with barrier contact and injectivity-purchase stated; the residual narrowed from "the whole technique space" to "one unnamed class plus one unopened source".
2. **What traction has been found?** Banked readings re-confirmed and extended: GSV18's bar covers the function-generic black-box class (through Shaltiel TR20-094; Rudich credited in Viola 2026); "all available proofs incur a similar loss of γ" (Viola 2026); a proved size-loss lower bound for non-uniform ADAPTIVE reductions (TR11-016); the post-2024 XOR improvement is a currency re-key (Watanabe-Yasunaga TCC 2024, with the authors' own open-optimality note); HL18's own [Wic18] flag and its two object-changing avenues; the query-model measure-tensorization mechanism exists but has no circuit analogue. No class registered as a contact — that is the traction: a dispositioned space.
3. **What is still open, and what would close it?** (a) The unnamed injectivity-consuming class — closed by exhibiting such a reduction (registers the class, prices the mint) or by a barrier theorem extending GSV18 to injective-specific reductions (closes the class permanently); currently neither exists. (b) [Wic18] — closed by opening it; a failure of parallel repetition for an injective OWF family would move the atom toward UNREACHABLE. (c) T10's import — closed by naming a size measure for predictors that tensorizes, or by pricing that no such measure composes with GSV18's bar.
4. **What did the aggregate surface?** Unbundled, one per line: (a) the named-class re-entry fact; (b) the unnamed-class gap; (c) the [Wic18] unopened evidence; (d) the currency-split discipline (correlation atom vs Rényi isomer, never merged); (e) object-change vs proof (fortification is a construction, never a proof of the atom); (f) the query-model measure mechanism as the one direction of motion in the direct-product space.
5. **What is each one's status?** (a) possibly-true, search-bounded; (b) possibly-true (a genuine gap — nothing excludes the class, nothing confirms it); (c) unresolved evidence, NOT SEARCHED; (d) must-remain-true (Fig 12 :125-130); (e) must-remain-true as typed (a construction is not a proof); (f) possibly-true, model-bound.
6. **Which of them is a room?** Two, neither run here: **the injectivity-consuming-reduction room** (Q3a's both horns — exhibit or barrier; this is R1's own refined form, not a new atom) and **the [Wic18] check** (small; one fetch). The T10 import is a third candidate but its honest first step is the measure question, which is a different instrument family — name it, do not open it this beat.

---

## THE FIVE NAMED FAILURES CHECK

1. **Rooms that rename a closure** — the closure searched is named (the proof-technique space for amplification), the atom hoped for is named (the injective sharp t=2 XOR). The room is a FIRST pass on this closure: Run 1499 censused techniques for the four-barrier coordinate of the universal-proof slot; Runs 1437-1439 pruned the FORMS; this room censuses the TECHNIQUES. Not a rename, not a second pass.
2. **The anchor read too narrowly** — the anchor is a proof; all claims are document-grade and cited with author/venue/year; no formal claim is made and no citation is asked to carry a formal term.
3. **Inert vocabulary** — every figure line used decides a step: Fig 6 :21-23 types the closure coordinate of each class; Fig 13 :47 fixes the general-case wall as proved; Fig 12 :125-130 types the currency re-keyings; Fig 9 :19/Fig 14 :152 scope the close to the named space. Deleting any of these changes a verdict row.
4. **Pricing that is descriptive** — per class, the barrier contact is named and the injectivity-purchase is stated (the table). Where a contact is unpriced, it is WRITTEN as unpriced: T10's circuit-measure mint is named as the missing object, not priced; the size-loss budget of a hypothetical non-generic reduction is unpriced (no mechanism to price); the [Wic18] content is unpriced (unopened). The two currencies are never summed.
5. **Repetition as traction** — no other room ran this closure; the parent loops did not census techniques (they pruned forms); the aggregate's new faces (the unnamed class, the [Wic18] flag, the T10 mechanism) are not re-derivations of banked gaps but refinements of the residual the banked gaps define.

---

## THE NEXT PIECE

The **injectivity-consuming-reduction question**, in its two horns, plus the [Wic18] fetch:

1. **Name the class or bar it.** Either exhibit a reduction that consumes injectivity (or the predictor's code) and extracts a single inverter at c·δ² with fixed-polynomial size loss — the nearest existing relative is TR11-016's efficient-D-only escape ([GSTS07/Ats06]), which is guaranteed only for efficient D and has never been developed toward the XOR atom — or prove a barrier extending GSV18's bar to injective-specific reductions, which would close R1's technique route permanently and bank a named negative.
2. **Open [Wic18]** (one fetch; a second reference-hunt pass if the first fails). Its content decides whether the injective case carries failure-evidence beyond the known non-injective counterexamples.
3. Not run this beat: the T10 import (the circuit size-measure question), named as a separate instrument family.

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
