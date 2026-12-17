# ROOM Z — the crypto-grade bar-extension: the LTW05 Theorem-1 proof body and the TR20-094 bridge body

Document-only WATSON loop. One room, one artifact. No builds; no Lean; no record append; no commit; no other writer's file touched. No P=NP or P!=NP claim is made or implied. No lower bound against any circuit class is attempted or banked (the route-ceiling clause): the only lower bounds quoted are lower bounds on CLASSES OF REDUCTIONS (LTW05's q/ℓ bounds on black-box amplification pairs; the hitter lower bounds of Theorem 3; TR20-094's query/majority bounds on XOR-lemma reductions) and, where TR20-094 cites circuit-class facts (Razborov's bound), they are quoted ONLY as that paper's own stated context, never banked as this corridor's. Two grades (formal / protocol) never merged; every conditional premise stays formally open; the kernel is the arbiter.

STUCK AT (printed before the pass, per the method): the step is THE CRYPTO-GRADE VERDICT ITSELF — the reason: Room Y banked the GSV18 template injectivity-BLIND at the XOR object and named two unread proof bodies as the only remaining body-level evidence on the bar-extension question; until they are read, "extends" and "blocked-at-crypto-grade" are both readings of nothing.

---

## SEAT HEADER, verbatim from `papers/room_registrations.md` (ROOM Z)

```
DECIDES: if the bar-extension reaches the CRYPTO grade - the LTW05 Theorem-1 proof body [the
only banked lower bound whose bad-instance class is ALREADY INJECTIVE: permutations] read for
whether its technique extends to injective OWF amplification beyond permutations, plus the
TR20-094 bridge-body read [Shaltiel's strengthened-XOR survey] - then register whether the bar
EXTENDS at the crypto grade or is BLOCKED there with the mechanism named; if the full texts are
unreachable -> mark NOT SEARCHED, keep the room open. A = B -> do not run it.
HOURS: one document pass; web reads marked NOT SEARCHED on failure.
PRIOR CASE: Run 1533 (Room Y: the GSV18 template injectivity-BLIND; the crypto-grade extension
named), Run 1530 (Room W), Run 1436 (LTW05 Thm 1: the permutation amplification nearly optimal
black-box).
ANALOGUE: the crypto-grade extension is the bar crossing into the family the atom lives in
(actors / currency / anchor = the proof bodies / the techniques / the injective families).
LIMIT: a permutation-only result does not cover injective OWFs; state which family each opened
theorem covers.
```

---

## QUESTION

Both Room Y's named next pieces, run as one pass: **(Q-LTW) does the TECHNIQUE of the LTW05 Theorem-1 proof body — the hitter extraction, the random-permutation bad instance, the agreement-to-inversion transfer — extend to injective OWF amplification beyond permutations?** and **(Q-TR) does the TR20-094 bridge body's own construction/class decide the same question for the strengthened-XOR framework?** Per the DECIDES clause: if the techniques EXTEND to injective OWFs at the crypto grade → register the extension and price it; if BLOCKED there with the mechanism named → close as BLOCKED-AT-CRYPTO-GRADE, keep R1 OWED.

The atom (inherited, never re-derived): for injective one-way f, the sharp t=2 XOR α₂ ≤ α₁² at fixed polynomial size / the two-instance inequality at c·δ² in the exponential regime (Runs 1437–1439; Run 1439 wrote the class as "INJECTIVE ONE-WAY f [permutations]"; this pass holds the two family readings apart — see the typed row T-0).

Both full texts were obtained and extracted this pass (fetch log in WORLD); nothing below is cited unread.

---

## DOMAIN CENSUS

**R: the residual.** The gap between {the two proof bodies' mechanisms, each step typed by the object it consumes and the family its quantifier ranges over} and {a step at which the corridor's injective family — one-way maps that are injective but not necessarily bijective — could enter, in either direction (the bar extending, or a mechanism blocking it)}.

- **arity 5**: (the proof-body step; the oracle family the step's quantifier covers; the object the step consumes; the currency the step's conclusion is stated in {reduction efficiency (q, ℓ) at inversion security | query count / majority gate at prediction security}; whether the strictly-injective family is expressible at that step).
- **symmetry**: the census is a **partition by opened body AND by object-typed currency**, not by paper. The three "amplification" objects are isomers (Fig 12 :117) and are never merged: (i) the LTW05 inversion-amplification object ((F,R) pairs, ε-secure functions from (1−δ)-secure oracles); (ii) the GSV18/TR20-094 XOR-amplification object (Boolean predicates, predictor advantage); (iii) the corridor's optimal-product/sharp-XOR atom (batch inversion and correlation at fixed size). A finding about (i) never silently transfers to (ii) or (iii).
- **scale**: one reading per (step, body, object). Never averaged (Fig 1 :19, :42). Denominators stated in WORLD.

**Typed row T-0 — the two readings of the corridor's "injective one-way" family, held side by side, never averaged:**

| reading | family | consequence for the bar-extension |
|---|---|---|
| T-0a length-preserving | f : {0,1}^n → {0,1}^n injective | on a finite set, injective = surjective = a permutation (arithmetic); the atom's class IS the permutation class; LTW05's framework and the GIL+90 construction apply directly; the atom's open content is then exactly the optimal-product/sharp-XOR leg (Runs 1436–1439, as banked) |
| T-0b length-expanding | f : {0,1}^n → {0,1}^{m(n)}, m(n) = n + c(n), c ≥ 1 (the HL18/[Wic18] injective-OWF setting) | permutations are NOT in the quantifier range; the LTW05 quantifier is vacuous for such constructions and the bar must be re-derived — this is the grade the extension question actually lives at |

The banked record uses both readings (Run 1439 bracketed them; Room W's [Wic18] cell is about T-0b). Every row below states which reading it is decided under.

**Domains by actors / currency / anchor:**

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the LTW05 body (Thm 1/2, Lem 1–5, Thm 5) | the construction F, the reduction R, the bad instance π_H, the hitter G^id, the brute-force sampler A, the reference oracle id | q (oracle queries), ℓ (input length) of the (F,R) pair, at inversion security (ε vs 1−δ) | the body (16 pages, read this pass) |
| D2 the TR20-094 body (Thm 1.9, Lem 2.4/2.11/2.13, §6) | the oracle circuit Red(·)(x,α), the Boolean f, the ℓ-wise-independent noise oracles, the class 𝒟 of efficient D's | query count q, the majority-gate requirement, at prediction security (1/2+ε vs 1−δ) | the body (21 pages, read this pass) |
| D3 the atom R1 | the injective one-way map, its hard-core predicate, the batch/predictor | correlation advantage α at fixed polynomial size | the ground, which does not update |
| D4 the verdict | EXTENDS / BLOCKED-AT-CRYPTO-GRADE, per object | — | the ground |

Dependency order: read bodies → type steps per family quantifier → check the strictly-injective grade per step → verdict per object → reconcile with Room Y's close (the banked duty). **Partition, not union.**

---

## TETHER (primary, verbatim, quoted BEFORE concluding, per domain)

### T-Z1 — the bodies are the only deciding reading; the statement-level readings were taken above the break

Fig 3 :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing."

READING: governs the pass's method, as Fig 3 governed Room Y's (T-Y1 there). Run 1436 quoted Theorem 1 at statement level from the same document; Room W quoted it again at statement level; neither read the construction. This pass takes both readings below the break. Strain test: Fig 3 governs chain links; applied here as the abstract/body discipline the registration's HOURS impose. Supported.

### T-Z2 — the three amplification objects are isomers: same name, different bond, different substance

Fig 12 :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

READING: governs the census's central typing. "Hardness amplification" names three objects in this corridor's sources: LTW05's inversion-amplification ((F,R) efficiency), GSV18/TR20-094's XOR-amplification (predictor advantage), and the corridor's optimal-product atom. Each body's verdict is typed against its own object and checked for whether the other objects could even appear in its framework. Run 1436 already held two of them apart ("single-instance security vs optimal product — two readings of 'amplification', different objects"); this pass extends the split to the third. Strain test: Fig 12 :117 is the isomer definition; applied per object. Supported.

### T-Z3 — the two currencies do not add: a bar in (q, ℓ) is not a proof in α

Fig 12 :125-130 "A composition costs in two currencies, and they do not add." — "Bits price the description. Actions price finding out whether it holds." — "Summing them into one figure is the error this names, not the fix for it."

READING: governs D3/D4's scope. LTW05's lower bound and TR20-094's limitation are stated in REDUCTION-EFFICIENCY currencies (q, ℓ; q, majority); the atom R1 is a statement in the CORRELATION currency at fixed size. An extension of a bar (a lower bound on reductions) is a different object from a proof of amplification (an upper bound on adversaries); extending the former neither proves nor refutes the latter. No row below sums them. Strain test: Fig 12 :125-130 governs two-currency bookkeeping; applied to bar-vs-proof. Supported.

### T-Z4 — per step, per family quantifier; never aggregated

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

READING: governs the verdict's form, as Fig 1 governed Room Y's (T-Y3). "The technique extends" is not one global fact; it is a claim per step, each step checked against the family its quantifier covers (the registration's LIMIT). The step tables below answer per step. Strain test: Fig 1 governs per-slot bookkeeping; applied to proof steps and quantifiers. Supported.

### T-Z5 — the extension question is a wall-move question; the mechanism must live in the steps (framing only)

Fig 6 :21-23 "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: frames D4 exactly as Fig 6 framed Room Y's D3 (T-Y4): extending the bar to the injective family would move a wall; the move is decided by the bodies' steps, not by this framing line. Recorded as framing, never as a deciding row. Supported.

### T-Z6 — the close is scoped to what the texts decide; the transplanted route is not a theorem

Fig 8 :39 "So a search that finds nothing is never a proof of absence."

Fig 8 :40-43 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

READING: governs D4's scope, as Fig 8 governed Room Y's (T-Y5). The strictly-expanding-grade transplant found below is a TYPED MECHANISM ROUTE gated on one unwritten lemma — a route, not a theorem; the close states exactly that. Strain test: Fig 8 :39-43 governs absence claims and scope; the close is a technique-scope verdict. Supported.

### T-Z7 — the body readings and the banked statement-level readings are ONE witness

Fig 2 :18-21 "one evidence pool" — "they never talk, and still agree" — "so the agreement is the pool talking, not two frames confirming each other"

READING: governs how this pass's body readings relate to Run 1436's and Room W's statement-level banked readings of the same documents. Where the body refines the statement (it does, materially — see Verdict), the refinement supersedes in detail; where they agree (the q, ℓ bar's content), the agreement is one witness, not confirmation. Strain test: Fig 2 governs shared-evidence-pool agreement. Supported.

**Tether status.** The reading — "the bodies are the only deciding reading (T-Z1); the three amplification objects are isomers, never merged (T-Z2); a bar in (q, ℓ) and a proof in α are two currencies (T-Z3); the verdict is per step per family quantifier (T-Z4); the wall-move framing (T-Z5, framing only); the transplant is a route, not a theorem (T-Z6); body and statement-level readings are one pool (T-Z7)" — is triangulated across Fig 1, 2, 3, 6, 8, 12 (low overlap). Two strains recorded: (i) Fig 12 :65-69 (the identity-bond reading of permutations, banked at Run 1436) governs the PRIMITIVE's structure, not a TECHNIQUE's family coverage — considered for the row "the permutation bad instance is the injective case" and REJECTED as deciding it (the row is decided by the body's Lemma 1/2, quoted); (ii) Fig 13 :47 was NOT re-used — banked at Run 1439 for the general-case wall; the general non-injective case is not this pass's object. No row was decided by a strained line.

---

## WORLD (sources actually opened in this pass; every quote with author, venue, year; failures marked NOT SEARCHED, never ABSENT)

### 1. Henry Lin, Luca Trevisan, Hoeteck Wee, *On Hardness Amplification of One-Way Functions*, TCC 2005. **Opened: THE FULL PROOF BODY — the pass's primary object.**

Fetch log: shell download of `https://www.di.ens.fr/~wee/pubs/lower-amp-tcc05.pdf` succeeded on the first attempt (228,725 bytes; 16 pages; text-extracted locally). The same URL was the source Run 1436 read at statement level — one document, now read at body level (one evidence pool, T-Z7).

**The theorem and its quantifier (the family the bar covers), verbatim:**

- Theorem 1 (extraction lines 167-170): "Let F (·) be a fully black-box construction of ϵ(n)-secure functions from (1 − δ(n))-secure permutations, let ℓ be the input length of F (), n the length of inputs of the oracle function, and q be the number of oracle queries. Then q ≥ Ω( 1/δ log 1/ϵ ) and ℓ ≥ n − O(log q) + Ω(log 1/ϵ )."
- Definition 1 (lines 286-298): "...for every permutation f : {0, 1}^n → {0, 1}^n, F f is a function mapping ℓ(n) bits into ℓ(n) bits, and for every function A : {0, 1}^ℓ(n) → {0, 1}^ℓ(n), if Pr_z∼Uℓ(n) [A(F f (z)) = z′ : F f (z′) = F f (z)] ≥ ϵ(n) then Pr_x∼Un [RA,f (f (x)) = x] ≥ 1 − δ(n)." — **the oracle class is PERMUTATIONS; the reduction's guarantee is invoked only at permutation oracles.**
- Scope note (lines 175-178): "It should be noted that our result applies even to constructions that require the oracle to be a permutation and that do not guarantee the new function to be a permutation. In particular, it applies as a special case to constructions that map permutations into permutation and functions into functions." — **the ORACLE family is permutations; the OUTPUT family is free.**

**The construction's actual steps (Theorem 1's proof, via Lemma 3; each step typed):**

- S1 — the hitter extraction, Lemma 3 (lines 392-394): "Let (F, R) be a fully black-box construction of ϵ-secure functions f from (1 − δ)-secure permutations. Then, G^id : {0, 1}^ℓ → ({0, 1}^n)^q is a (polynomial time computable) (2δ, √ϵ)-hitter." The extraction uses ONLY: F is a polynomial-time-computable oracle procedure, and the reference oracle id (the identity permutation) is in the oracle class.
- S2 — the bad instance, Lemma 2 (lines 372-380): π_H is "the identity on {0, 1}^n − H" and "a random permutation on H" (H of density 2δ), hard for all oracle machines of bounded description/query/coin/non-uniformity budget — proved BY COUNTING + UNION BOUND over the set Π_H of such permutations (Lemma 1's proof, lines 357-369, is written over Π_H explicitly). **A random-PERMUTATION hardness fact.**
- S3 — the agreement step (lines 432-434): "for each z ∈ {0, 1}^ℓ such that G^id_i(z) /∈ H for all i = 1, 2, . . . , q, it must be the case that F^πH (z) = F^id(z), and, in particular, we have that F^id and F^πH have agreement at least √ϵ." Structure-blind: no property of F beyond computability; no injectivity of F consumed.
- S4 — the agreement-to-inversion transfer, Lemma 4 (lines 399-405): "Let f, g : {0, 1}^n → {0, 1}^n be functions with agreement ϵ, and let A() be a probabilistic procedure such that, for every y ∈ {0, 1}^n, A(y) outputs ⊥ if f^(−1)(y) = ∅, and the output of A(y) is uniform over f^(−1)(y) otherwise. Then, the probability that A(g(x)) ∈ g^(−1)(g(x)) is at least ϵ2 ... **Furthermore, if f, g are permutations with agreement ϵ and if A is such that A(f (x)) = x for every x, then A inverts g on at least an ϵ fraction of inputs.**" — TWO clauses: the general clause (any functions, uniform-preimage sampling, pays ε² via Cauchy-Schwarz over the preimage masses σ_s, τ_s) and the permutation clause (exact inverter, pays ε).
- S4-typed finding: **Lemma 3's own proof uses the GENERAL clause, not the permutation clause** (lines 434-435: "From Lemma 4 we have that A inverts F^πH with probability at least ϵ" — agreement √ε, general clause (√ε)² = ε). The quadratic loss is ALREADY PRICED INTO the (2δ, √ϵ)-hitter parameters. The intro's parenthetical (lines 219-220): "(We would not lose this quadratic factor if we insisted that F^id and F^π be permutations.)" — the permutation clause was AVAILABLE and NOT NEEDED for the lower bound as proved. The brute-force sampler A (lines 428-431) enumerates {0,1}^ℓ and samples a preimage uniformly — it requires NOTHING of F's injectivity.
- S5 — the contradiction (lines 435-440): R^{A,π_H} inverts π_H on a 1−δ fraction — contradicting Lemma 2. **This step consumes injectivity exactly ONCE: π_H must be admissible in the oracle class the construction's correctness hypothesis ranges over** (Definition 1's "for every permutation f").

**The positive face, Theorem 5 (the reverse connection; lines 475-502):** stated "for every function (resp permutation) f : {0, 1}^n → {0, 1}^n" — BOTH variants in the text. Three properties: (1) "(consistent) for any z, z′ ... F f (z′) = F f (z), we have f (G^f_i (z′)) = f (G^f_i (z)) for all i" — with the body's own note (line 500-501): "Note that the 'consistent' property is trivially satisfied if F^f is injective." (2) "(restrictable) ... outputs a random sample from the distribution {F^f (Uℓ) | f (G^f_i (Uℓ)) = y}" — the samplers given (direct product, lines 561-565; GIL+90, lines 566-585) plant y into the OUTPUT f-values and compute only FORWARD applications of the oracle; neither sampler needs f^(−1). (3) "(hitting) G^f is a (δ/2, ϵ/2)-hitter" — the direct-product instance's G is the identity query function (any f); the GIL+90 instance's hitting is stated via (lines 575-576): "Since π is a permutation, applying π does not affect the mixing properties of the random walk" — **the one place the positive construction's text leans on bijectivity.**

**Theorem 2** (weakly black-box; lines 232-247): FROM permutations TO permutations; and the conclusion (lines 597-604) states the functions-version would follow "along the lines of the proof of Lemma 3, using a result of Impagliazzo and Luby [IL89] ... assuming that one-way functions do not exist", concluding "one-way functions exist unconditionally" — **a CONDITIONAL strengthening, deferred to a full version, not proved in this text.**

**Family coverage per opened theorem (the registration's LIMIT, discharged):** Thm 1 — FROM permutations, output functions. Thm 2 — FROM permutations, output permutations. Thm 5 — FROM all functions (direct-product instance) and FROM permutations (GIL+90 instance). Lem 1/2 — random permutation on a dense set. Lem 4 — arbitrary functions (ε²) and permutations (ε). **No theorem in the body covers, or quantifies over, the strictly length-expanding injective family (T-0b); the word "injective" appears in the body only about the CONSTRUCTION's output (lines 501, 580 — F^f injective ⇒ consistent), never about the oracle family.**

### 2. Ronen Shaltiel, *Is it possible to improve Yao's XOR lemma using reductions that exploit the efficiency of their oracle?*, ECCC TR20-094, June 18, 2020. **Opened: THE FULL BRIDGE BODY — the pass's second primary object.**

Fetch log: shell download of `https://eccc.weizmann.ac.il/report/2020/094/download/` succeeded on the first attempt (664,929 bytes; 21 pages; text-extracted locally). (The corridor's banked Run-1439 bridge quotes this paper through its abstract's sentence, quoted here at lines 12-15: "Recently, Grinberg, Shaltiel and Viola (FOCS 2018) ... showed that these limitations cannot be circumvented by black-box reductions.")

**The paper's own new content (the body, not the abstract):** the limitations of GSV18 EXTENDED TO CLASS REDUCTIONS — Definition 1.8 (lines 140-145): identical to the black-box definition "with the single exception ... that we only require the reduction to succeed when given oracle access to a function D from the class 𝒟." Abstract, verbatim (lines 21-24): "In this paper we extend the previous limitations of Grinberg, Shaltiel and Viola to class reductions, giving evidence that class reductions cannot yield the desired improvements in Yao's XOR lemma. To the best of our knowledge, this is the first limitation on reductions for hardness amplification that applies to class reductions."

- Theorem 1.9 (lines 178-190): for any (1/2+ϵ)→(1−δ) class-𝒟 reduction Red of size r with q queries, 𝒟 containing circuits of size p(r) and depth d₀ over {AND,OR,NOT,PARITY}: "q = Ω( log(1/δ)/ϵ² )" and Red "requires majority": the majority function over Ω(1/ϵ) bits is computable by a circuit of size poly(r), depth O(d) over Red's gate set.
- The technique (§2): the i.i.d.-noise oracle of GSV18 replaced by an EFFICIENT one — Lemma 2.4 (lines 345-348): a function f hard for size r^{c₂} circuits yet computable by a DNF of size r^{c₁c₂}, living on m = O(log r) of the k input bits; Theorem 2.8 [GV04]: ℓ-wise independent noise with bias p by small constant-depth circuits; and Lemma 2.11 (lines 417-421), **a MORE GENERAL FIXED SET LEMMA**: "for every η > 0, there exists a set B ⊆ [N] of size b ≤ O(a·q/η), and v ∈ {0, 1}^B in the support of Z_B, such that for R′ = (R|R_B = v) and Z′ = (Z|Z_B = v) ... every q-query decision tree P, P (R′) and P (Z′) are η-close" — holding for ARBITRARY distributions R with an event A of mass ≥ 2^{−a}, where the body's footnote 9 (lines 444-447) states why GSV18's original fixed-set lemma needed "distributions R where Z = (R|R∈A) has very high entropy, which isn't the case for our choice of oracle."
- Scope extensions stated (lines 224-249): to any f′ = Con_f with Con an efficient (poly(r), constant-depth) oracle circuit (Remark 2.6: "Corollary 2.5 is the only place in the proof where we use specific properties of f⊕t"); and to δ = 2^{−2k} (worst-case-to-average-case amplification) for "hardness amplification by a linear map" f′ = f·A with A sufficiently explicit.
- **The paper's own named gap, Section 7, verbatim (lines 689-698):** "Yao's XOR lemma states that for every function f ... It makes sense to focus on some specific choice for a somewhat hard function f and prove and improved result for this specific function. If we prove such an assertion by reduction, we can allow the reduction to be tailored to the specific function f, and do no need to require that the reduction performs on any function f, but only on the chosen one. This type of reductions was termed 'function specific' by Artemenko and Shaltiel [AS14], who proved limitations on nonuniform black-box functions specific reductions. **It is interesting to understand whether function specific class reductions can circumvent the limitations proven in this paper. We remark that our proof technique indeed relies on the fact that the reduction is not function specific, and must work for any function f. This allows us to choose f with specific properties that are useful for our argument.**"
- **Family coverage:** Def 1.6/1.8 quantify over f : {0,1}^k → {0,1} — BOOLEAN PREDICATES; the reduction's only oracle is D : {0,1}^{tk} → {0,1}; hardness under U_k. **Negative datum (grep over the full body): "one-way" and "permutation" occur ONLY in citation titles ([AGGM06], [IR89]); the string "injective" occurs NOWHERE in the body.** The crypto family is absent from the paper — the three Room-Y-absent coordinates persist at body level, verbatim.

### 3. Banked state read at the parent loops, cited for state, never re-derived this pass

- Room Y (Run 1533): the GSV18 template injectivity-blind (Boolean predicates, D-only oracle, uniform distribution); the sampler-aware bad-instance construction named as the unwritten theorem; the LTW05 body + TR20-094 body named as THIS pass.
- Room W (Run 1530): thirteen technique classes dispositioned; TR11-016 (Artemenko-Shaltiel) = the BLACK-BOX function-specific limitation (banked); the unnamed empty class = injectivity-consuming non-generic reductions.
- Room X (Run 1532): both horns; the CMS fine-grained family the strongest find; [Wic18] discharged at Run 1531 (an unpublished personal communication — the injective-parallel-repetition caution rests on the weakest citation class).
- Runs 1436-1439: LTW05 Thm 1 at statement level (the same document — one evidence pool, T-Z7); the two-instance inequality; the sharp XOR; the 1/p pruning; Viola 2026 (TR26-033) refutes the dream XOR in general.

### NOT SEARCHED (failures marked, never ABSENT)

- **DJMW 2012's full body** — carried unread since Run 1436 (Cloudflare challenge); cited from its abstract only. NOT SEARCHED this pass.
- **HL18's full body** — abstract only since Run 1436. NOT SEARCHED this pass.
- **A post-2020 literature check on function-specific CLASS reductions** (whether anyone has since taken up TR20-094's own Section-7 open problem) — NOT SEARCHED this pass; the Section-7 gap is quoted as the paper's own statement of its scope, possibly-true-superseded if later work covers it.
- **Goldreich TR97-020 and Radhakrishnan-Ta-Shma FOCS 1997** — the sources of Theorem 3's hitter lower bounds; quoted from LTW05's own statement of Theorem 3 (lines 336-339), not opened. NOT SEARCHED.
- **[Gol01] Sec 2.6** — the GIL+90 exposition source. NOT SEARCHED.
- **Shaltiel-Viola SV10 SICOMP 2010** — the zoom-lemma source, quoted from TR20-094's own statement of Lemmas 5.1/5.2. NOT SEARCHED.

**Denominators.** Sources opened this pass: 2 full bodies (LTW05, 16 pages; TR20-094, 21 pages) plus 5 banked parent-loop readings cited for state. Fetch attempts on the primaries: 2 shell downloads, both succeeded first try (no alternate mirrors needed). Every "only N" below carries these denominators.

---

## VERDICT (per object, never averaged)

### The step tables — the LTW05 technique typed against the injective family

| step (LTW05) | object consumed | family the quantifier covers | does the step consume bijectivity of the ORACLE? | at T-0a (length-preserving: injective = permutation) | at T-0b (strictly length-expanding) |
|---|---|---|---|---|---|
| S1 hitter extraction (Lem 3) | F's computability; the reference oracle id | permutations (id ∈ class) | NO — only "id is in the oracle class" | runs verbatim | needs a substitute reference oracle IN the class (e.g. the padded identity g₀(x) = x∥0^c — efficiently invertible, injective, in the class); a substitution, not an obstruction |
| S2 bad instance (Lem 1/2) | the set Π_H of permutations on H | permutations | YES — π_H is a permutation; the hardness lemma is a random-PERMUTATION fact | runs verbatim (permutations are in no injective class's complement — permutations ARE the T-0a class) | π_H is NOT admissible; substitute the bad instance g_H (padded identity outside H, a random INJECTION on H — admissible in the class); the hardness LEMMA for random injections is NOT in the text — the one load-bearing OWED piece |
| S3 agreement (queries miss H ⇒ F^{g_H} = F^{g₀} on √ε) | F's computability | any | NO — structure-blind | verbatim | verbatim (with the substituted pair) |
| S4 Lemma 4 transfer | the agreement √ε; A's uniform-preimage sampling | arbitrary functions (general clause) / permutations (furthermore clause) | NO for the clause actually used — the proof uses the GENERAL clause; the ε² is already priced into (2δ, √ϵ) | verbatim | verbatim — the general clause needs no injectivity of anything |
| S5 the contradiction | the reduction's correctness hypothesis AT the bad instance | permutations (Def 1's "for every permutation f") | YES — R must be guaranteed at π_H | verbatim | needs the construction's hypothesis to cover g_H — i.e. the correctness hypothesis quantifies over the injective class, which it does by the atom's own statement |
| S6 the quantifier route | Definition 1's hypothesis | permutations | — | **Theorem 1 applies VERBATIM: any fully-black-box construction of ε-secure functions from (1−δ)-secure injective functions whose hypothesis covers the length-preserving subfamily satisfies Definition 1 (permutations are injective), so q ≥ Ω(1/δ log 1/ϵ), ℓ ≥ n − O(log q) + Ω(log 1/ϵ) hold — no new proof at all** | vacuous (permutations are not instances); the bar must be re-derived via the S1/S2 substitutions |

### Per-object verdicts

**V1 — the LTW05 Theorem-1 technique (the bar), object: inversion-amplification. VERDICT: EXTENDS AT THE CRYPTO GRADE — registered and priced.** Two grades of extension, never averaged: (i) **at T-0a the extension is VERBATIM** — by quantifier monotonicity (the injective class contains the permutation class), Definition 1 is satisfied by any construction-from-injective-functions that covers permutations, and the body's proof runs unchanged: the bad instance π_H is admissible, the hitter extraction and Lemma 4's general clause consume no bijectivity, Lemma 2's hardness holds as proved. The banked Run-1436 row ("permutations nearly optimal black-box") thus extends to constructions from the inclusive injective class: the weak→strong inversion-amplification efficiency bar is FAMILY-ROBUST across injective ⊇ permutation. (ii) **at T-0b the transplant is EXHIBITED STEP-TYPED and gated on exactly ONE named unwritten lemma** — the random-injection hardness lemma (the Lemma-2 analogue for a random injection on a dense set, which the counting/union-bound proof of Lemma 1 does not cover as written): with it, the same (2δ, √ϵ)-hitter extraction goes through at the strictly-expanding grade with the two named substitutions (reference oracle: id → padded identity; bad instance: π_H → g_H). The extension is a BAR row (a lower bound on reductions — the route-ceiling clause respected; never a circuit lower bound), and it is the bar-extension Room Y could not obtain from GSV18 — obtained here at the inversion-amplification object.

**V2 — the TR20-094 bridge body, object: XOR-amplification. VERDICT: the banked bridge is CONFIRMED at body level AND NARROWED — the corridor's atom's proof-class is the paper's own named open class.** Read step by step: the paper's contribution is the class-reduction extension (Theorem 1.9) — a genuine strengthening ALONG THE EFFICIENCY AXIS (the bad oracle made efficient: DNF-hard f on O(log r) bits + ℓ-wise-independent noise; the more general fixed set lemma, Lemma 2.11, replacing GSV18's high-entropy argument). It is NOT an extension along the FAMILY axis: the object class stays Boolean predicates (no injective f exists for k ≥ 2 — the Room-Y arithmetic), the reduction's oracle stays D only, the distribution stays uniform. **The reconciliation duty from Room Y's Q5 reverser (iii) is DISCHARGED:** TR20-094's class 𝒟 is a class of efficient D-ORACLES, not a family of one-way maps; its quantifier ranges over ALL Boolean f; nothing in it covers sampler-aware or injective-restricted reductions — Room Y's close STANDS, reconciled at body level. And the bridge's own scope is now PRECISE: the paper's Section 7 states, verbatim, that its "proof technique indeed relies on the fact that the reduction is not function specific, and must work for any function f" — so a reduction tailored to a restricted family (the corridor's injective one-way maps — the atom's proof) is EXPLICITLY OUTSIDE the proved limitation, named open BY THE PAPER ITSELF ("It is interesting to understand whether function specific class reductions can circumvent the limitations proven in this paper."). The banked Run-1439 bridge is confirmed in its own words and does NOT close R1's route.

**V3 — the atom R1, object: optimal-product / sharp-XOR at the correlation currency. VERDICT: UNTOUCHED BY BOTH BODIES; R1 stays OWED; the route stays OPEN.** Per T-Z3 the currencies do not add: the LTW05 extension (V1) is a construction-efficiency bar at inversion security — it cannot prove the sharp XOR (a predictor statement at fixed size), and the XOR-lemma reduction framework (GSV18/TR20-094) is a different object from the (F,R) inversion framework (T-Z2); TR20-094's limitation does not reach function-specific reductions (V2). The route's surviving home — the unnamed empty class of injectivity-consuming, non-generic, function-specific reductions (Room W/X) — is now TRIPLE-corroborated as unnamed-and-uncovered: GSV18's template is blind to it (Room Y, body level), TR20-094's own conclusion names the function-specific class as open (body level, quoted), and LTW05's mechanism transplants but gates on the random-injection lemma (this pass). The sampler-aware bad-instance construction (Room Y's unwritten theorem) is unchanged.

**Per-question status (must-remain-true / possibly-true / excluded):**

- Theorem 1 holds for its stated class (fully black-box, FROM permutations, q ≥ Ω(1/δ log 1/ϵ), ℓ ≥ n − O(log q) + Ω(log 1/ϵ)) — **must-remain-true** (read, quoted).
- Definition 1's hypothesis quantifies over permutations; permutations ⊆ injective functions; hence Theorem 1 applies verbatim to any fully-black-box construction whose hypothesis covers the inclusive injective class — **must-remain-true** (quantifier arithmetic; the T-0a extension row).
- Lemma 3's proof uses Lemma 4's GENERAL clause; the quadratic loss is priced into the (2δ, √ϵ)-hitter parameters; the permutation clause was available and not needed — **must-remain-true at this body's level** (lines 434-435, 219-220 quoted).
- The random-injection hardness lemma (Lemma 2's analogue at T-0b) is not proved in any opened text — **must-remain-true as a search-of-this-corpus fact; possibly-true as a claim about the literature** (NOT SEARCHED beyond the opened bodies).
- The strictly-expanding-grade transplant goes through given that lemma — **possibly-true** (a typed mechanism route, exhibited per step, never proved as a theorem here).
- Theorem 5's consistent and restrictable properties carry to injective oracles without bijectivity; the GIL+90 hitting property as stated leans on "since π is a permutation" — **must-remain-true** (read, quoted); whether an expander-walk hitter survives a strictly-injective oracle is **possibly-true, unpriced** (the direct-product instance needs nothing).
- TR20-094's limitation covers black-box and class reductions with the hypothesis over ALL Boolean f, and its technique requires non-function-specificity — **must-remain-true** (read, quoted).
- That no later work covers function-specific class reductions — **possibly-true** (NOT SEARCHED).
- The bar-extension closes R1's route — **excluded** (bar ≠ proof; T-Z3; V3).
- The permutation-only reading of the atom (T-0a) makes injective = permutation and the LTW05/GIL+90 machinery directly applicable to the weak→strong leg — **must-remain-true as arithmetic**, held side by side with T-0b, never averaged.

**The reverser, named.** Three events overturn or complete this close: (i) a PROOF of the random-injection hardness lemma (the Lemma-2 analogue for random injections on a dense set, at LTW05's own budget: bounded description, bounded queries, bounded coins/non-uniformity) — upgrades V1's T-0b row from possibly-true to a proved bar: the LTW05 bar extends to strictly-expanding injective OWFs, and the crypto-grade bar-extension COMPLETES at both readings; (ii) a function-specific class reduction for the XOR lemma at the atom's grade (TR20-094's own open problem) — this IS R1's proof shape; its existence would make the atom HELD and, via Goldreich-Levin then HL18, collapse the CRH rung (the banked Run 1439 reversal, unchanged); (iii) an injective DJMW/[Wic18]-style counterexample with α₂ ≥ α₁^{1+o(1)} — refutes the atom outright (the banked negative horn, unchanged).

**The one-sentence verdict:** both bodies read in full — the LTW05 Theorem-1 technique EXTENDS to injective OWF amplification at the crypto grade (verbatim at the length-preserving reading by quantifier monotonicity; at the strictly-expanding reading a step-typed transplant gated on exactly one named unwritten lemma, the random-injection hardness lemma), while the TR20-094 bridge body CONFIRMS the banked Run-1439 bridge and narrows it (its technique is explicitly non-function-specific, so the atom's proof-class is the paper's own named open class) — so the room closes **EXTENDED-AT-CRYPTO-GRADE** with the extension registered and priced as a BAR row at the inversion-amplification object, and R1 stays OWED: a bar in (q, ℓ) is not a proof in α, and no opened body reaches the correlation currency.

---

## THE SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, and how far have you come?** Started: Room Y's two named unread bodies (the crypto-grade verdict hanging on them). Now: both bodies read in full (16 + 21 pages, both first-try downloads); the check is ANSWERED — the LTW05 technique extends (registered: verbatim at T-0a, one-lemma-gated at T-0b); the TR20-094 bridge is confirmed at body level and narrowed (function-specific named open by the paper itself); Room Y's close stands reconciled.
2. **What traction has been found?** (a) the monotone quantifier extension — Theorem 1 verbatim covers constructions from the inclusive injective class, a NEW bar row the record did not hold; (b) the step-typed transplant at the strictly-expanding grade with exactly ONE named gap (random-injection hardness); (c) the quadratic-loss finding — LTW05's own machinery prices the ε² into its parameters and never uses the permutation clause for the lower bound: the quadratic locus the corridor's atom fights is corroborated at body level; (d) TR20-094's more-general fixed set lemma (Lemma 2.11) — the GSV18 machinery's efficient-oracle strengthening, the efficiency-axis move whose object class stays Boolean; (e) TR20-094's Section-7 statement that its technique "relies on the fact that the reduction is not function specific" — the paper's own words placing the atom's proof-class outside its limitation: the strongest corroboration yet that the unnamed empty class (Room W/X) is genuinely unnamed in the literature.
3. **What is still open, and what would close it?** (a) the random-injection hardness lemma — closed by one counting/union-bound argument (then the T-0b bar completes); (b) the function-specific class-reduction question (TR20-094's own open problem) — closed by constructing or limiting such reductions (the constructive side IS the atom's proof); (c) the sampler-aware bad-instance construction (Room Y's unwritten theorem) — unchanged; (d) the atom itself — unchanged, OWED.
4. **What did the aggregate surface?** Unbundled, one per line: (a) the monotone quantifier extension; (b) the one-lemma transplant; (c) the quadratic-loss-priced-in-parameters finding; (d) the class-reduction extension along the efficiency axis; (e) the more-general fixed set lemma; (f) the function-specific named open; (g) the two family readings of "injective one-way" held apart (T-0a/T-0b); (h) the isomer split of the three amplification objects now covering all three bodies.
5. **What is each one's status?** (a) must-remain-true (read, quoted); (b) possibly-true (typed route, gated); (c) must-remain-true at this body's level (quoted); (d) must-remain-true (Theorem 1.9 read); (e) must-remain-true (Lemma 2.11 read); (f) must-remain-true as the paper's own scope statement, possibly-true-superseded by later work (NOT SEARCHED); (g) must-remain-true as a typing; (h) must-remain-true as a typing (Fig 12 :117).
6. **Which of them is a room?** Two, named not run this beat: **the random-injection-hardness room** (3a: prove the Lemma-2 analogue for random injections on a dense set at LTW05's budget — a counting/union-bound argument, document-side first; if proved, the LTW05 bar extends to strictly-expanding injective OWFs and the crypto-grade bar-extension completes at both readings) and **the function-specific-class-reduction room** (3b: TR20-094's own open problem — whether a reduction tailored to one hard family beats the q/majority bars; the corridor's banked TR11-016 row is the BLACK-BOX function-specific limitation, so the class-reduction version is the uncovered one — and the constructive side of this room is exactly R1's proof). The sampler-aware bad-instance room stays carried (Room Y); the Hirahara-Shimizu FOCS 2022 read stays carried (Room X's list).

---

## THE FIVE NAMED FAILURES CHECK

1. **Rooms that rename a closure** — the closure searched is the two bodies Room Y itself named, run here for the first time at body level (Run 1436 held Theorem 1 at statement level; TR20-094 was held at quote level through Room W). Not a rename, not a second pass at the same altitude.
2. **The anchor read too narrowly** — both bodies read in full; the fetch log is stated (2 downloads, both first-try); every claim is quoted with the paper's internal label and the extraction line; the banked readings (Run 1436, Rooms W/X/Y) are marked cited-for-state, never re-derived or silently extended; the two family readings T-0a/T-0b are held side by side and neither is silently chosen.
3. **Inert vocabulary** — every figure line used decides a row: Fig 3 :22-23 fixes the body-level discipline that produced the pass; Fig 12 :117 types the three-isomer split the verdict's whole form turns on; Fig 1 :19/:22 fixes the per-step-per-quantifier form; Fig 12 :125-130 fixes the bar/proof currency split that keeps R1 open; Fig 8 :39-43 scopes the close; Fig 6 :21-23 is recorded as framing only, not a deciding line. Two candidate lines strain-tested and REJECTED, recorded as unused (Fig 12 :65-69; Fig 13 :47). Deleting any used line changes a verdict row.
4. **Pricing that is descriptive** — the extension is registered AS what it is: a bar row at the inversion-amplification object (a lower bound on reductions; the route-ceiling clause respected — no circuit lower bound attempted or banked, and TR20-094's cited circuit-class facts quoted only as its own context), with the strictly-expanding grade priced as gated on one named lemma; no theorem is claimed that nobody proved; the atom is untouched and its OWED status is stated, not repriced.
5. **Repetition as traction** — no other room ran these two bodies; the new faces (the monotone extension, the one-lemma transplant, the quadratic-priced-in-parameters finding, the Lemma 2.11 generalization, the function-specific named open, the T-0a/T-0b split) are not re-derivations of banked gaps; the Run 1436 statement-level reading is one evidence pool with this body reading (T-Z7), refined not duplicated; the [Wic18] cell is cross-referenced as discharged (Run 1531), not replayed.

---

## THE NEXT PIECE

1. **The random-injection-hardness room**: one document pass (then, only if the lane's build discipline allows, a kernel-side counting check) on the Lemma-2 analogue: for H ⊆ {0,1}^n of density 2δ, a random INJECTION H → {0,1}^{n+c} (padded identity outside H) is hard for oracle machines of bounded description, queries, coins and non-uniformity — the exact budget of LTW05's Lemma 1/2. If it holds, the LTW05 bar extends to strictly-expanding injective OWFs and the crypto-grade bar-extension COMPLETES at both readings of the family (register the completed bar; it remains a bar row, never a circuit lower bound). If it fails (a query machine inverting a random injection on many points), the T-0b extension is BLOCKED there with the mechanism named.
2. **The function-specific-class-reduction room**: TR20-094's own open problem, read against the corridor's banked TR11-016 row (the black-box function-specific limitation) — whether a class reduction tailored to one hard family (the atom's proof shape) beats the q = Ω(log(1/δ)/ϵ²) and majority bars. The constructive side of this room IS R1's proof; the limiting side would extend the corridor's banked bars to the last uncovered reduction class.
3. Carried, not run this beat: the sampler-aware bad-instance construction (Room Y's unwritten theorem — the permanent-closure horn for Horn B, unchanged by this pass); the Hirahara-Shimizu FOCS 2022 read (Room X's list); DJMW 2012 and HL18 full bodies (NOT SEARCHED, carried since Run 1436); the X3 conditional (the explicit XOR-bad hard predicate — a P≠NP-grade open object, the standing reverser, never attempted).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
