# ROOM Y — the GSV18-template room: the body-level check on TR18-061's bad-instance construction

Document-only WATSON loop. One room, one artifact. No builds; no Lean; no record append; no commit; no other writer's file touched. No P=NP or P!=NP claim is made or implied. No lower bound against any circuit class is attempted or banked (the route-ceiling clause): the only lower bounds quoted are lower bounds on CLASSES OF REDUCTIONS (GSV18's q-query bound on black-box amplification proofs and its erasure variant), never on circuits. Two grades (formal / protocol) never merged; every conditional premise stays formally open; the kernel is the arbiter.

STUCK AT (printed before the pass, per the method): the step is THE BODY-LEVEL CHECK ITSELF — the reason: Room X's fetch of TR18-061 returned the abstract only (PDF content type unfetchable by the fetch tool), so the bad-instance construction was unread and Horn B hung on exactly one unread body. This pass reads the body.

---

## SEAT HEADER, verbatim from `papers/room_registrations.md` (ROOM Y)

```
DECIDES: if the bad-instance construction in Grinberg-Shaltiel-Viola [TR18-061, opened at
abstract level in Room X] ADMITS injective f - i.e., the body-level check Room X reduced the
bar-extension question to - then the bar EXTENDS to injective-specific reductions and R1's
route CLOSES PERMANENTLY [register the closure with the theorem]; if the construction requires
non-injective structure [multiple permissible preimages, the DJMW pattern] -> the extension is
BLOCKED and the route stays OPEN with the block named. A = B -> do not run it.
HOURS: one document pass; the full text TR18-061 is the PRIMARY object [Room X's fetch was
unfetchable - retries with alternate mirrors, then NOT SEARCHED].
PRIOR CASE: Run 1532 (Room X: no-named-route both horns; the body-level check named), Run 1530
(Room W), Run 1439 (the 1/p pruning).
ANALOGUE: a bar-extension check is a template test (actors / currency / anchor = the
construction / the template's requirements / injectivity).
LIMIT: a body-level check needs the CONSTRUCTION's actual steps - abstract-level claims do not
decide it; state which step each finding uses.
```

---

## QUESTION

Room X (Run 1532) closed Horn P (exhibit/design: NO-NAMED-ROUTE) and left Horn B hanging on one body-level check: **does the bad-instance construction in Grinberg-Shaltiel-Viola, "Indistinguishability by adaptive procedures with advice, and lower bounds on hardness amplification proofs" (FOCS 2018 / ECCC TR18-061), ADMIT injective f?** If yes, the bar extends to injective-specific reductions and R1's route closes permanently (EXTENDED-BAR); if the construction requires non-injective structure (the DJMW pattern: multiple permissible preimages per output), the extension is blocked and R1's route stays open with the block named.

The atom (inherited, never re-derived): for injective one-way f, sharpen the t=2 XOR bound from α₂ ≤ α₁² + 1/p (GNW95) to α₂ ≤ α₁² (or o(1)-additive) at fixed polynomial size loss; equivalently the two-instance inequality at c·δ² in the exponential regime (Runs 1437-1439).

This pass does not attempt the extension as a proof. It reads the construction's actual steps and types each step by the object it consumes, then asks the registration's single question of the typed steps.

---

## DOMAIN CENSUS

**R: the residual.** The gap between {the construction's steps, each typed by the object it consumes and the property it uses} and {a step at which the corridor's injectivity coordinate could enter the template, in either direction (required, or confinable)}. The atom's arithmetic residual (α₁² + 1/p vs α₁²) is inherited from Runs 1438-1439.

- **arity 4**: (the step; the object the step consumes {the Boolean predicate f; the oracle D and its i.i.d. noise; the fixed set B and v; the black-box correctness hypothesis}; the property the step uses {hardness-by-counting; Chernoff/averaging; the fixed-set lemma; masking; the noise-distinguishing query bound}; whether the corridor's injectivity coordinate — the one-to-one structure of a length-preserving map — is expressible at that step).
- **symmetry**: the census is a **partition by consumed object**, not by theorem number. Steps consuming the same object with the same property are one row (isomers collapsed); the four variants of the template (standard Def 1.6; erasure/basic Def 5.4; majority Thm 1.9; PRG §5.4) are checked per variant only where a variant adds a NEW object. The decisive isomer pair of this pass: the template's **f : {0,1}^k → {0,1}** (a Boolean predicate, hardness under the UNIFORM distribution) vs the corridor's **f : {0,1}^k → {0,1}^k** (a length-preserving one-way map, hardness under the graph distribution) — same name, different bond, different substance (Fig 12 :117).
- **scale**: one reading per (step, object, variant). Never averaged (Fig 1 :19, :42). Denominators stated in WORLD.

**Domains by actors / currency / anchor:**

| domain | actors | currency | anchor |
|---|---|---|---|
| D1 the template's construction (TR18-061 body) | the proof's objects: the Boolean predicate f; the oracle D with i.i.d. noise; the fixed set B, v; the advice α; the reduction Red | query count q / size-loss factor; list size 2^a | the paper's body (read this pass) |
| D2 the corridor's injectivity coordinate | the length-preserving one-way map, its preimage structure, the graph distribution, the sampler | correlation advantage at fixed polynomial size (the atom's currency) | the ground, which does not update |
| D3 the verdict | EXTENDED-BAR vs BLOCKED vs the honest third reading | - | the ground |

Dependency order: read body → type steps per variant → check DJMW presence per step → check injectivity expressibility per step → verdict. **Partition, not union**: each variant is typed independently; a finding about Def 1.6 is never silently transferred to Def 5.4 without checking that variant's own steps.

---

## TETHER (primary, verbatim, quoted BEFORE concluding, per domain)

### T-Y1 — the abstract-level reading that named this room was taken above the break; the body is the only reading that decides

Fig 3 :22-23 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak reading. It is a reading of nothing."

READING: governs the pass's method. Room X's reduction of Horn B to "one body-level check" was itself an abstract-level act (the body was unfetchable); this pass takes the reading below the break — the construction's actual steps. Strain test: Fig 3 governs the loop's chain links; applied here as the abstract/body discipline the registration's LIMIT imposes. Supported.

### T-Y2 — the two f's are isomers: same name, different bond, different substance

Fig 12 :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour."

READING: governs D1/D2's central typing. TR18-061's f and the corridor's f share a name and a domain notation and nothing else: the template's f is a Boolean predicate ({0,1}^k → {0,1}, hardness under the uniform distribution, Def 4.3); the corridor's f is a length-preserving map ({0,1}^k → {0,1}^k, inversion hardness, graph distribution). The two entries cannot be merged; every verdict row below is typed against the template's f and then checked for whether the corridor's f could even appear. Strain test: Fig 12 :117 is the isomer definition; the typing applies it per object. Supported.

### T-Y3 — per step, per object; never aggregated

Fig 1 :19 "The residual is indexed by object slot, not aggregated."

Fig 1 :22 "Aggregating across slots is how a live signal disappears into an average."

READING: governs the verdict's form. "The construction requires non-injective structure" is not one global fact; it is a claim per step. The pass answers it per step (the table below); an aggregate yes or no without step typing would be exactly the averaging the figures forbid. Strain test: Fig 1 governs per-slot bookkeeping; applied to proof steps. Supported.

### T-Y4 — the extension question is a wall-move question; its engine must live in the construction's steps, not in the abstract

Fig 6 :21-23 "MINT composes inside the closure and can never add an atom. NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." — "No frame escapes its own closure. The bound moves only on contact with a frame whose closure differs."

READING: governs D3's framing. Extending the bar to injective-specific reductions would MOVE a wall; a wall moves only through the construction's actual mechanism (the bad instance), never through the abstract statement of the theorem. This line frames the question; it does not decide any row — the rows are decided by the document (the anchor). Strain test: Fig 6 :21-23 governs where atoms come from, not whether a specific template covers a class; used only as framing, recorded as such. Supported.

### T-Y5 — the close is scoped to what the text decides; failures of expression are not verdicts of impossibility

Fig 8 :39 "So a search that finds nothing is never a proof of absence."

Fig 8 :40-43 "Scope. These prove the metaframe underivable. They do not prove any particular atom is far away. Underivable-in-principle and unreachable-at-this-budget are different facts, and they issue different instructions."

READING: governs D3's scope. The body-level finding (the template cannot express the injectivity restriction) is a fact about TR18-061's coordinates, not a proof that the bar cannot be extended by anyone; the extension, if it exists, is a NEW theorem with a NEW bad-instance construction in a framework that models the sampler. Strain test: Fig 8 :39 governs absence claims; the close below is a template-scope verdict. Supported.

### T-Y6 — the abstract-level and body-level readings of the same text are ONE witness, not two

Fig 2 :18-21 "one evidence pool" — "they never talk, and still agree" — "so the agreement is the pool talking, not two frames confirming each other"

READING: governs how the pass's body-level findings relate to Room X's abstract-level banked reading of the same paper. One evidence pool: where the body refines the abstract (it does, materially — see Verdict), the refinement supersedes in detail; where they agree (the route stays open), the agreement is one witness, not confirmation. Strain test: Fig 2 governs agreement between frames sharing an evidence pool; the two readings share the pool (the same document). Supported.

**Tether status.** The reading — "the body is the only deciding reading (T-Y1); the two f's are isomers, never merged (T-Y2); the verdict is per step (T-Y3); a wall-move needs the construction's mechanism (T-Y4, framing only); the close is scoped to the text's coordinates (T-Y5); abstract and body readings are one pool (T-Y6)" — is triangulated across Fig 1, 2, 3, 6, 8, 12 (low overlap). Two strains recorded: (i) Fig 13 :47 (banked at Run 1439 for the general-case wall) was NOT re-used — the general non-injective case is not this pass's object; (ii) Fig 6 :23 was considered for the verdict row "the template cannot decide the injective class" and REJECTED as deciding it (the row is decided by the document, per the registration's LIMIT; Fig 6 only frames it). No row was decided by a strained line.

---

## WORLD (sources actually opened in this pass; every quote with author, venue, year; failures marked NOT SEARCHED, never ABSENT)

### 1. Grinberg, Shaltiel, Viola, *Indistinguishability by adaptive procedures with advice, and lower bounds on hardness amplification proofs*, FOCS 2018 / ECCC TR18-061. **Opened: THE FULL BODY — the pass's primary object, now read.**

Fetch log (the registration's HOURS clause, alternate mirrors as ordered): (a) ECCC report page `eccc.weizmann.ac.il/report/2018/061/` — opened; abstracts of all five revisions + revision history only (the body is a PDF behind a download link); (b) web search — located the author-hosted mirrors (Viola's Northeastern page; Shaltiel's Haifa page; the IEEE FOCS proceedings PDF); (c) direct fetch of `ccs.neu.edu/home/viola/papers/adaptivemajority.pdf` — REJECTED by the fetch tool (unsupported content type application/pdf; the same failure Room X hit); (d) **shell download of the same author-hosted PDF succeeded, and the text was extracted locally** — 42 pages, dated August 3, 2018 (revision #5, accepted 5 August 2018; the final revision). All body quotes below are from this extraction. The Haifa and IEEE mirrors were located and not needed after (d) succeeded — recorded, not fetched.

**The template's object class (the injectivity coordinate's home), verbatim:**

- Definition 1.6 (Black-box hardness amplification), body lines 213-219: "A construction Con is a map from functions f : {0, 1}^k → {0, 1} to functions Conf : {0, 1}^n → {0, 1}." … "A reduction Red is an oracle circuit Red(·)(x,α) that accepts two inputs: x ∈ {0, 1}^k and α ∈ {0, 1}^a … Red also receives oracle access to a function D : {0, 1}^n → {0, 1}. We require that for all functions f : {0, 1}^k → {0, 1} and D : {0, 1}^n → {0, 1} such that D (1/2 + ϵ)-agrees with Conf, there exists α ∈ {0, 1}^a such that Red^D(.,α) (1 − δ)-agrees with f."
- Footnote 2, body lines 222-223: "we allow the map Con to be arbitrary (with no complexity restrictions) whereas some previous work placed a bound on its complexity. This only makes our results stronger."
- Hardness notion, Definition 4.3, body line 922-923: "We say that a function f : {0, 1}^k → {0, 1} is ρ-hard for circuits of size s, if for every circuit C of size s, Pr_{x←{0,1}^k}[C(x) = f(x)] ≤ p for p = 1/2 + ρ." — hardness is measured under the UNIFORM distribution on {0,1}^k, against circuits that see x only.

**The construction's actual steps (Theorem 1.7's proof; each step typed):**

- Step 1 — the bad instance's f, verbatim: Lemma 4.4 (body lines 925-927): "There exists a constant λ > 0 such that for every sufficiently large k, there exists a function f : {0, 1}^k → {0, 1} that is 1/200-hard for circuits of size s = r^d." — existence BY COUNTING. Strengthened at Remark 5.2 (body lines 1190-1196): "for every fixed choice of Red(·) (which might not be a small oracle circuit) a simple counting argument shows that a random function f is unlikely to be computed well by the computation considered above. … Therefore, for every reduction Red(·), there exists a function f with which Lemma 4.7 and Lemma 4.5 follow." — **the bad instance can be taken to be a RANDOM Boolean function.**
- Step 2 — Lemma 4.6 (body lines 961-971): Chernoff bound (a random D of weight ≤ (1/2 − ϵ)·2^n makes Con_f ⊕ D (1/2 + ϵ)-agree with Con_f) + an averaging argument over α. Uses ONLY the black-box correctness hypothesis.
- Step 3 — the fixed-set lemma (Lemma 3.11) applied to the distribution Con_f ⊕ Noise^{1/2−2ϵ}_V with event A (body lines 972-992): yields B (|B| = poly(a, q, 1/η)) and v. A DISTRIBUTIONAL fact about the i.i.d. noise oracle; nothing about f's structure enters.
- Step 4 — Markov argument (body lines 1001-1016): a (1 − √δ)-fraction of x succeed w.h.p. under the low-noise oracle conditioned on D(B) = v.
- Step 5 — the masking step, Lemma 4.7 (body lines 1017-1053): "This is because the distribution Con_f ⊕ Noise^{1/2}_V is the same as Noise^{1/2}_V." — the high-noise oracle masks Con_f ENTIRELY and information-theoretically; the computation is simulated by a small circuit (size r + (n·|B|)^{O(1)} ≤ s), and f's hardness (Step 1) caps its agreement at 1/2 + 1/200. The masking holds for ARBITRARY Con_f — any deterministic Boolean construction map, whatever it is built from.
- Step 6 — union bound over the two Markov fractions (body lines 1054-1058): exists x' where the reduction succeeds under low noise and fails under high noise → Red distinguishes Noise^{1/2} from Noise^{1/2−2ϵ} with advantage ≈ 1 − δ.
- Step 7 — Lemma 5.1 (body lines 1165-1172, from SV10): a distinguisher of that strength needs q = Ω(log(1/δ)/ϵ²) queries. Theorem 1.7 concluded (body lines 1173-1179).

**The other variants, checked for NEW objects:**

- Erasure / basic variant (Definition 5.4, body lines 1230-1240): "A construction Con is a map from functions f : {0, 1}^k → {0, 1} to functions Conf : {0, 1}^n → {0, 1}^o." — f is STILL Boolean (only Conf's output length o grows; this is how direct-product lemmas are covered, body lines 1249-1253). Theorem 5.5's proof (body lines 1288-1315) is the same construction with the ⊛-masking (Con_f ⊛ Noise_1 = all-⊥ "wipe[s] out the information in Con_f") — same objects, no new structure.
- Majority variant (Theorem 1.9; Lemma 4.8, body lines 1067-1147): adds the GR08 hybrid/hardwiring argument — again D-side only. Footnote 8 (body lines 1097-1101) picks a bad f "that in addition to being hard for size s only depends on O(log s) bits" — a Boolean-structure choice on f, still no preimage structure.
- PRG variant (§5.4, body lines 1316-1339+): the oracle becomes Dist_f (the support indicator of the generator) ⊕ D — same machinery, no preimage structure.

**The paper's own statement of what its results do and do not cover, verbatim (Section 6, body lines 1428-1434):** "Our results apply to black-box techniques. We remark that one possible way to break the black-box barrier is to come up with proofs that use the fact that D is a small circuit (bypassing the black-box limitations). A potential non-black-box approach was presented by Gutfreund, Shaltiel and Ta-Shma [GST07] … The techniques of these papers provably break black-box limitations in a related setting." — the paper's own named escape is the efficient-D route the corridor banked at Room W (TR11-016's escape hatch).

**Negative datum (grep over the full body):** the strings "one-way", "injectiv*", "permutation" (as an object), "preimage", and "cryptograph*" (as an object of study) occur NOWHERE in the body outside citation strings and the one-line survey sentence "Hardness amplification … plays a fundamental role in complexity theory, derandomization, and cryptography" (body line 200). The one-way map, its injectivity, and its preimage structure are not objects in the paper.

### 2. Banked state read at the parent loops, cited for state, never re-derived this pass

- Room X (Run 1532): Horn B reduced to this check; the abstract-level reading of TR18-061 (the three abstract bullets, quoted there).
- Room W (Run 1530): thirteen technique classes dispositioned; LTW05 Theorem 1 quoted at statement level ("Then q ≥ Ω((1/δ)·log(1/ε)) and ℓ ≥ n + Ω(log 1/ε) − O(log q)" — a lower bound for fully black-box constructions FROM (1−δ)-secure PERMUTATIONS — the class where injectivity is fully inside the coordinates; its PROOF body / bad-instance construction was not quoted there and is NOT SEARCHED this pass); TR11-016's adaptive bound and its efficient-D escape hatch.
- Run 1437: the two-instance inequality OWED in the exponential regime; the known counterexamples are NON-INJECTIVE (the DJMW pattern) and injectivity blocks them — the DJMW pattern named as the corridor's hypothesized block mechanism.
- Run 1439: the 1/p pruning; GSV18-via-Shaltiel-TR20-094 ("these limitations cannot be circumvented by black-box reductions") — the banked bridge from the template to the atom's technique space.
- Run 1531: the [Wic18] provenance cell — an unpublished personal communication; discharged in the main session.

### NOT SEARCHED (failures marked, never ABSENT)

- **Shaltiel TR20-094's body** — the banked bridge's primary (Run 1439); cited for state; its own bad-instance construction and the exact scope of its "black-box reductions" NOT SEARCHED this pass (one pass, one room, one primary object per the HOURS clause).
- **LTW05's Theorem-1 proof body** — the permutation-keyed lower bound's own bad-instance construction. NOT SEARCHED. Named as the next piece (see Verdict): it is the only banked lower bound whose bad instances are ALREADY injective.
- **DJMW 2012's body** — the DJMW pattern is cited from the banked Run 1437 reading; not re-opened.
- **Hirahara-Shimizu FOCS 2022** — carried from Room X's next-piece list; NOT SEARCHED this pass.
- The Haifa mirror (`cs.haifa.ac.il/~ronen/online_papers/adaptivemajority.pdf`) and the IEEE FOCS proceedings PDF — located via search, not fetched (the primary fetch succeeded); recorded, not searched.

**Denominators.** Sources opened this pass: 2 (TR18-061 full body — the primary; the ECCC report page for revision history) plus 5 banked parent-loop readings cited for state. Fetch attempts on the primary: 4 (2 tool-fetch routes, 1 search, 1 shell download — success on the 4th). Every "only N" below carries these denominators.

---

## VERDICT (per object, never averaged)

### The step table — the construction typed, and where injectivity could enter

| step (variant) | object consumed | property used | does the step require non-injective structure (the DJMW pattern)? | could the corridor's injectivity coordinate enter here? |
|---|---|---|---|---|
| S1 bad instance: f 1/200-hard by counting (Lem 4.4); a RANDOM f suffices (Rem 5.2) | the Boolean predicate f | hardness-by-counting / randomness | **NO** — f is Boolean; it has no preimage structure to require; the DJMW pattern is absent from the step | **NO** — the class {injective f : {0,1}^k → {0,1}} is EMPTY for k ≥ 2 (2^k > 2); the restriction is not a sub-classing of the template's instances |
| S2 Chernoff + averaging over α (Lem 4.6) | the black-box correctness hypothesis | the hypothesis holds for ALL f | **NO** | **NO** — the hypothesis's quantifier is over all Boolean f; a reduction guaranteed only on injective maps does not satisfy it, so the step never fires for it |
| S3 fixed-set lemma (Lem 3.11 → Lem 4.5) | the i.i.d. noise oracle D, the set B, v | a distributional/entropy fact about noise | **NO** — nothing about f enters | **NO** |
| S4 Markov over x | the reduction's success distribution | averaging | **NO** | **NO** |
| S5 masking: Con_f ⊕ Noise_{1/2} ≡ Noise_{1/2} (Lem 4.7); erasure: Con_f ⊛ Noise_1 = ⊥ (Lem 5.6) | the oracle noise | information-theoretic masking, valid for ARBITRARY Con_f (fn. 2: Con unrestricted) | **NO** — the masking is f-structure-blind | **NO** — it holds for any Con, including one built from an injective map; blindness, not requirement |
| S6 union bound | the two Markov fractions | counting | **NO** | **NO** |
| S7 noise-distinguishing query bound (Lem 5.1) | the decision tree P | the SV10 query bound | **NO** | **NO** |
| (majority variant) hybrid/hardwiring (Lem 4.8); f depending on O(log s) bits (fn. 8) | the reduction's depth layers; a low-complexity Boolean f | simulation | **NO** | **NO** — the low-complexity choice is Boolean structure, not preimage structure |

### Per-question verdicts

**Q1 — does the construction REQUIRE non-injective structure (the DJMW pattern)?** **NO — the hypothesized block mechanism is REFUTED at body level.** Read step by step (S1-S7, both the standard and the erasure variant): no step consumes preimage structure of anything, because the template's only f is a Boolean predicate with no preimage structure, the reduction's only oracle is D (never the underlying map), the construction map Con is arbitrary with no structure requirements (footnote 2), and the masking step is explicitly structure-blind (Con_f ⊕ Noise_{1/2} ≡ Noise_{1/2} for ANY deterministic Con_f). The DJMW pattern — multiple permissible preimages per output — is not required by any step; it does not appear in the construction at all. Room X's hypothesized mechanism for why the extension would fail is a banked negative of this pass.

**Q2 — does the construction ADMIT injective f, so that the bar extends and R1's route closes permanently (EXTENDED-BAR)?** **NO — and the horn fails not because the construction resists injectivity but because the injectivity coordinate does not exist inside the template.** Three coordinates are absent, per step: (i) the object class is {f : {0,1}^k → {0,1}} — Boolean predicates — and for k ≥ 2 the subclass of injective f is EMPTY, so "the construction confined to injective f" is not a statement the template can make; (ii) the reduction class is D-oracle-only — the template's reduction never accesses the one-way map, while the corridor's crypto XOR-lemma reduction necessarily samples the map to build its queries to D; (iii) hardness is measured under the UNIFORM distribution on {0,1}^k (Def 4.3), while the atom's hardcore-predicate hardness is measured under the graph distribution of the map. Theorem 1.7's hypothesis ("for all functions f : {0,1}^k → {0,1}") therefore cannot be weakened to an injective-restricted hypothesis inside this framework — there is no injective f to run the bad-instance construction on, and no place in the framework where the restriction would bind. **EXTENDED-BAR is not available from TR18-061. The bar-extension is NOT ESTABLISHED.**

**Q3 — the honest close, per the DECIDES clause.** Neither named horn fires as hypothesized: horn 1 (admits injective f → extension) fails because the template is injectivity-BLIND, not injectivity-admitting; horn 2's mechanism (the DJMW pattern) is refuted at body level. The operational outcome matches horn 2's consequent — the bar-extension is blocked/not established and **R1's route stays OPEN** — so the room closes **BLOCKED, with the block mechanism CORRECTED**: the block is not the DJMW pattern; it is the template's **injectivity-blindness** — TR18-061's construction is keyed one level above the corridor's injectivity coordinate (Boolean predicates vs. the length-preserving map; D-only oracle vs. sampler access; uniform-distribution hardness vs. graph-distribution hardness), so it cannot decide the injective-restricted class in either direction. A = B was checked: A (the construction body) ≠ B (the injectivity verdict) — the conflation of the two f's (T-Y2) is exactly what Room X's abstract-level reduction silently assumed, and the body-level run was the point of this room.

**Q4 — status per question (must-remain-true / possibly-true / excluded):**
- Theorem 1.7 and Theorem 5.5 hold for their stated classes (correctness for ALL Boolean f; D-oracle-only reductions; adaptive allowed) — **must-remain-true** (read from the body, quoted above).
- No step of the construction consumes preimage structure; the DJMW pattern appears in no step — **must-remain-true at the body level of TR18-061** (per-step table).
- For k ≥ 2 the class of injective Boolean f : {0,1}^k → {0,1} is empty — **must-remain-true as arithmetic** (2^k > 2); hence the injectivity restriction is not a sub-classing of the template's instances.
- The template's coordinates do not include the one-way map, the graph distribution, or sampler access — **must-remain-true** (Def 1.6, Def 4.3, Def 5.4, quoted; the grep negative).
- The bar extends to injective-specific crypto reductions via a NEW sampler-aware bad-instance construction — **possibly-true**; NOT attempted and NOT priced as a proof here (the route-ceiling and premise clauses hold; this is a named open theorem, nothing more).
- The template's mechanism (masking + fixed-set + noise-distinguishing) TRANSPLANTS to a sampler-aware framework — **possibly-true**; the masking and fixed-set steps are structure-blind and would carry verbatim; whether the counting/randomness step (S1) can supply bad instances inside an injective-restricted class at the atom's currency is exactly the open question.
- EXTENDED-BAR as a reading of TR18-061 itself — **excluded** (the theorem's hypothesis cannot be weakened inside the framework).
- The DJMW pattern as the block mechanism — **excluded** (refuted at body level).

**Q5 — name the reverser.** Three events re-open or overturn this close: (i) a sampler-aware bad-instance construction (a framework where Con receives the injective map and Red receives D + sampler access, hardness under the graph distribution) proving the q-query/size-loss bound for injective-restricted reductions — Horn B succeeds at the crypto grade, the route closes permanently (EXTENDED-BAR, genuinely); (ii) an exhibited injectivity-consuming reduction at the atom's grade — Horn P re-opens with an exhibit; (iii) a reading of Shaltiel TR20-094 (NOT SEARCHED this pass) showing its own bad-instance construction or its stated class already covers sampler-aware injective-restricted reductions — would upgrade this room's "not established" to "established elsewhere" and must be reconciled step by step before either close stands.

**The one-sentence verdict:** the body-level check RAN — the construction's seven steps were read and typed — and it returns neither of Room X's hypothesized outcomes: the template requires no non-injective structure (the DJMW-pattern hypothesis is refuted, a banked negative) and it equally cannot host the injectivity restriction (Boolean predicates, D-only oracle, uniform-distribution hardness — the sampler and its one-to-one structure are absent from every step), so the bar-extension is NOT ESTABLISHED, R1's route stays OPEN, and the room closes **BLOCKED with the block mechanism corrected to the template's injectivity-blindness** — the permanent-closure horn now lives in a DIFFERENT theorem: a sampler-aware bad-instance construction that nobody has written down.

---

## THE SIX-QUESTION BETWEEN-LOOP AUDIT

1. **Where did you start, and how far have you come?** Started: Room X's Horn B hanging on one unread body (the fetch failed; the extension question reduced to an abstract-level promise). Now: the body is read (42 pages, revision #5); the construction is typed step by step across all four variants; the check is ANSWERED — not "admits" and not "requires DJMW", but injectivity-blindness; Horn B's content is transformed from "one unread check" into "one unwritten theorem" (a sampler-aware bad-instance construction).
2. **What traction has been found?** (a) The construction's bad instance is an arbitrary/random hard Boolean predicate (Lemma 4.4; Remark 5.2 verbatim) — the strongest form of the "no structure needed" finding; (b) the masking step is structure-blind and would transplant verbatim to any framework that keeps i.i.d. noise (S5); (c) the three absent coordinates are named precisely (object class, oracle structure, hardness distribution); (d) the DJMW-pattern hypothesis is REFUTED as the block mechanism — a banked negative that re-aims Room X's Horn B; (e) the paper's own named non-black-box escape (GST07, Section 6) is confirmed to be the corridor's banked efficient-D route.
3. **What is still open, and what would close it?** (a) The sampler-aware bar — closed by writing the new bad-instance construction (then R1's route closes permanently); (b) the TR20-094 bridge body — closed by one read (does its class already include sampler-aware reductions?); (c) the LTW05 Theorem-1 proof body — closed by one read (its bad instances are ALREADY permutations — the only banked lower bound whose class is injective; whether its mechanism reaches the correlation currency is the bridge question); (d) the atom itself — unchanged, OWED.
4. **What did the aggregate surface?** Unbundled, one per line: (a) bad-instance = random Boolean predicate; (b) structure-blind masking; (c) the three absent coordinates; (d) the DJMW refutation; (e) the isomer pair of the two f's; (f) the injectivity-blindness close; (g) the sampler-aware-theorem naming; (h) the LTW05-proof-body next piece.
5. **What is each one's status?** (a) must-remain-true (read, quoted); (b) must-remain-true (read, quoted); (c) must-remain-true (read, quoted); (d) must-remain-true at this paper's body level, possibly-true as a claim about other papers; (e) must-remain-true as a typing (Fig 12 :117); (f) must-remain-true as a statement about TR18-061's coordinates, possibly-true-superseded if (b) of question 3 returns otherwise; (g) possibly-true, unpriced; (h) named, not run.
6. **Which of them is a room?** Two, named not run this beat: **the sampler-aware-bar room** (question 3a+3c: read LTW05's Theorem-1 proof body — the only banked bad-instance construction whose class is ALREADY injective — and price whether its mechanism reaches the correlation currency at t=2; if yes, the bar extends and R1's route closes permanently; if no, the mismatch is named per step) and **the TR20-094 bridge-body read** (question 3b: the banked bridge's primary; one read, then the banked statement is either confirmed at body level or corrected). The Hirahara-Shimizu FOCS 2022 read stays carried from Room X.

---

## THE FIVE NAMED FAILURES CHECK

1. **Rooms that rename a closure** — the closure searched is named (TR18-061's bad-instance construction body) and is Room X's own named check, run here for the first time at body level. Room X ran the abstract level; this room ran the body — not a rename, not a second pass at the same altitude.
2. **The anchor read too narrowly** — the anchor is the paper's body itself; the fetch log is stated (4 attempts, success on the alternate mirror); every claim is quoted with the paper's internal label and the extraction line; the banked readings (LTW05, TR20-094, DJMW) are marked as cited-for-state, never re-derived or silently extended.
3. **Inert vocabulary** — every figure line used decides a step: Fig 3 :22-23 fixes the abstract/body discipline that produced the pass; Fig 12 :117 types the isomer pair that the verdict turns on; Fig 1 :19/:22 fixes the per-step form of the verdict; Fig 6 :21-23 frames the wall-move question (and is recorded as framing only, not a deciding line); Fig 8 :39-43 scopes the close; Fig 2 :18-21 types the relation between the two readings of the same document. Deleting any of these changes a verdict row. Two candidate lines were strain-tested and REJECTED (Fig 13 :47; Fig 6 :23 as a deciding line) and are recorded as unused.
4. **Pricing that is descriptive** — the extension is WRITTEN as not established and unpriced as a proof; no theorem statement is registered that nobody proved; the transplant question (masking verbatim; S1 inside an injective-restricted class) is written as the open question, not as a priced contact; the two f's are never summed into one object.
5. **Repetition as traction** — no other room ran this closure; the new faces (the random-predicate bad instance, the structure-blind masking, the three absent coordinates, the DJMW refutation, the corrected block, the sampler-aware-theorem naming) are not re-derivations of banked gaps; the [Wic18] cell is cross-referenced as discharged (Run 1531), not replayed.

---

## THE NEXT PIECE

1. **The sampler-aware-bar room** (Horn B's surviving content): one document pass opening **LTW05's Theorem-1 proof body** — the only banked lower bound whose bad-instance class is ALREADY injective (fully black-box constructions FROM (1−δ)-secure permutations; q ≥ Ω((1/δ)·log(1/ε)) at statement level) — and asking the SAME template question Room Y asked of TR18-061: does its bad-instance construction require non-injective structure, and does its mechanism (or the structure-blind masking it may share) reach the correlation currency at t=2 at the atom's regime? If yes, the bar extends to injective-specific reductions and R1's route closes permanently (EXTENDED-BAR, genuinely — with the theorem statement registered from that body). If no, the mismatch is named per step, and the sampler-aware bad-instance construction is registered as the unwritten theorem Horn B now hangs on.
2. **The TR20-094 bridge-body read** (one pass): the banked Run 1439 bridge ("these limitations cannot be circumvented by black-box reductions") is currently banked at quote level through Room W; its own class definition and bad-instance construction decide whether the banked bridge's scope already speaks about sampler-aware reductions — a reconciliation Room Y's close requires before either close stands.
3. Carried, not run this beat: the Hirahara-Shimizu FOCS 2022 read (Room X's list); the X3 conditional (the explicit XOR-bad hard predicate — a P≠NP-grade open object, named as the standing reverser, never attempted).

---

P VS NP: OPEN. NO CLAIM ANYWHERE. NO LOWER BOUND ATTEMPTED OR BANKED. THE KERNEL IS THE ARBITER.
