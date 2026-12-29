# WATSON ROOM 73: GENERATIVE NEW-MATHEMATICAL-PROOF CANDIDATES FOR hAbs / hPP / DIRECT P ≠ NP (records-only)

MODE: grounded. Records-only **generative** room; **0 `.lean` edits**, 0 Lean builds, 0 kernel receipts, 0 existing paper or script modified, 0 new ground scripts, 0 push. Disjoint deliverable: `PvNP-Lean/papers/watson_new_math_candidates_73.md` only. LOCAL COMMIT ONLY (main session pushes sequentially). No `P = NP`, no `P ≠ NP`, no `#3SAT ∈ FP`, no `#3SAT ∉ FP`, no `P = NP ⇒ PP = P` claim; no `sorry`, `admit`, or `axiom` used or smuggled. **CROSSES = 0; every candidate is a PROPOSAL, never a crossing or receipt.**

```
DECIDES:     if at most 12 distinct concrete, independently meaningful
             mathematical theorems from genuine mathematical frameworks can
             be stated with exact quantifiers, uniformity, cost bounds and
             level, each with a derivation into our proved lemmas
             (p_vs_NP_conditional45, Lemma 17.7, ExactCertShape,
             HalfCertShape/TieCert, shape_substitution), and each shadow-tested
             against (i) PSPACE oracle #P^A subseteq FP^A, (ii) folklore oracle
             P^A=NP^A, PP^A != P^A, (iii) Beigel 1994 Delta2P^A not subseteq
             PP^A, then bank those statements as PROPOSALS-73 with their exact
             stop terms, P1-P10 coverage, and the precise price of the missing
             new ingredient; organize the candidates by theorem FAMILY / CLASS
             with shared parametric templates and DIAL parameters, and book a
             family-level verdict & dial table (family-level refusals where the
             whole declared dial range dies at one constraint, distinguishing
             legitimate dial turns from closure renames); every candidate has
             REACHABILITY = 0 as an
             inhabited atom (SUPPORT x REACHABILITY x NOVELTY = 0), and any
             candidate whose relativized lift survives all three oracle worlds
             is REFUTED as a receipt; then run Isaiah N's Library-of-Babel
             method verbatim, accumulating every rejection into a monotone
             VOCABULARY / CONSTRAINT ACCUMULATION LEDGER (C_i) by proximity
             to R1-R12, with a warmer/colder reading per candidate, and report
             honestly whether C_i has converged to a full characterization
             (Ground 1) versus an existence proof (Ground 2). A = B -> don't run it: the three slots
             are UNBUNDLED, the manufacture rule is free, and survival is
             decided by ground, never by widening tolerance ([A]).
HOURS:       one records-only generative derivation against
             lean/FrontierTierC45.lean, lean/FrontierTierC46.lean,
             papers/watson_missing_principle_profile_70.md (P1-P10, R1-R12),
             papers/watson_reworked_geometry_72.md (failure ledger),
             watson/FIGURES_TEXT.md (16 verbatim rows), and Isaiah N, "The
             Library of Babel: Locating The Book of Books" (2 Oct 2026); 0 new
             ground scripts, 0 Lean compiles, 0 kernel receipts; fixed budget
             B73 (<=12 candidates, <=4/slot, 600 s) unchanged.
PRIOR CASE:  HEAD 73033be9 (room 72 LANDED, ABSENCE-REWORKED-GEOMETRY-72,
             CROSSES=0); rooms 46-72 all CROSSES=0; 105 analogue versions
             VERSION-CROSSES=0 (papers/watson_analogue_versions_71.md);
             304,109-file cslib census; 40,425 OpenGoat graveyard entries;
             papers/watson_missing_principle_profile_70.md (PROFILE-70,
             abstract powers P1-P10, relatives R1-R12, no concrete theorems);
             lean/FrontierTierC45.lean :122/:183; lean/FrontierTierC46.lean
             :199/:340/:504/:518; REMAINING_TASKS.md :2467-2485 (1GK launch).
ANALOGUE:    a mathematician asked to write down the theorems that would
             settle a question, not to invent a new laboratory instrument:
             actors = concrete candidate structural theorems / the three
             oracle worlds / the exact Lean substitution points; currency =
             [bits] description, [actions] uniform computation, [count] exact
             integer multiplicity, [precision] additive half-width < 1/2,
             [sign_collisions] pairs, held separate and never summed
             (Fig 12 :125-126); anchor = pinned kernel statements, opened
             published theorem bodies, and exact barrier statements. Effects
             travel, causes do not (Fig 6 :30): only the effect-shape of a
             candidate theorem is stated, never a field's local causal
             vocabulary. Babel engine: the question is the anchor and the
             tether; R1-R12 are the known vocabulary, proximity mines new
             terms, and every rejection adds a monotone constraint C_i.
             Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Gamma73) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every candidate statement, derivation, shadow verdict, stop term
             and absence below is a condition on closure(Gamma73) and B73,
             never an impossibility theorem for arbitrary polynomial-time
             machines, circuits, or future mathematics. Converged
             specification (Ground 1) is not an existence proof (Ground 2).
             P VS NP: OPEN.
```

---

## 0. Before-room declarations: verbatim [A]–[D], fixed budget B73, closure, shadow protocol

Between-room questions from the user, quoted verbatim and shaping every section:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

User's word for this room, quoted verbatim (`REMAINING_TASKS.md` :2468-2470): **"just generate candidates for 'A new mathematical proof — not a new definition or a new mechanism inside our system...' solving p v np is the whole project, and the work until now helps you do it."** Canonical MANUFACTURE rule (`REMAINING_TASKS.md` :2471-2472): manufacture candidates freely; survival cannot be manufactured — ground decides.

### 0.1 Fixed budget B73 — declared BEFORE generating the first candidate, never widened ([A])

| item | fixed value (declared before first run) | pre-booked refusal, never re-widened |
|---|---|---|
| B1 candidate count | **≤ 12 distinct concrete candidate theorems total**, **≤ 4 per slot** (A / B / C), unbundled ([C]); actual = **11** (A1–A4, B1–B4, C1–C4), organized into **6 theorem families** (A-I/A-II, B-I/B-II, C-I/C-II) with **11 instantiated dial values** | no 13th candidate, no new candidate from family/dial restructuring, no slot merge, no post-hoc re-slotting, no definition/axiom/re-labeling of `hAbs`/`hPP` counted as a candidate; no turning a family-level-refused dial |
| B2 exactness boundary | granularity **1** on `#3SAT` / exact integer multiplicity / additive half-width **`< 1/2`** at exact half `2^(n−1)` with `TieCert`; strict majority `2^p < 2·#SAT` | no ±1 slack, no multiplicative `1+1/q(n)` (Stockmeyer), no randomized bounded-error `1/6`, no asymptotic/average-case/advice currency (room 46 B2; room 55 `MajLaw`; room 69 B1) |
| B3 uniformity / premise | uniform over arbitrary polynomial-size Boolean circuits and every explicit 3-CNF; B-side premise **only** `P = NP` (`PEqNP40` / `CircuitSAT ∈ P`) | no `E`/average-case hardness premise, no `P/poly` shortcut as *premise*, no restricted depth/degree/symmetry class, no advice (C4/C5; room 55 `INERTNESS-EHardnessPRGFromPeqNP55`) |
| B4 currencies | `[bits]`, `[actions]`, `[count]`, `[precision]`, `[sign_collisions]` reported **separately, never summed** (Fig 12 :125-126) | no single "cost", no Pareto trade-off passed off as a conversion rate (room 66 unbundled error (b)) |
| B5 shadow worlds (all three, for every candidate) | (i) **PSPACE oracle** `#P^A ⊆ FP^A` (`hAbs` false); (ii) **folklore oracle** `P^A = NP^A, PP^A ≠ P^A` (`hPP` false; **distinct** from BGS 1975 TQBF/PSPACE oracle where `PP^A = P^A`); (iii) **Beigel 1994 oracle** `∃ A, Δ₂P^A = P^{NP^A} ⊄ PP^A` | no candidate promoted to receipt; any candidate whose relativized lift survives **all three** worlds unchanged is **REFUTED-AS-RELATIVIZING-RECEIPT**; attribution disagreements reported verbatim, never averaged (Fig 6 :30) |
| B6 MINT guard | `SUPPORT × REACHABILITY × NOVELTY` applied **before offering each candidate**; `REACHABILITY = 0` for all 11 as inhabited atoms | every candidate = **PROPOSAL** only; zero factor ⇒ `INERTNESS` with the zero factor named; no crossing, no receipt, no promotion |
| B7 [B] fractional coverage | fractional duals, measure guidance, density/coverage fractions, and finite shadows are **search/selection diagnostics only** | never a proof obligation, never an integral-constructibility substitute (room 52 `81/16 < 9`; room 72 B4) |
| B8 [D] closure | `closure(Γ73)` = HEAD `73033be9` in-repo TierC up to `FrontierTierC46` (`78b048ea`, EXIT=0, trio-only axioms, 0 `sorryAx`) + rooms 46–72 ledger + `PROFILE-70` P1–P10/R1–R12 + 16 verbatim figure rows + this paper; declared as a **formal condition** | no absence inside `closure(Γ73)` promoted to impossibility in the unclosed universe; no search-not-found read as absence (Fig 8 :39) |
| B9 wall-clock / records cap | **600 s total**; 0 `.lean` edits, 0 builds, 0 new ground scripts, 0 existing file modified, 0 push, 1 disjoint deliverable | `BUDGET_ABORTED` on cap; no resume with widened limits; no imported atom |

### 0.2 [B], [C], [D] in force; shadow protocol made explicit

- **[B]** The oracle shadow tests and any fractional/density quantity below are **search/selection diagnostics** on candidate statements. Shadow survival is never a proof obligation and never a kernel receipt.
- **[C]** `UNBUNDLE` produces **three disjoint slots with separate verdicts**: SLOT A (candidates forcing `hAbs : ValiantReceiptAbsence36`, i.e. `#3SAT ∉ FP`), SLOT B (candidates forcing `hPP : PEqNP40 → PPEqP43`, equivalently `P = NP ⇒ #P = FP`), SLOT C (candidates forcing `P encCNF ≠ NP encCNF` directly, without `hAbs` or `hPP` as an intermediate). `IMPORT-OR-ABSENCE` asks of each whether any genuine mathematical framework supplies an admissible theorem; the two moves do not commute and neither is a proof attempt. Compound residues inside a slot are further split (e.g. B's `PP ⊆ Δ₂P` vs `PP ⊆ BPP` vs `C_=P = P`: different named obligations, not one dial).
- **[D]** All statements, derivations, shadow verdicts, stop terms, prices and absences are formal conditions on `closure(Γ73)` and B1–B9.

**Shadow protocol (needed to read the three-world tables honestly).** For an unrelativized candidate theorem `T`, its **relativized lift** `T^A` is obtained by replacing every machine/circuit/complexity class by its `A`-oracle counterpart, leaving the underlying mathematical objects (e.g. the permanent polynomial, the Ising partition function, tautologies) fixed. If a proof of `T` relativized, `T^A` would hold for **every** oracle `A` and yield the target in every oracle world. Hence:

- **FALSIFIED in world W** means a specific clause of `T^A` is *provably false* in W (with the contradiction named). A falsified lift is the **required** non-relativization certificate: it shows no relativizing proof of `T` exists. It is **not** a refutation of the unrelativized mathematical statement `T`.
- **SURVIVES (not decided by this world)** means W's stated separation alone neither forces a clause of `T^A` true nor false; reported as such, never as evidence for `T`.
- **REFUTED-AS-RELATIVIZING-RECEIPT** is booked iff `T^A` survives **all three** worlds unchanged: such a `T` could only be proved by a relativizing argument, which would contradict at least one world, so it is useless as a receipt.
- **RECEIPT screen** is separate: `REACHABILITY = 0` for all 11 candidates in `closure(Γ73)`, so **none** is a proof, crossing, or receipt regardless of shadow outcome.

### 0.3 Starting ledger (imported, verified at exact file:line; do NOT re-derive)

| # | exact statement | verified source |
|---|---|---|
| L1 | `p_vs_NP_conditional45 (hAbs : ValiantReceiptAbsence36) (hPP : PEqNP40 → PPEqP43) : P encCNF ≠ NP encCNF` | `lean/FrontierTierC45.lean` :183-185 |
| L2 | `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 : PPEqP43 ↔ SharpPEqFP43` (Arora–Barak Lemma 17.7, both directions kernel-checked) | `lean/FrontierTierC45.lean` :118-126 |
| L3 | `missing_iff_PEqNP_imp_PPEqP45`; `PEqNP40_iff_NP_subset_P45`; `leg45_iff_NPSubsetP_imp_PPSubsetP45` | `lean/FrontierTierC45.lean` :147-153, :197, :216-219 |
| L4 | `ExactCertShape k := ComputableInPolyDeg k SharpSAT encCNF encNat`; `exactCertShape_iff_sharpPSubsetFP40`; `exactCertShape_imp_PPEqP43`; `uncosted_shape_trivial` | `lean/FrontierTierC46.lean` :199-200, :232-233, :246-248, :435 |
| L5 | `HalfCertShape k` (degree-`k` threshold decider `q ≤ SharpSAT a` + `Nonempty (TieCert ...)`); `halfCertShape_iff_PPEqP43`; `halfCertShape_iff_sharpPEqFP43` | `lean/FrontierTierC46.lean` :340-344, :399-403, :406-409 |
| L6 | `shape_substitution_exact`, `shape_substitution_half`, `shape_substitution`; `CountLevelNegation67` and `NonRelativizingSignPreservingUpperBond56` both uninhabited | `lean/FrontierTierC46.lean` :466-491, :504-507, :518-522 |
| L7 | `sharpPSubsetFP40_imp_pEqNP40` (`#P = FP ⇒ P = NP`); `PH_eq_P_of_NP_subset_P`; `BPP_eq_P_of_NP_subset_P` (cslib) | `FrontierTierC40`; `papers/watson_missing_principle_profile_70.md` :242, :233 |
| L8 | `PP ⊆ P^{C_=P}`; `EQ ∈ NP ⇒ PP ⊆ NP` explicit NO-MATCH; `2^n` nonmonotone EQ queries vs `n+1` threshold queries (`64 vs 7` at `n=6`, `256 vs 9` at `n=8`) | `papers/watson_exact_count_certificates_60.md` :382; `PROFILE-70` :221 |
| L9 | P1–P10 required powers of the missing principle; R1–R12 closest known relatives + exact stop terms; slot-split consequences | `papers/watson_missing_principle_profile_70.md` §2–§4 |
| L10 | Hierarchy correction: `P^NP ⊆ PP` is **NOT** a receipt (Beigel 1994 `Δ₂P^A ⊄ PP^A`); correct unconditional chain `NP ⊆ PP ⊆ P^#P`, `PH ⊆ P^#P`, `P^NP = Δ₂P ⊆ PH ⊆ P^#P`, `P^{NP[log]} ⊆ PP` | `REMAINING_TASKS.md` :2191-2194; `PROFILE-70` :260, :267 |
| L11 | `ABSENCE-REWORKED-GEOMETRY-72`; rooms 46–72 `CROSSES=0`; 105 analogue versions `VERSION-CROSSES=0`; natural-proofs/algebrization barriers | `papers/watson_reworked_geometry_72.md` :3, :232; `papers/watson_analogue_versions_71.md` :392 |

### 0.4 Domain census (before any figure line; Fig 14 :178-196 readings built per domain)

- **R (residual), arity 5, symmetry, scale:** (a) three unbundled target shapes `hAbs`, `hPP`, direct `P ≠ NP`; (b) genuine mathematical frameworks capable of a non-relativizing theorem (algebraic complexity, Boolean circuit complexity, finite-field modular counting, partition-function analytic combinatorics, proof complexity, interactive proofs, derandomization, counting classes, cryptography); (c) exact quantifier/uniformity/level of each candidate; (d) exact derivation substitution into L1–L8; (e) exact stop term and precise new ingredient price. **Symmetry:** `SAT`, `#SAT`, `Perm`, `Perm mod 3`, `Z_G(β)`, `TH`, `EQ`, `AM`, `BPP`, `PP` are **not interchangeable** (Fig 9 :60; Fig 14 :58). **Scale:** uniform polynomial over arbitrary poly-size circuits and explicit instances, never finite `n ≤ 8` ground or an oracle transcript.
- **Partition or union (Fig 9 :54-58):** UNION of three slots ([C]), A ∩ B = `p_vs_NP_conditional45`, A ∩ C = `sharpPSubsetFP40_imp_pEqNP40` contrapositive, B ∩ C = ∅ as proof steps; each slot graded separately.
- **Dependency order (Fig 3 :20-23):** B73 → shadow worlds → exact Lean substitution points → candidates → MINT guard → eight steps → compliance. Any candidate read below its shadow test or below the named Lean lemma is a reading of nothing.

| domain | actors | currency (separate, never summed) | anchor |
|---|---|---|---|
| Algebraic / finite-field complexity | `Perm_n` over ℂ, `Perm_n mod 3` over 𝔽₃, arithmetic/Boolean circuit size | `[actions]` circuit size / time, `[bits]` input description, `[count]` permanent integer | Valiant parsimonious reduction; BIP16 Thm 1.4; `CookLevin.SharpSAT_sharpPHard` |
| Boolean circuit / analytic-combinatorics | 3-CNF threshold family `TH_{φ,t}`, Ising/hard-core `Z_G(β)` | `[actions]` gates / time, `[bits]` instance, `[precision]` exact integer vs multiplicative approximation | `setOf_le_mem_PP`; `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`; #P-hardness statements |
| Interactive proofs / derandomization / counting classes | `PP`, `Δ₂P`, `AM`, `BPP`, `C_=P`, `EQ` | `[actions]` verifier/prover time, `[bits]` messages, `[count]` exact equality queries | LFKN/GS/KL; `BPP_eq_P_of_NP_subset_P`; `PH_eq_P_of_NP_subset_P`; `PP ⊆ P^{C_=P}` |
| Proof complexity / cryptography / hierarchy | p-bounded proof systems, OWF, `Σ₂P`/`Π₂P` | `[bits]` proof length / tautology length, `[actions]` proof checking / inversion | Cook–Reckhow 1979; Haken 1985; Goldwasser–Micali 1984; Stockmeyer 1976 |
| Tether record / closure | pinned Lean shapes, P1–P10, R1–R12, 16 verbatim rows | no new currency | `file:line` archive verdicts, `78b048ea` |

### 0.5 Babel engine — governing example applied verbatim (Isaiah N, 2 Oct 2026)

User's word supplying the example, verbatim: **"heres what i need as an example"**, immediately followed by **"id be spamming the manufacture since we have the shape/constraints that the candidate families must survive. and then as you get rejections if they hit the 10 as passing but new constraints show up, we add them to the list until the list becomes the answer etc."** Source: `https://adventuresinml.substack.com/p/the-library-of-babel-locating-the` (Isaiah N, "The Library of Babel: Locating The Book of Books", 2 Oct 2026). Its lines are applied as the room's engine, verbatim, with no widening of B73 (B1 ≤12 candidates / B9 600 s unchanged; constraint accumulation is monotone ledger work on the *already-manufactured* 11 candidates, not a 12th candidate):

| verbatim essay line | engine operation in room 73 | B73 / figure anchor |
|---|---|---|
| "The problem you have determines what makes a book relevant to you or not." | Each candidate theorem is ranged only against its exact residual (`hAbs` / `hPP` / direct `P ≠ NP`) via the named Lean substitution; generic mathematical interest is noise (§1–§3 derivation steps) | Fig 1 :23; B73 B1–B3 |
| "Your ignorance, of not knowing what you don't know, is the actual obstacle between you and the answers" + "The Trick to Learning the Vocabulary: Proximity" | R1–R12 (`PROFILE-70` §3) are the known vocabulary; each rejection's co-occurring new term (`Mod₃P`, `C_=P`, `AM`, `Δ₂P`, `BPP`, `TieCert`, `Tie`-level sign, `TP`, `quantifier order`, `algebrization`, `natural proofs`, `occurrence obstruction`) is mined by **proximity**, not brute-force enumeration | `PROFILE-70` §3 :206-219; §10 ledger |
| "With each new term gained, you are able to narrow the space by definition and deepen your vocabulary. It's this recursive process that will help you converge on the answer." | Every rejection **adds** a named constraint `C_i` to the monotone ledger (§10); no constraint is weakened or deleted, so `C_1 ⊂ C_2 ⊂ … ⊂ C_20` | [A]; Fig 6 :42-46 (record only grows) |
| "The books that you are returning in your searches need to be tested or ranged against the problem you want answered in order to steer the direction of the next search." + "Are we getting warmer, or are we getting colder?" | Each candidate carries an explicit warmer/colder reading against the three shadow worlds and P1–P10 (§10 warmer/colder table); "warmer" = constraint gained / family narrowed, "colder" = route provably closed | [B]; Fig 9 :60 |
| "Perhaps your problem was a bundle or conflation of several problems masquerading as one? You will need to search all of those problems individually" | Three unbundled slots A/B/C with separate verdicts; compound candidate residues split (B1–B4, C1–C4 as named distinct obligations, never merged) | [C]; Fig 9 :5/:54 |
| "One false misstep without a tether can leave you stranded" + "This anchor is provided by your own question" | `closure(Γ73)` declared per room; exact `file:line` kernel statements + exact shadow-world clauses are the tether; no unanchored field analogy promoted to a receipt | [D]; Fig 2 :29-30; Fig 8 :39 |
| "You will know that you are done because the finish line will also be the starting place, as there is nowhere else to search and nothing else that can describe the answer better." | Convergence test applied in §10.3: does `C_1..C_20` + P1–P10 uniquely characterize the required principle? Answer: **NO — necessary envelope only, multiple incompatible frameworks still satisfy all 20** | §10.3 |
| "make sure you try to generate via family or class so you can dial accordingly" (user follow-up) | Generate by **theorem family / class** (shared parametric template + declared dial parameter + discrete instantiated values), so the next room can **dial within a surviving class** instead of re-deriving a closure; §1–§3 family blocks, §11 family verdict & dial table | B73 B1 unchanged (11 candidates, 6 families, 11 dial values); five named failure (i) |
| "By the time you learn the EXACT search terms to find the CORRECT book, you won't need to read it anymore, because you have already composed the answer through the process of locating it." + "the mystery of The Library of Babel is that you enter as a researcher looking for a book, and if successful, you will leave as the author." | Reported honestly in §10.3 as the **Ground 1 vs Ground 2** gap: a converged *specification* would compose the effect-shape of the answer, but it is **not** an existence proof or kernel receipt; shadow-survival is search only ([B]) | §10.3; §12 no-claim |

---

## 1. SLOT A — concrete candidate structural theorems whose proof would force `hAbs : ValiantReceiptAbsence36` (`#3SAT ∉ FP`)

**Slot verdict rule (B73 B1/B5/B6):** a candidate is *admissible as a proposal* iff (i) it is a concrete, independently meaningful mathematical statement (not a definition, axiom, or re-labeling of `#3SAT ∉ FP`), (ii) its derivation into `ValiantReceiptAbsence36` is explicit, (iii) its relativized lift is **falsified in the PSPACE oracle world** (otherwise a relativizing proof of it would contradict `#P^A ⊆ FP^A`), and (iv) `SUPPORT × REACHABILITY × NOVELTY` is evaluated before offering it. All 4 candidates below pass (i)–(iv) as *proposals*; **none is inhabited** (`REACHABILITY = 0`).

#### Family organization of SLOT A (shared templates + dials; no new candidates beyond B73)

**FAMILY A-I — `CountingHardnessLowerBound` (substrate/invariant/resource-measure class).** Members: **A1 (d1)**, **A3 (d2)**, **A4 (d3)**.
- **Common template (explicit slots/bonds):** let `F_θ` be an explicitly constructible `#P`-hard counting functional over substrate `S_θ` with evaluation level `ℒ_θ` and structural invariant `I_θ`; let `R_θ` be a uniform resource measure on machines/circuits for `F_θ`. **Template theorem:** `∀ c : ℕ, ∃ x_c ∈ S_θ, R_θ(F_θ, x_c) > |x_c|^c`. **Actors:** `F_θ`, `S_θ`, `I_θ`. **Currency:** `[actions]` `R_θ`, `[bits]` `|x_c|`, `[count]` exact integer/level-`ℒ_θ` value (never summed). **Anchor:** Cook–Levin parsimonious `#P`-completeness (`CookLevin.SharpSAT_sharpPHard`) + `ValiantReceiptAbsence36`. **Quantifier pattern:** `∀c ∃x_c ∀M` (no advice, no hardness premise). **Cost/precision clause:** granularity 1 on `F_θ` (B2/C2); no multiplicative/approximate substitute. **Oracle-defeating clause:** the relativized lift `F_θ^A ∉ R_θ^A` must be falsified in the PSPACE oracle world (`#P^A ⊆ FP^A`), forcing a non-relativizing, non-algebrizing, non-natural invariant (C1/C7/C8). **Derivation bond:** `F_θ ∈ FP ⇒ #3SAT ∈ FP` (counting reduction) ⇒ contrapositive `hAbs`.
- **DIAL parameter:** `θ = (substrate S_θ, evaluation level ℒ_θ, structural invariant I_θ, resource R_θ)`. **Discrete dial values instantiated within B73:** `d1 = (0/1 permanent polynomial, ℂ / integer coefficients, algebraic multiplicity/invariant, arithmetic circuit size)` → **A1**; `d2 = (0/1 permanent, 𝔽₃ residue, finite-field rank/degree invariant, Boolean circuit size)` → **A3**; `d3 = (hard-core/Ising partition function on Δ-bounded graphs, explicit λ > λ_c(Δ), analytic zero-locus structure, uniform FP time)` → **A4**.

**FAMILY A-II — `ExplicitThresholdCircuitLowerBound` (circuit-measure / threshold-level class).** Member: **A2 (d1)**.
- **Common template (explicit slots/bonds):** let `L_θ = {φ : #SAT(φ) ≥ t_θ(|φ|)}` be a polynomial-time constructible family of explicit 3-CNF `#SAT` thresholds at level `t_θ`. **Template theorem:** `∀ c : ℕ, ∃ n, size_C(L_θ, n) > (|φ_n|)^c`, i.e. `PP ⊄ P/poly` witnessed by `L_θ`. **Actors:** `L_θ`, circuit families. **Currency:** `[actions]` circuit gates, `[bits]` `|φ_n|`, `[precision]` strict-majority at `t_θ` with `TieCert`. **Anchor:** `setOf_le_mem_PP` + `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` + `CookLevin.SharpSAT_sharpPHard`. **Quantifier pattern:** `∃ L_θ ∀ c ∃ n ∀ C`. **Cost/precision clause:** exact half `2^(n−1)`, additive half-width `< 1/2`. **Oracle-defeating clause:** lift falsified in PSPACE oracle (`PP^A ⊆ FP^A ⊆ P^A/poly`), non-algebrizing (AW Thm 3.16), non-natural (RR94). **Derivation bond:** `L_θ ∉ P/poly ⇒ PP ≠ P ⇒ #P ≠ FP ⇒ #3SAT ∉ FP = hAbs`.
- **DIAL parameter:** `θ = (threshold level t_θ, explicit generator distribution, invariant proving the circuit bound)`. **Discrete dial value instantiated within B73:** `d1 = (t_n = 2^(n−1) strict majority, explicit 3-CNF family, PP ⊄ P/poly witness)` → **A2**.

### A1 `PermArithmeticCircuitLB` — superpolynomial arithmetic circuit lower bound for the 0/1 permanent over ℂ

**Family / dial:** `FAMILY A-I` (`CountingHardnessLowerBound`) / `d1 = (Perm, ℂ integer coefficients, algebraic multiplicity invariant, arithmetic circuit size)`.

**Exact statement.** Let `Perm_n(X) = Σ_{σ ∈ S_n} ∏_{i=1}^{n} X_{i,σ(i)}` be the `n × n` permanent polynomial over ℂ in `n²` indeterminates, and let `L_arith(Perm_n)` be the minimum number of `+`/`×` gates (arbitrary constants from ℂ, unbounded fan-in) of an arithmetic circuit computing `Perm_n` on all of ℂ^{n²}. Then
`∀ c : ℕ, ∃ n : ℕ, L_arith(Perm_n) > n^c`
(equivalently `L_arith(Perm_n) = n^{ω(1)}`; an even stronger admissible instance is `L_arith(Perm_n) = 2^{Ω(n)}`). Quantifiers: `c` arbitrary fixed exponent, `n` existential per `c`; uniformity of the lower bound is over **all** arithmetic circuits of size `n^c`, with no depth, multilinearity, positivity, or constant-field restriction; level = the exact permanent polynomial (granularity 1 on its integer coefficients), not a modulo-p or approximate evaluation.

**Provenance.** Algebraic complexity theory and Valiant's VNP-completeness (Valiant 1979): `#3SAT` reduces *parsimoniously* to the 0/1 permanent (`CookLevin.SharpSAT_sharpPHard` instantiates this in our closure). Why this framework is a plausible source of a **non-relativizing** theorem: arithmetic circuit size is a *syntactic, code-level* measure of the polynomial `Perm_n` itself, independent of oracle queries; a proof separating `Perm_n` from all poly-size arithmetic circuits must exploit algebraic invariants (degree, multiplicity, representation theory, zeros) that an `FP^A` algorithm with PSPACE oracle gates cannot be reduced to. In particular the PSPACE oracle gives an `A`-oracle *Boolean* algorithm for the permanent, which converts to an `A`-oracle arithmetic circuit — so the lift `A1^A` is false in the PSPACE world; any proof of A1 must use structure destroyed by adjoining PSPACE oracle gates.

**Exact derivation into our lemmas.**
1. Suppose `hAbs` false, i.e. `SharpSAT ∈ FP` (`ValiantReceiptAbsence36` denied). By Cook–Levin parsimonious `#P`-completeness (`CookLevin.SharpSAT_sharpPHard`, used in `FrontierTierC46.exactCertShape_imp_sharpPEqFP43` :215), the 0/1 permanent is computable in polynomial time by a deterministic Turing machine.
2. Every polynomial-time Boolean machine `M` computing `Perm_n(0/1)` converts uniformly to an arithmetic circuit of size `poly(n)` over ℂ: encode Boolean gate `∧` as multiplication, `∨` as `x + y − xy`, `¬` as `1 − x`, and hardwire constants; since the circuit agrees with `Perm_n` on all `2^{n²}` 0/1 points, the resulting multilinear polynomial *is* `Perm_n` (multilinearization is exact on the Boolean cube). Hence `L_arith(Perm_n) ≤ n^c` for some fixed `c`.
3. A1 contradicts step 2, so `#3SAT ∉ FP` = `ValiantReceiptAbsence36` = `hAbs`. Substituting into `p_vs_NP_conditional45 hAbs hPP` (`FrontierTierC45.lean` :183-185) gives `P encCNF ≠ NP encCNF` once `hPP` is supplied. **No `hPP` used in the derivation of `hAbs`.**

**Oracle shadow test (relativized lift `A1^A`: no poly-size `A`-oracle arithmetic circuit computes `Perm_n`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `#P^A ⊆ FP^A` puts 0/1 `Perm^A` in `FP^A`; step 2 relativizes to poly-size `A`-oracle arithmetic circuits, killing "no poly-size `A`-oracle arithmetic circuit" (required non-relativization certificate) |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **SURVIVES (not decided by this world)** | The two-class separation does not settle the arithmetic circuit size of `Perm_n` with `A`-oracle gates; no clause of `A1^A` is forced false here |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `A1^A` is contradicted by the `Δ₂P`/`PP` incomparability |

**Closest known theorem + exact stop term.** Valiant's `#P`-completeness of the permanent gives the *conditional equivalence*; **Bürgisser–Ikenmeyer–Panova Thm 1.4 (BIP16)** (`papers/watson_symmetry_template_64.md` :246, quoted verbatim in `PROFILE-70` R9): `"If λ ⊢ nd ... If λ occurs in ℂ[Z_{n,m}], then λ also occurs in ℂ[Ω_n]. In particular, Conjecture 1.3 is false."` — this **rules out the occurrence-obstruction route** to `Perm_n ∉ Ω_m`. Known unconditional general lower bounds on `L_arith(Perm_n)` are far below superpolynomial (degree/Baur–Strassen-type bounds of order `n²` up to log factors); exponential lower bounds are known only for restricted models (noncommutative ABPs via Nisan 1991; constant-depth `ΣΠΣ` classes), which do not rule out general arithmetic circuits and hence do not force `hAbs`.

**P1–P10 coverage map:** P2 (escapes PSPACE-oracle diagonalization by algebraic code-level structure), P3 (non-algebrizing requirement: GCT/algebraic extensions face the algebrization barrier, AW Thm 3.16), P6 (multiplicity-faithful: permanent sums over all `n!` terms, never a unique witness), P10 (evades natural proofs by being a polynomial identity/circuit-size statement, not a Boolean property test); P1/P4/P5/P7/P8/P9 = 0 (A-side lower bound, no `P = NP` premise, no `2^(n−1)` threshold, no count-level `+1`).

**Price of the new ingredient (precise).** A polynomial-padding multiplicity/geometric obstruction that (a) is *not* an occurrence obstruction in `ℂ[Z_{n,m}]` (BIP16 forbids those for `n ≥ m²⁵`), (b) is valid for **general** arithmetic circuits, not just determinantal orbit closures or restricted depth/multilinear models, and (c) is provably non-algebrizing in the sense of Aaronson–Wigderson (no extension oracle `Ã` makes the invariant vanish). Equivalently: a new invariant of the permanent polynomial separating it from the closure of all `n^c`-size arithmetic circuit outputs at every fixed `c`.

---

### A2 `Explicit3CNFThresholdCircuitLB` — superpolynomial Boolean circuit lower bound for an explicit 3-CNF threshold family (`PP ⊄ P/poly` witnessed by `#SAT` thresholds)

**Family / dial:** `FAMILY A-II` (`ExplicitThresholdCircuitLowerBound`) / `d1 = (t_n = 2^(n−1), explicit 3-CNF threshold family, PP ⊄ P/poly witness)`.

**Exact statement.** Let `TH = {(φ, t) : φ a 3-CNF, #SAT(φ) ≥ t}` (equivalently the family `L_n = {φ : #SAT(φ) ≥ 2^{n−1}}` on `n`-variable 3-CNFs of polynomial size). There exists a polynomial-time constructible family of explicit instances `{(φ_n, t_n)}_{n≥1}` (with `φ_n` an explicit 3-CNF of length `poly(n)` and `t_n = 2^{n−1}` or another explicitly given integer) such that the Boolean circuit size of the language `{φ_n}` satisfies
`∀ c : ℕ, ∃ n : ℕ, size_C(L_n) > (|φ_n|)^c`.
Equivalently: **`PP ⊄ P/poly` witnessed by an explicit 3-CNF `#SAT` threshold family.** Quantifiers: `c` arbitrary, `n` existential per `c`; uniformity = the family `n ↦ (φ_n, t_n)` is polynomial-time constructible, while the lower bound quantifies over **all** nonuniform Boolean circuit families of size `(|φ_n|)^c`; level = the exact strict-majority threshold `2^{n−1} < #SAT(φ)` (`TieCert` boundary `2^{n−1}`, additive half-width `< 1/2`).

**Provenance.** Boolean circuit complexity and counting-class structure (Shannon 1949; Lupanov; Stockmeyer; Vinodchandran 2005; Razborov–Rudich natural-proofs barrier). Why non-relativizing: circuit size is a nonuniform structural property of the *explicit* 3-CNF threshold family; a PSPACE oracle collapses `#P^A ⊆ FP^A`, hence `PP^A ⊆ P^A ⊆ P^A/poly`, so the relativized lift `A2^A` is false in the PSPACE world; any proof must use explicit-structure information absent from an oracle transcript.

**Exact derivation into our lemmas.**
1. `{x : CNF ℕ × ℕ | x.2 ≤ SharpSAT x.1} ∈ PP (encProd encCNF encNat)` by `setOf_le_mem_PP` (used in `FrontierTierC46.pPEqP43_imp_exists_halfCertShape` :381-383). The explicit family `L_n` is a polynomial-time many-one reduction of this threshold language restricted to `n`-variable 3-CNFs, so `L = ⋃_n L_n ∈ PP`.
2. A2 says `L ∉ P/poly`, hence `PP ⊄ P/poly`. Since `P ⊆ P/poly`, `PP ≠ P`.
3. By `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (`FrontierTierC45.lean` :122-126) contrapositive, `#P ≠ FP`, i.e. `SharpPEqFP43` fails.
4. If `#3SAT ∈ FP`, Cook–Levin parsimonious `#P`-completeness (`CookLevin.SharpSAT_sharpPHard`) would give `#P ⊆ FP`, contradiction. Hence `hAbs : ValiantReceiptAbsence36`. (Note: A2 is strictly stronger than `hAbs` — it yields `PP ⊄ P` and `PP ⊄ P/poly`.)

**Oracle shadow test (`A2^A`: an explicit 3-CNF threshold family with superpolynomial `A`-oracle circuit size).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `PP^A ⊆ FP^A ⊆ P^A/poly`: the clause `size_{C^A}(L_n^A) > (|φ_n|)^c` fails for all `c` (required non-relativization certificate) |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **SURVIVES (not decided by this world)** | The two-class separation `PP^A ≠ P^A` does not decide whether the explicit threshold family has polynomial-size `A`-oracle circuits; no clause forced false |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | Incomparability of `Δ₂P^A` and `PP^A` says nothing about `PP^A` vs `P^A/poly` for this family |

**Closest known theorem + exact stop term.** Vinodchandran's dichotomy (`PROFILE-70` R2): `"Theorem 1 One of the following holds: (a) PP ⊄ P/poly. (b) For any integer k, MA ⊄ SIZE(n^k)."` plus `"Corollary 2 (Main Result) For any integer k, PP ⊄ SIZE(n^k)."` The **exact stop term** is the quantifier order `∀k ∃L_k ∈ PP, L_k ∉ SIZE(n^k)` versus the required `∃L ∀p, L ∉ SIZE(p)` with an *explicit 3-CNF threshold* witness; branch (a) needs the missing hypothesis `∃ k, MA ⊆ SIZE(n^k)`. Fixed-k `PP ⊄ SIZE(n^k)` **algebrizes** and is refuted as a superpolynomial route by Aaronson's oracle `PP^A` linear-size circuits (AW Thm 3.16, `PROFILE-70` S4); natural proofs (RR94) block a large/useful constructive property under OWFs.

**P1–P10 coverage map:** P2, P3, P6, P10 (as A1) plus P4 (the exact `2^(n−1)` strict-majority level with `TieCert` is the witnessed threshold); P1/P5/P7/P8/P9 = 0 (no `P = NP` premise or upper-bound transform; the price is paid by nonuniform circuit size, not by uniform `q1/q2` actions).

**Price of the new ingredient (precise).** An **explicit** 3-CNF threshold family whose exact sign at `2^{n−1}` cannot be captured by any polynomial-size nonuniform circuit, proved by a technique that is simultaneously non-algebrizing (survives AW Thm 3.16's extension-oracle obstruction) and non-natural (evades Razborov–Rudich under OWFs), and which bridges Vinodchandran's `∀k ∃L_k` quantifier order to `∃L ∀p` with an explicit uniform generator. Fractional measure guidance (`81/16`, density, dual weights) is search only ([B]) and cannot pay this price.

---

### A3 `Mod3PermanentCircuitLB` — superpolynomial Boolean circuit lower bound for the 0/1 permanent modulo 3 (`Mod₃P ⊄ P/poly` via `Perm mod 3`)

**Family / dial:** `FAMILY A-I` (`CountingHardnessLowerBound`) / `d2 = (Perm, 𝔽₃ residue, finite-field rank/degree invariant, Boolean circuit size)`.

**Exact statement.** Let `f_n : {0,1}^{n²} → 𝔽₃` be `f_n(A) = Perm(A) mod 3` (the permanent of an `n × n` 0/1 matrix reduced modulo 3), viewed as a Boolean function of its `n²` entries via the three-valued output encoded in two bits. Then
`∀ c : ℕ, ∃ n : ℕ, size_C(f_n) > n^c`.
Quantifiers: `c` arbitrary, `n` existential per `c`; the lower bound quantifies over **all** polynomial-size Boolean circuits (no depth/Mod₃-gate/AC⁰ restriction); level = exact residue in `𝔽₃` (granularity 1 modulo 3), not an approximation.

**Provenance.** Finite-field algebraic counting (`Mod_pP`, Barrington–Tardos–Thaler; Toda's modular counting hierarchy; polynomial method over 𝔽₃). Why non-relativizing: the lower bound is on a *fixed* finite-field polynomial evaluation of an explicit 0/1 matrix function; the PSPACE oracle computes the exact integer permanent in `FP^A`, hence also `Perm mod 3` in `FP^A` and poly-size `A`-oracle circuits, so `A3^A` is falsified in the PSPACE world. This is a distinct mathematical object and a distinct lower-bound target from A1 (integer permanent against *arithmetic* circuits over ℂ) and A2 (3-CNF threshold against Boolean circuits).

**Exact derivation into our lemmas.**
1. Assume `#3SAT ∈ FP`. By Cook–Levin parsimonious `#P`-completeness (`CookLevin.SharpSAT_sharpPHard`), the exact integer `Perm(A)` is computable in polynomial time for every 0/1 matrix `A`.
2. Reducing the exact integer modulo 3 is polynomial-time (indeed linear in the output length), so `Perm(A) mod 3 = f_n(A)` is computable in polynomial time, hence by polynomial-size Boolean circuits (`FP ⊆ P/poly`).
3. A3 contradicts step 2: `f_n ∉ FP`, and by step 1's contrapositive `#3SAT ∉ FP` = `ValiantReceiptAbsence36` = `hAbs`. Derivation uses only the *mod-3* shadow of the count and is therefore potentially provable by finite-field methods that never touch the exact integer count.

**Oracle shadow test (`A3^A`: no poly-size `A`-oracle Boolean circuit computes `Perm mod 3`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `Perm^A ∈ FP^A` ⇒ `Perm^A mod 3 ∈ FP^A` ⇒ poly-size `A`-oracle circuits; clause `size_{C^A}(f_n^A) > n^c` fails (required non-relativization certificate) |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **SURVIVES (not decided by this world)** | `PP^A ≠ P^A` does not decide `Mod₃P^A` vs `P^A/poly` |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `A3^A` is contradicted |

**Closest known theorem + exact stop term.** Razborov–Smolensky superpolynomial `AC⁰[p]` lower bounds for `MOD_q` (`q ≠ p`) and Toda's `PH ⊆ P^{Mod_pP}` / `Mod_pP`-completeness of `Perm mod p` (p ≥ 3). **Exact stop term:** the Razborov–Smolensky bound is confined to *constant-depth* circuits with `MOD_p` gates and gives nothing against general Boolean circuits; no superpolynomial lower bound for `Mod₃P` against `P/poly` is known (it would imply `Mod₃P ⊄ P/poly`, itself a long-standing open problem).

**P1–P10 coverage map:** P2, P3, P6, P10; P4 = 0 (mod-3 residue, not the exact `2^(n−1)` sign boundary); P1/P5/P7/P8/P9 = 0.

**Price of the new ingredient (precise).** A general-circuit lower bound for a `Mod₃P`-complete function over `𝔽₃`: a new finite-field invariant (e.g. a degree/rank/multiplicity obstruction for the multilinear `𝔽₃`-representation of `Perm mod 3`) valid against **unbounded-depth** Boolean circuits, escaping both the Razborov–Smolensky constant-depth scope and the algebrization barrier.

---

### A4 `ExactPartitionFunctionHardness` — exact evaluation of the hard-core / Ising partition function on bounded-degree graphs is not in FP

**Family / dial:** `FAMILY A-I` (`CountingHardnessLowerBound`) / `d3 = (hard-core/Ising Z_G(λ) on Δ-bounded graphs, explicit λ > λ_c(Δ), analytic zero-locus structure, uniform FP time)`.

**Exact statement.** Fix an explicit algebraic activity `λ > λ_c(Δ)` (e.g. the hard-core model on maximum degree `Δ = 3` graphs, or an explicit rational point of the Ising/partition-function parameter where exact evaluation is `#P`-hard: Provan–Ball 1983; Goldberg–Jerrum; Sly, published-statement grade). Let `Z_G(λ) = Σ_{I independent in G} λ^{|I|}` (resp. the corresponding Ising partition function). Then for every deterministic Turing machine `M` running in polynomial time `p(|G|)` there exists a polynomial-time constructible `Δ`-bounded graph `G_M` (constructed uniformly from the code of `M`) with
`M(G_M) ≠ Z_{G_M}(λ)`.
Equivalently: **`Z(λ) ∉ FP` on `Δ`-bounded graphs**; no restriction to approximation (which has a different dichotomy, Weitz/Sly) and no multiplicative error allowance (B1/C1: granularity 1 on the exact integer/rational partition function).

**Provenance.** Analytic combinatorics and statistical mechanics of partition functions (Lee–Yang zeros; Provan–Ball; Goldberg–Jerrum; Sly), composed with counting reductions. Why a plausible source of a **non-relativizing** theorem: a lower bound could come from the *analytic structure* of the zero locus / phase transition of `Z_G(λ)` for explicit bounded-degree lattice graphs — structure that a PSPACE oracle (`#P^A ⊆ FP^A`) trivially erases, so `A4^A` is falsified in the PSPACE world. It is a distinct mathematical statement from A1/A2/A3 (different object: a graph partition function, not the permanent or a 3-CNF threshold).

**Exact derivation into our lemmas.**
1. At the stated point `λ`, exact evaluation of `Z_G(λ)` on `Δ`-bounded graphs is `#P`-hard under polynomial-time counting reductions (`#3SAT ≤_p Z`): there is a deterministic polynomial-time map `g ↦ G_g` with `Z_{G_g}(λ) = c(g) · #SAT(g)` for an explicitly computable nonzero factor `c(g)` (published-statement grade, no kernel receipt here).
2. If `Z(λ) ∈ FP`, then `#SAT ∈ FP` by composing with `g` and dividing by `c(g)`; by `CookLevin.SharpSAT_sharpPHard`, `#P ⊆ FP`, contradicting `ValiantReceiptAbsence36`.
3. Contrapositive: A4 (`Z(λ) ∉ FP`) ⇒ `#3SAT ∉ FP` = `hAbs` → `p_vs_NP_conditional45`.

**Oracle shadow test (`A4^A`: no poly-time `A`-oracle algorithm computes `Z_G(λ)` exactly on `Δ`-bounded graphs).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `Z^A ∈ #P^A ⊆ FP^A`: the clause `M^A(G_M) ≠ Z_{G_M}(λ)` fails for the `A`-oracle machine simulating exact counting (required non-relativization certificate) |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **SURVIVES (not decided by this world)** | The two-class separation does not decide exact partition-function evaluability with `A`-oracle machines |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `A4^A` contradicted |

**Closest known theorem + exact stop term.** Exact `#P`-hardness of the partition function at specific parameters (Provan–Ball; Goldberg–Jerrum; Sly) and the sharp approximation threshold `λ_c(Δ)` (Weitz for uniqueness; Sly for inapproximability in the non-uniqueness regime). **Exact stop term:** approximation hardness (even `1/6`-error or multiplicative `(1+ε)` in the non-uniqueness regime) is **not** exact granularity-1 hardness (B1/C1), and `#P`-hardness is a *conditional* reduction, not an unconditional lower bound; no unconditional `Z ∉ FP` theorem exists.

**P1–P10 coverage map:** P2, P6, P10; P3/P4 partial (analytic/algebraic structure must be non-algebrizing, exactness at granularity 1); P1/P5/P7/P8/P9 = 0.

**Price of the new ingredient (precise).** An **unconditional** lower bound on exact evaluation of an explicit sequence of partition functions `Z_{L_n}(λ)` on fixed bounded-degree lattices, e.g. via a theorem forcing exponential-time growth of the exact integer/rational value's circuit/algorithmic description from the analytic zero structure — not from an approximation gap and not from `#P`-completeness alone.

---

## 2. SLOT B — concrete candidate structural theorems whose proof would force `hPP : PEqNP40 → PPEqP43` (`P = NP ⇒ PP = P`)

**Slot verdict rule (B73 B1/B5/B6):** each candidate must be an independently meaningful structural statement whose proof, combined with `P = NP` (`PEqNP40`) and our proved/cited lemmas, yields `PPEqP43` (equivalently `∃ k, HalfCertShape k` via `halfCertShape_iff_PPEqP43`, `FrontierTierC46.lean` :399-403), and whose relativized lift is **falsified in the folklore oracle world** `P^A = NP^A, PP^A ≠ P^A` (since `P^A = NP^A` makes the antecedent true and `PP^A = P^A` false, any relativizing proof of the implication is impossible). All 4 candidates below pass as *proposals*; `REACHABILITY = 0` for all.

#### Family organization of SLOT B (shared templates + dials; no new candidates beyond B73)

**FAMILY B-I — `CountingLayerCollapseFromPEqNP` (intermediate-class collapse target class).** Members: **B1 (d1)**, **B2 (d2)**, **B3 (d3)**.
- **Common template (explicit slots/bonds):** let `C_θ` be a complexity class satisfying `P ⊆ C_θ ⊆ PP` unconditionally and `C_θ ⊆ P` under `P = NP`, whose characteristic measure `m_θ` preserves the exact sign of `2^n − 2·#SAT(C)` at `2^(n−1)`. **Template theorem:** `PEqNP40 ⇒ PP ⊆ C_θ`. **Actors:** `PP`, `C_θ`, `code(D)` of a polynomial-time SAT decider. **Currency:** `[actions]` verifier/algorithm time, `[bits]` description/messages, `[precision]` bounded error with sign-exactness at `2^(n−1)` (`TieCert`), `[sign_collisions]` = 0 downstream (C5). **Anchor:** `PEqNP40`, `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45`, `halfCertShape_iff_PPEqP43`, `FrontierTierC46` :399-403. **Quantifier pattern:** `∀ L ∈ PP, ∀ x, ∃` polynomial-time `C_θ`-witness/computation given `code(D)`. **Cost/precision clause:** only `P = NP` premise (C10); granularity 1 at the exact half (C2/C15); fixed degree `k` via `computableInPolyTime_iff_exists_polyDeg`. **Oracle-defeating clause:** lift falsified in folklore oracle (`P^A = NP^A`, `C_θ^A = P^A`, `PP^A ≠ P^A`), code-level non-black-box (C14), `TP` at every quotient (C5). **Derivation bond:** `PP ⊆ C_θ ⊆ P ⇒ PPEqP43`.
- **DIAL parameter:** `θ = (intermediate class C_θ, sign-preserving measure m_θ, non-relativizing collapse machinery)`. **Discrete dial values instantiated within B73:** `d1 = (Δ₂P = P^{NP}, deterministic NP-oracle computation, LFKN/GS/KL circuit-collapse machinery)` → **B1**; `d2 = (BPP, bounded-error randomized amplification, derandomization/covering machinery)` → **B2**; `d3 = (AM, constant-round public-coin interactive proof, LFKN/GS arithmetization)` → **B3**.

**FAMILY B-II — `ExactEqualityBridgeCollapse` (exact-count bridge predicate class).** Member: **B4 (d1)**.
- **Common template (explicit slots/bonds):** let `EQ_θ` be an exact-count bridge predicate on pairs of `#SAT` instances (equality, threshold tie, or count-level shift) with `PP ⊆ P^{EQ_θ}` unconditionally. **Template theorem:** `PEqNP40 ⇒ EQ_θ ∈ P` (equivalently `C_=P = P` for `θ = EQ`). **Actors:** `EQ_θ`, `C_=P`, `code(D)`. **Currency:** `[actions]` polynomial-time decision, `[count]` exact integer equality (granularity 1), `[bits]` pair description. **Anchor:** `PP ⊆ P^{C_=P}` (ledger L8), `TieCert` (`FrontierTierC46.lean` :261-271), `halfCertShape_iff_PPEqP43`. **Quantifier pattern:** `∀ C, C', ∃` poly-time decision of `EQ_θ(C, C')` given `code(D)`. **Cost/precision clause:** zero additive slack; no `2^n` truth-table or `2^n` nonmonotone `EQ`-query enumeration (Theorem 58.2; room-60 `256 > 168` at `half(8)`). **Oracle-defeating clause:** lift falsified in folklore oracle (`EQ_θ^A ∈ P^A ⇒ C_=P^A = P^A ⇒ PP^A ⊆ P^A`), code-level non-black-box (C14). **Derivation bond:** `EQ_θ ∈ P ⇒ C_=P = P ⇒ PP ⊆ P^P = P ⇒ PPEqP43`, plus direct `TieCert` at `2^(n−1)`.
- **DIAL parameter:** `θ = (exact-count bridge predicate EQ_θ, bridge class, reduction machinery)`. **Discrete dial value instantiated within B73:** `d1 = (EQ = {⟨C,C'⟩ : SharpSAT C = SharpSAT C'}, C_=P, PP ⊆ P^{C_=P})` → **B4**.

### B1 `NPPolyImpliesPPInDelta2` — non-relativizing collapse of `PP` into `Δ₂P` under `NP ⊆ P/poly`

**Family / dial:** `FAMILY B-I` (`CountingLayerCollapseFromPEqNP`) / `d1 = (C_θ = Δ₂P = P^{NP}, NP-oracle deterministic measure, LFKN/GS/KL machinery)`.

**Exact statement.** For every polynomial-time decidable encoding `enc` (in particular `encCNF`),
`NP enc ⊆ P/poly ⇒ PP enc ⊆ P^{NP enc}` (i.e. `PP ⊆ Δ₂P`).
Quantifiers: `enc` universally quantified over standard encodings; the premise is *nonuniform* `NP ⊆ P/poly` (weaker than `P = NP`), the conclusion is *uniform* deterministic polynomial time with an `NP` oracle (not `NP/poly` or advice); level = all `PP` languages, including the exact strict-majority `2^{n−1} < #SAT(C)` of `NonRelativizingSignPreservingUpperBond56` (`FrontierTierC46.lean` :518-522).

**Provenance.** Non-relativizing interactive-proof and circuit-collapse theory: Karp–Lipton (1980), LFKN (1991), Goldwasser–Sipser (1989: `NP ⊆ P/poly ⇒ AM = NP`), Russell–Sundaram (`S₂P`). Why non-relativizing: GS/LFKN/KL use the *circuit description* of the small NP witness/circuit and are the classical examples of theorems that fail under relativization; in the folklore oracle `P^A = NP^A` gives `NP^A ⊆ P^A/poly` (true antecedent) while `P^{NP^A} = P^{P^A} = P^A` and `PP^A ≠ P^A` (false consequent), so `B1^A` is falsified.

**Exact derivation into our lemmas.**
1. `PEqNP40` (`P = NP`) ⇒ `NP encCNF ⊆ P ⊆ P/poly`.
2. B1 ⇒ `PP ⊆ P^{NP}`. Under `P = NP`, `P^{NP} = P^{P} = P`, hence `PP ⊆ P`.
3. `P ⊆ PP` unconditionally, so `PP = P` = `PPEqP43` = `hPP`. Equivalently, via `leg45_iff_NPSubsetP_imp_PPSubsetP45` (`FrontierTierC45.lean` :216-219), B1 supplies the missing non-relativizing `NP ⊆ P ⇒ PP ⊆ P` leg; `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` then yields `#P = FP` and `∃ k, HalfCertShape k` (`halfCertShape_iff_PPEqP43`), with `TieCert` at `2^{n−1}`. Substitution into `p_vs_NP_conditional45 hAbs hPP` is exact.

**Oracle shadow test (`B1^A`: `NP^A ⊆ P^A/poly ⇒ PP^A ⊆ P^{NP^A}`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **SURVIVES (not decided by this world)** | `PP^A ⊆ FP^A ⊆ P^A ⊆ P^{NP^A}`; the implication holds here by counting, not by the candidate's non-relativizing ingredient |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | Antecedent `NP^A ⊆ P^A/poly` holds; consequent fails since `P^{NP^A} = P^{P^A} = P^A` and `PP^A ⊄ P^A` (required non-relativization certificate; this is also why `hPP` cannot relativize) |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | `Δ₂P^A ⊄ PP^A` is the *opposite* inclusion from B1's consequent `PP^A ⊆ Δ₂P^A`; both can fail/ hold independently, no clause forced false |

**Closest known theorem + exact stop term.** Goldwasser–Sipser `NP ⊆ P/poly ⇒ AM = NP`; Karp–Lipton `NP ⊆ P/poly ⇒ PH` collapses; Toda `PH ⊆ P^{#P}`; `AM ⊆ PP`. **Exact stop term:** every known non-relativizing collapse from `NP ⊆ P/poly` stops at `AM`, `S₂P`, or a constant level of `PH` — **never at `PP`**; even under the stronger `P = NP`, `PP ⊆ P` is open (Arora–Barak Ex 17.5, quoted in `PROFILE-70` R7: `"Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time."`). `P^{#P}` remains the standard upper bound; `PP ⊆ Δ₂P` is not known.

**P1–P10 coverage map:** P1 (falsified in folklore world = non-relativizing), P4 (yields exact-half `TieCert` via `halfCertShape_iff_PPEqP43`), P7 (premise only `NP ⊆ P/poly`, no hardness/advice), P8 (would have to preserve the strict-majority sign through the collapse); P2/P3/P5/P6/P9/P10 = 0 (no lower bound, no explicit cost index `k`, no count-level `+1` operator).

**Price of the new ingredient (precise).** A **counting-level Goldwasser–Sipser/LFKN theorem**: an arithmetization of the `PP` (unbounded-error, exponentially biased) acceptance probability into a non-relativizing collapse that uses the *code* of the polynomial-size NP circuits non-black-box, while preserving the **exact sign** of `2^n − 2·#SAT(C)` at `2^{n−1}` (P4/P8). Bounded-error AM simulation is insufficient: the bias gap `1/6` corresponds to a count gap `Θ(2^n)`, which destroys the `< 1/2` boundary.

---

### B2 `PeqNPImpliesPPSubsetBPP` — unbounded-error randomized computation collapses to bounded-error under `P = NP` (`PP ⊆ BPP`)

**Family / dial:** `FAMILY B-I` (`CountingLayerCollapseFromPEqNP`) / `d2 = (C_θ = BPP, bounded-error amplification measure, derandomization/covering machinery)`.

**Exact statement.** `PEqNP40 ⇒ PP ⊆ BPP`, stated explicitly: if `SAT ∈ P` (uniform, arbitrary polynomial-size circuits, `encCNF`), then every language `L ∈ PP` has a polynomial-time randomized algorithm with **bounded error ≤ 1/3** on every input. Equivalently, `P = NP ⇒ PP = BPP`. Quantifiers: universal over `PP` languages and inputs; error bound `1/3` fixed (bounded error), as opposed to `PP`'s unbounded error `1/2 − 2^{−poly(n)}`; level = exact sign of the weighted sum at the half (no approximation of the count itself).

**Provenance.** Derandomization and randomized complexity (Sipser 1982; Gács; Lautemann `BPP ⊆ Σ₂P ∩ Π₂P`; `BPP_eq_P_of_NP_subset_P` banked in cslib, `PROFILE-70` :233). Why non-relativizing: `P^A = NP^A ⇒ BPP^A ⊆ Σ₂^{A} = P^A`, so `BPP^A = P^A` in the folklore oracle while `PP^A ≠ P^A`; hence `B2^A` is falsified there, and any proof must be non-relativizing.

**Exact derivation into our lemmas.**
1. `PEqNP40` (`P = NP`) plus cslib `BPP_eq_P_of_NP_subset_P` (`PROFILE-70` :233) gives `BPP = P`.
2. B2 gives `PP ⊆ BPP = P`; with `P ⊆ PP`, `PPEqP43` = `hPP`, then `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` and `halfCertShape_iff_PPEqP43` as in B1.

**Oracle shadow test (`B2^A`: `P^A = NP^A ⇒ PP^A ⊆ BPP^A`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **SURVIVES (not decided by this world)** | `PP^A ⊆ FP^A = P^A = BPP^A`; holds trivially by counting, not by B2's new ingredient |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `BPP^A ⊆ Σ₂^{A} = P^A` (relativized Lautemann + PH collapse), so `BPP^A = P^A`; clause `PP^A ⊆ BPP^A` would force `PP^A = P^A`, contradicting the world (required non-relativization certificate) |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `B2^A` forced false by `Δ₂P^A ⊄ PP^A` |

**Closest known theorem + exact stop term.** `BPP ⊆ Σ₂P ∩ Π₂P` (Lautemann), `BPP = P` under `P = NP` (banked cslib), and `PP ⊆ PSPACE`. **Exact stop term:** bounded-error derandomization under `P = NP` is classical and relativizing; `PP ⊆ BPP` (even conditioned on `P = NP`) is not known, and folklore/PSPACE oracles separate `PP^A` from `P^A = BPP^A`. No theorem converts an exponentially small *unbounded-error* bias `2^{−poly(n)}` into bounded error `1/3` without computing the exact count.

**P1–P10 coverage map:** P1, P4, P7, P8 (as B1); P5/P6 = partial (must stay within polynomial actions and preserve multiplicity, not average it away); P2/P3/P9/P10 = 0.

**Price of the new ingredient (precise).** A **sign-exact unbounded-to-bounded-error derandomization**: given only the code of a polynomial-time SAT decider, amplify the exponentially small bias of a `PP` acceptance probability to a constant gap **without** evaluating the underlying count and **without** losing the exact sign at `2^{n−1}` (P4/P8). In effect terms: a uniform, code-level, multiplicity-faithful concentration/amplification theorem that relativizing PRG/hitting-set constructions cannot supply (room 55 `HitLaw h ≥ 2^{m−1}`, `MajLaw H = U, h = 2^m`: 65,805 proper `H`, 0 violations).

---

### B3 `PeqNPImpliesPPSubsetAM` — collapse of `PP` into Arthur–Merlin games under `P = NP` (`PP ⊆ AM`)

**Family / dial:** `FAMILY B-I` (`CountingLayerCollapseFromPEqNP`) / `d3 = (C_θ = AM, constant-round public-coin measure, LFKN/GS arithmetization machinery)`.

**Exact statement.** `PEqNP40 ⇒ PP ⊆ AM`, i.e. if `SAT ∈ P` then every `PP` language admits a constant-round public-coin interactive proof with a **deterministic polynomial-time verifier** and bounded error `1/3`. Quantifiers: universal over `PP` languages/inputs; fixed (constant) number of rounds and bounded error; level = `PP`'s exact-majority semantics, no multiplicative count approximation.

**Provenance.** Interactive proof systems (Goldwasser–Sipser 1989; LFKN 1991; Shamir `IP = PSPACE`; `AM ⊆ PH`, `NP ⊆ AM`). Why non-relativizing: under folklore oracle `P^A = NP^A ⇒ PH^A = P^A ⇒ AM^A ⊆ P^A` and `NP^A ⊆ AM^A`, so `AM^A = P^A`, while `PP^A ≠ P^A` falsifies `B3^A` there.

**Exact derivation into our lemmas.**
1. `P = NP ⇒ PH = P` (banked cslib `PH_eq_P_of_NP_subset_P`, `PROFILE-70` :233); since `AM ⊆ PH`, `AM ⊆ P`; with `NP ⊆ AM`, `AM = P`.
2. B3 gives `PP ⊆ AM = P`, hence `PPEqP43` = `hPP`, then Lemma 17.7 / `halfCertShape_iff_PPEqP43` as in B1.

**Oracle shadow test (`B3^A`: `P^A = NP^A ⇒ PP^A ⊆ AM^A`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **SURVIVES (not decided by this world)** | `PP^A ⊆ FP^A = P^A = AM^A`; holds by counting, not by B3's ingredient |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `AM^A = P^A` (from `P^A = NP^A ⇒ PH^A = P^A`); clause `PP^A ⊆ AM^A` forces `PP^A = P^A`, contradiction (required non-relativization certificate) |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `B3^A` forced false |

**Closest known theorem + exact stop term.** `AM ⊆ PH`, `AM = NP` under `NP ⊆ P/poly` (Goldwasser–Sipser), `PP ⊆ IP = PSPACE` (Shamir), `AM ⊆ PP` (opposite direction). **Exact stop term:** LFKN/GS arithmetization handles `PH` via *sumcheck over a low-degree polynomial with a bounded-error verifier*; it stops exactly at the `PP` boundary because `PP`'s acceptance probability is an exponentially biased unbounded-error sum whose sign at `2^{n−1}` is not accessible to sumcheck's multiplicative-error analysis. `PP ⊆ AM` is not known even under `P = NP`.

**P1–P10 coverage map:** P1, P4, P7, P8; P6 partial (interactive proof must preserve exact count multiplicity, not isolate a unique witness as in VV/MVV, room 70 R4/R5); P2/P3/P5/P9/P10 = 0.

**Price of the new ingredient (precise).** A **PP-analogue of LFKN/GS**: a constant-round public-coin protocol with deterministic verifier whose soundness/completeness hinges on the exact *sign* of a `2^n`-term weighted sum, using the code of the NP decider non-black-box. The missing mathematical step is a low-degree/arithmetization certificate that is **sign-exact at additive half-width `< 1/2`** (not merely `(1+ε)`-multiplicative) and does not relativize (P1/P4/P8).

---

### B4 `CeqPEqP` — collapse of exact counting equality `C_=P` to `P` under `P = NP`

**Family / dial:** `FAMILY B-II` (`ExactEqualityBridgeCollapse`) / `d1 = (EQ_θ = EQ, bridge class C_=P, PP ⊆ P^{C_=P})`.

**Exact statement.** Let `EQ = {⟨C, C'⟩ : SharpSAT C = SharpSAT C'}` (the `C_=P`-complete exact-equality language for `#SAT` counts). Then
`PEqNP40 ⇒ EQ ∈ P` (equivalently `C_=P = P`).
Quantifiers: universal over pairs of arbitrary poly-size 3-CNFs / Boolean circuits `C, C'`; the algorithm is deterministic polynomial time in `|C| + |C'|`, uniform, with no advice, no multiplicative slack, and **exact integer equality** (granularity 1), no bound on the number of satisfying assignments other than the trivial `2^n`.

**Provenance.** Counting complexity and exact-counting classes (`C_=P`, `EQ`, `PP ⊆ P^{C_=P}`; room 70's `EQ ∈ NP ⇒ PP ⊆ NP` explicit NO-MATCH; `watson_exact_count_certificates_60.md` :382). Why non-relativizing: under folklore oracle `P^A = NP^A` but `PP^A ≠ P^A`, and `PP^A ⊆ P^{C_=P^A}`; if `C_=P^A = P^A` then `PP^A ⊆ P^A`, contradiction. Hence `B4^A` is falsified in the folklore world.

**Exact derivation into our lemmas.**
1. `PP ⊆ P^{C_=P}` (ledger L8, published-statement grade; `EQ` is `C_=P`-complete under polynomial-time many-one reductions).
2. B4 under `PEqNP40` gives `C_=P = P`, hence `PP ⊆ P^P = P`, i.e. `PPEqP43` = `hPP`; Lemma 17.7 and `halfCertShape_iff_PPEqP43` complete the substitution into `p_vs_NP_conditional45`.
3. Equivalently, `EQ ∈ P` yields `TieCert` (`FrontierTierC46.lean` :261-271) for `q = 2^{n−1}` directly: decide `#SAT(C) = 2^{n−1}` by an `EQ` query against a canonical 3-CNF with exactly `2^{n−1}` satisfying assignments, resolving the exact half without additive slack.

**Oracle shadow test (`B4^A`: `P^A = NP^A ⇒ EQ^A ∈ P^A`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **SURVIVES (not decided by this world)** | `EQ^A ∈ FP^A` by exact counting; holds trivially, not by B4's new ingredient |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `PP^A ⊆ P^{C_=P^A}`; `EQ^A ∈ P^A` ⇒ `C_=P^A = P^A` ⇒ `PP^A ⊆ P^A`, contradicting `PP^A ≠ P^A` (required non-relativization certificate) |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `B4^A` forced false |

**Closest known theorem + exact stop term.** `EQ ∈ C_=P`, `PP ⊆ P^{C_=P}`; `EQ ∈ NP ⇒ PP ⊆ NP` is a **hypothesis**, not a theorem (room 60 `INERTNESS-CircularBridge60`, `INERTNESS-EqToThresholdBridge60`); exact prices: `2^n` nonmonotone `EQ` queries vs `n+1` threshold queries (`64 vs 7` at `n=6`, `256 vs 9` at `n=8`); `M54-D` `2^n` `EQ` queries (`256 > 168` at `half(8)`). **Exact stop term:** no polynomial-time (or polynomial-many-query) reduction from exact count *equality* to `SAT` decision is known, even with `P = NP`; `C_=P` is not known to collapse to `P` or `NP` under `P = NP`.

**P1–P10 coverage map:** P1, P4 (exact `TieCert` equality), P7, P8; P9 (an exact-equality oracle at `2^{n−1}` supplies the count-level sign discrimination that `CountLevelNegation67` asks for, without tabulating `2^n` coordinates); P2/P3/P5/P6/P10 = 0.

**Price of the new ingredient (precise).** A **uniform, code-level equality-to-decision reduction**: given `code(D)` of a polynomial-time SAT decider and two arbitrary poly-size circuits `C, C'`, decide `SharpSAT C = SharpSAT C'` in polynomial time with **zero** additive slack and **zero** full-truth-table enumeration — beating the room-60 `2^n` nonmonotone-`EQ`-query floor and room-58 Theorem 58.2's `≥ N` action bound by using the *code* of `D` non-relativizingly. This is not a new definition of `EQ`; it is a new mathematical reduction theorem whose existence is currently unproved.

---

## 3. SLOT C — concrete candidate structural theorems whose proof would force `P encCNF ≠ NP encCNF` directly (without `hAbs` or `hPP` as an intermediate)

**Slot verdict rule (B73 B1/B5/B6):** a direct proof of `P ≠ NP` must be non-relativizing because the folklore oracle satisfies `P^A = NP^A`; hence **every** SLOT C candidate's relativized lift is falsified in the folklore world (and, for C1/C2/C3/C4, in the PSPACE world as well). None uses `hAbs` or `hPP` as a proof step; where a consequence `P ≠ NP ⇒ #3SAT ∉ FP` holds via `sharpPSubsetFP40_imp_pEqNP40`, that is a *post-hoc entailment*, not a proof input.

#### Family organization of SLOT C (shared templates + dials; no new candidates beyond B73)

**FAMILY C-I — `ProofAndHierarchySeparation` (constant-level separation substrate).** Members: **C1 (d1)**, **C2 (d2)**, **C3 (d3)**.
- **Common template (explicit slots/bonds):** let `(X_θ, Y_θ)` be a pair of complexity classes with `X_θ ⊆ Y_θ` or `Y_θ ⊆ X_θ` such that `P = NP` forces `X_θ = Y_θ` through a named collapse lemma. **Template theorem:** `X_θ ≠ Y_θ` (unconditional, non-relativizing). **Actors:** `X_θ`, `Y_θ`, the collapse lemma. **Currency:** `[bits]` proof/witness/transcript length, `[actions]` verifier/decider time. **Anchor:** `PH_eq_P_of_NP_subset_P`, Cook–Reckhow 1979, Goldwasser–Sipser 1989, `P` complement-closed. **Quantifier pattern:** `∃ L, ∀` polynomial-time reducers/deciders. **Cost/precision clause:** no oracle, no advice, no hardness premise; unconditional (C10/C16). **Oracle-defeating clause:** lift falsified in **both** PSPACE and folklore oracle worlds (C1/C2/C3 of §10), so no relativizing or algebrizing separation suffices (C7). **Derivation bond:** `X_θ ≠ Y_θ ⇒ (P = NP ⇒ X_θ = Y_θ) false ⇒ P encCNF ≠ NP encCNF` directly.
- **DIAL parameter:** `θ = (separation substrate, level/classes (X_θ, Y_θ), collapse lemma)`. **Discrete dial values instantiated within B73:** `d1 = (proof complexity, (NP, coNP), Cook–Reckhow + P complement-closed)` → **C1**; `d2 = (polynomial hierarchy, (Σ₂P, Π₂P), PH_eq_P_of_NP_subset_P)` → **C2**; `d3 = (interactive proofs, (NP, AM), AM ⊆ PH + PH_eq_P_of_NP_subset_P)` → **C3**.

**FAMILY C-II — `AverageCaseHardnessExistence` (explicit one-way/inversion hardness class).** Member: **C4 (d1)**.
- **Common template (explicit slots/bonds):** let `f_θ ∈ FP` be an explicit length-preserving functional with average-case inversion predicate `Inv_θ(A, n) = Pr_x[f_θ(A(f_θ(x))) = f_θ(x)]`. **Template theorem:** `∃ f_θ ∈ FP, ∀ A ∈ FP, ∀ p, ∃ n₀, ∀ n ≥ n₀, Inv_θ(A, n) < 1/p(n)`. **Actors:** `f_θ`, polynomial-time inverters. **Currency:** `[bits]` input/output/inverter description, `[actions]` inversion time, `[precision]` negligible success probability. **Anchor:** `P = NP ⇒ FP = FNP` search-to-decision self-reducibility. **Quantifier pattern:** `∃ f_θ ∀ A ∀ p ∃ n₀ ∀ n`. **Cost/precision clause:** unconditional existence, zero hardness premise (C10/C17). **Oracle-defeating clause:** lift falsified in PSPACE and folklore worlds (`P^A = NP^A ⇒ FP^A = FNP^A`), non-natural worst-case-to-average-case (C8). **Derivation bond:** `f_θ` OWF ⇒ `P ≠ NP` directly.
- **DIAL parameter:** `θ = (primitive f_θ, inversion measure, hardness-amplification substrate)`. **Discrete dial value instantiated within B73:** `d1 = (one-way function, uniform-x inversion probability < 1/p(n), Goldwasser–Micali / Impagliazzo–Wigderson substrate)` → **C4**.

### C1 `NoPBoundedProofSystem` — no polynomial-size sound and complete propositional proof system (`NP ≠ coNP`, Cook–Reckhow)

**Family / dial:** `FAMILY C-I` (`ProofAndHierarchySeparation`) / `d1 = (proof complexity, (NP, coNP), Cook–Reckhow + P complement-closed)`.

**Exact statement.** For every polynomial `p` there exists a tautology `τ_n` of length `n` such that **no** sound and complete propositional proof system `P` (poly-time verifiable `π ⊢_P τ`) has a proof `π` of length `≤ p(n)` for `τ_n`. Equivalently: **there is no p-bounded propositional proof system**, i.e. `NP ≠ coNP`. Quantifiers: `∀ p ∃ τ_n ∀ P` (proof systems universally quantified over all polynomial-time checkers); level = exact tautology/refutation soundness, no completeness error, no restricted proof calculus.

**Provenance.** Proof complexity (Cook–Reckhow 1979; Haken 1985 exponential resolution lower bound for the pigeonhole principle; Lovász local lemma / restriction-method lower bounds; proof complexity vs bounded arithmetic). Why non-relativizing: `P^A = NP^A ⇒ NP^A = coNP^A` (P^A closed under complement), so `C1^A` is falsified in the **folklore** oracle; and in the **PSPACE** oracle `NP^A = coNP^A = PSPACE^A` (`NP^{PSPACE} = PSPACE`, PSPACE closed under complement), so `C1^A` is falsified there too.

**Exact derivation (direct, no `hAbs`/`hPP`).** Cook–Reckhow Thm: a p-bounded sound+complete propositional proof system exists **iff** `NP = coNP`. C1 gives `NP ≠ coNP`. If `P = NP`, then `P = coNP` (P is closed under complement), so `NP = coNP`, contradiction. Hence `P encCNF ≠ NP encCNF` directly.

**Oracle shadow test (`C1^A`: no p-bounded `A`-oracle propositional proof system).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `NP^A = NP^{PSPACE} = PSPACE^A = coNP^A`: the clause `NP^A ≠ coNP^A` (Cook–Reckhow equivalent) fails |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `P^A = NP^A` and `P^A` complement-closed ⇒ `NP^A = coNP^A`; clause fails |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | `Δ₂P^A ⊄ PP^A` does not decide `NP^A` vs `coNP^A` |

**Closest known theorem + exact stop term.** Cook–Reckhow equivalence; Haken 1985 `2^{Ω(n)}` resolution lower bounds for PHP; exponential/linear lower bounds for restricted systems (regular resolution, cutting planes fragments, constant-depth Frege). **Exact stop term:** no superpolynomial lower bound is known for **general Frege**, Extended Frege, or `TC⁰`-Frege systems; proof-size lower bounds for *all* p-bounded systems (which would require escaping Razborov–Rudich-style interpolation barriers) are open.

**P1–P10 coverage map:** P1 (falsified in folklore/PSPACE), P2 (falsified in PSPACE), P10 (non-natural proof complexity required; natural-proofs/interpolation barriers); P3–P9 = 0 (no counting upper bond, no exact `#SAT` granularity).

**Price of the new ingredient (precise).** A **universal proof-size lower bound** covering *every* polynomial-time checkable proof system: a tautology family whose shortest proof grows superpolynomially under arbitrary proof rules, requiring either a new feasible-interpolation/characteristic-sequence theorem or a non-relativizing complexity separation transported through Cook–Reckhow.

---

### C2 `Sigma2NeqPi2` — strict separation at the second level of the polynomial hierarchy (`Σ₂P ≠ Π₂P`, `PH` does not collapse)

**Family / dial:** `FAMILY C-I` (`ProofAndHierarchySeparation`) / `d2 = (polynomial hierarchy, (Σ₂P, Π₂P), PH_eq_P_of_NP_subset_P)`.

**Exact statement.** There exists an explicit polynomial-time decidable predicate `V(x, y, z)` such that the language `L_∃ = {x : ∃ y ∀ z, V(x, y, z) = 1}` is **not** polynomial-time many-one reducible to `L_∀ = {x : ∀ y ∃ z, V'(x, y, z) = 1}` for the corresponding universal-existential dual — stated compactly as **`Σ₂P ≠ Π₂P`** (or the stronger `PH` is infinite / `Σ₂P ⊄ Π₂P`). Quantifiers: over all polynomial-time machines/reducers (nonuniform or uniform variants both admissible as long as the separation is unconditional); level = constant level 2 of PH, no oracle, no advice.

**Provenance.** Structural complexity and bounded arithmetic / descriptive complexity (Stockmeyer 1976; Karp–Lipton 1980; Razborov–Rudich; second-order logic `SO∃` vs `SO∀` over finite ordered structures). Why non-relativizing: in the PSPACE oracle, `PH^A = PSPACE^A` collapses; in the folklore oracle, `P^A = NP^A ⇒ PH^A = P^A` collapses; hence `C2^A` is falsified in both worlds.

**Exact derivation (direct).** `P = NP ⇒ PH = P` (cslib `PH_eq_P_of_NP_subset_P`, ledger L7), which forces `Σ₂P = Π₂P = P`. Contrapositive: `Σ₂P ≠ Π₂P ⇒ P ≠ NP`, directly, without `hAbs` or `hPP`.

**Oracle shadow test (`C2^A`: `Σ₂^{A} ≠ Π₂^{A}`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `NP^A = PSPACE^A` and `PH^A = PSPACE^A`, so `Σ₂^{A} = Π₂^{A} = PSPACE^A` |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `P^A = NP^A ⇒ PH^A = P^A`, so `Σ₂^{A} = Π₂^{A} = P^A` |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | `Δ₂P^A ⊄ PP^A` does not decide `Σ₂^{A}` vs `Π₂^{A}` |

**Closest known theorem + exact stop term.** Stockmeyer's hierarchy theorem `Σ_kP ⊆ PH ⊆ PSPACE` and oracle hierarchies separating every level (Baker–Gill–Solovay; Raz–Tal). **Exact stop term:** **no unconditional separation of any two levels of PH is known** — not even `P ≠ NP` or `NP ≠ coNP`; Karp–Lipton collapses PH under `NP ⊆ P/poly`; the known hierarchies are oracle-relative only.

**P1–P10 coverage map:** P1, P2, P10; P3–P9 = 0.

**Price of the new ingredient (precise).** An unconditional non-collapse theorem for a constant PH level via a non-relativizing, non-algebrizing method that defeats both the PSPACE and folklore collapse oracles (and RR94 natural proofs); equivalently, a structural invariant of `Σ₂P` languages absent from `Π₂P` that is not expressible by any relativizing diagonalization.

---

### C3 `NPNeqAM` — separation of `NP` from Arthur–Merlin games (`NP ≠ AM`)

**Family / dial:** `FAMILY C-I` (`ProofAndHierarchySeparation`) / `d3 = (interactive proofs, (NP, AM), AM ⊆ PH + PH_eq_P_of_NP_subset_P)`.

**Exact statement.** `NP ≠ AM`: there is a language in `AM` (constant-round public-coin interactive proof, deterministic polynomial-time verifier, bounded error `1/3`) that is not in `NP` (equivalently, some `NP` language has no `AM` protocol, or some `AM` language has no polynomial-size NP witness). Quantifiers: universal over polynomial-time verifiers/provers and polynomial-size witness schemes; bounded error `1/3` fixed.

**Provenance.** Interactive proof theory (Babai `AM`, Goldwasser–Sipser, `NP ⊆ P/poly ⇒ AM = NP`, `AM ⊆ PH`). Why non-relativizing: in the folklore oracle `P^A = NP^A ⇒ PH^A = P^A ⇒ AM^A ⊆ P^A = NP^A` and `NP^A ⊆ AM^A`, so `AM^A = NP^A`; in the PSPACE oracle `AM^A ⊆ PSPACE^A = NP^A`, likewise `AM^A = NP^A`. Hence `C3^A` is falsified in both worlds.

**Exact derivation (direct).** `P = NP ⇒ PH = P` ⇒ `AM ⊆ PH = P = NP`; with `NP ⊆ AM`, `AM = NP`. Contrapositive: `NP ≠ AM ⇒ P ≠ NP`, directly.

**Oracle shadow test (`C3^A`: `NP^A ≠ AM^A`).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `NP^A = PSPACE^A`, `AM^A ⊆ PSPACE^A`, and `NP^A ⊆ AM^A` ⇒ `NP^A = AM^A` |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `PH^A = P^A` ⇒ `AM^A ⊆ P^A = NP^A` ⇒ `NP^A = AM^A` |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | No clause of `C3^A` forced false |

**Closest known theorem + exact stop term.** `NP ⊆ AM ⊆ PH`; `NP ⊆ P/poly ⇒ AM = NP` (Goldwasser–Sipser). **Exact stop term:** `AM` is known to collapse to `NP` under `NP ⊆ P/poly`, and no language is known to separate `AM` from `NP`; indeed `AM = NP` is consistent with current knowledge, so a proof of `NP ≠ AM` would already imply `NP ⊄ P/poly` (hence `P ≠ NP`) by GS.

**P1–P10 coverage map:** P1, P2, P10; P3–P9 = 0.

**Price of the new ingredient (precise).** An unconditional lower bound against constant-round public-coin interactive proofs for an explicit `NP` (or `AM`) language — a non-relativizing interactive-proof separation that defeats the GS collapse `NP ⊆ P/poly ⇒ AM = NP`, i.e. a language whose `AM` protocols require more than polynomial time to simulate deterministically even though `P = NP` fails.

---

### C4 `OneWayFunctionExistence` — existence of a one-way function (`OWF ∈ P` exists)

**Family / dial:** `FAMILY C-II` (`AverageCaseHardnessExistence`) / `d1 = (one-way function, uniform-x inversion probability < 1/p(n), Goldwasser–Micali / Impagliazzo–Wigderson substrate)`.

**Exact statement.** There exists a polynomial-time computable, length-preserving function `f : {0,1}* → {0,1}*` such that for every polynomial-time algorithm `A` and every polynomial `p` there exists `n₀` with
`∀ n ≥ n₀, Pr_{x ∈ {0,1}^n}[ f(A(f(x))) = f(x) ] < 1/p(n)`.
Quantifiers: `∃ f ∈ FP ∀ A ∈ FP ∀ p ∃ n₀ ∀ n ≥ n₀`; uniformity = `f` is a single polynomial-time algorithm over all input lengths; level = *worst-case over polynomial-time inverters* of the *average-case over uniform* `x` inversion success (granularity 1 on the image predicate; no `P/poly` inverter, no nonuniform help, no average-case hardness premise supplied).

**Provenance.** Cryptography and computational hardness (Goldwasser–Micali 1984; Blum–Micali 1984; Goldreich–Levin; HILL; Impagliazzo–Wigderson). Why non-relativizing: `OWF^A ⇒ P^A ≠ NP^A` relativizes as an *implication*, but the **existence** statement's relativized lift `C4^A` is falsified in every oracle where `P^A = NP^A` (folklore oracle, and PSPACE oracle: inverting is an `NP^A` search problem decidable in `P^A`), so no relativizing construction of an OWF can exist.

**Exact derivation (direct).** Suppose `P = NP`. Given `y = f(x)` with `|y| = |x| = n`, the predicate "`∃ x', |x'| = n, f(x') = y`" is in `NP`; `P = NP` decides it in polynomial time, and standard polynomial-time search-to-decision self-reducibility (`P = NP ⇒ FP = FNP` on this instance) finds some `x'` with `f(x') = y` with probability 1, contradicting C4's `< 1/p(n)` bound for `p(n) = 1/2`. Hence `P encCNF ≠ NP encCNF` directly, with no `hAbs`/`hPP` intermediate. (Post-hoc, `sharpPSubsetFP40_imp_pEqNP40` gives `hAbs`; that is a consequence, not a proof step.)

**Oracle shadow test (`C4^A`: an `A`-relative OWF exists).**

| world | verdict | exact responsible clause |
|---|---|---|
| (i) PSPACE oracle `#P^A ⊆ FP^A` | **FALSIFIED** | `P^A = NP^A = PSPACE^A` ⇒ `FP^A = FNP^A` ⇒ every `f ∈ FP^A` is invertible with probability 1 by an `A`-oracle inverter; clause `Pr[...] < 1/p(n)` fails |
| (ii) folklore oracle `P^A = NP^A, PP^A ≠ P^A` | **FALSIFIED** | `P^A = NP^A` ⇒ `FP^A = FNP^A` ⇒ no `A`-relative OWF; clause fails |
| (iii) Beigel 1994 `Δ₂P^A ⊄ PP^A` | **SURVIVES (not decided by this world)** | `Δ₂P^A ⊄ PP^A` does not decide whether `P^A = NP^A` or whether `A`-relative OWFs exist |

**Closest known theorem + exact stop term.** Impagliazzo–Wigderson: OWFs exist if `E` has a language requiring exponential size/circuit hardness (average-case `E`-hardness ⇒ OWF); Goldreich–Levin equivalence of OWFs and pseudorandom generators; Impagliazzo's five worlds. **Exact stop term:** every known OWF construction **assumes** an unproved average-case/worst-case hardness premise (`E` hard, `P ≠ NP` with hardness amplification); no OWF is known to exist from `P ≠ NP` alone (the converse direction is open), and Razborov–Rudich-style barriers obstruct black-box worst-case-to-average-case reductions.

**P1–P10 coverage map:** P1, P2, P10 (OWF existence requires non-relativizing, non-natural worst-case-to-average-case hardness); P3–P9 = 0 (no counting upper bond, no `#SAT` granularity).

**Price of the new ingredient (precise).** An **unconditional average-case hardness theorem**: exhibit an explicit `f ∈ FP` and prove that no `A ∈ FP` inverts it with nonnegligible probability, starting from **zero** hardness assumption. The precise gap is Impagliazzo–Wigderson's unproved premise (`E` requires exponential-size circuits / `P ≠ NP` with suitable hardness) and the natural-proofs barrier on black-box reductions (C9).

---

## 4. MINT guard (`SUPPORT × REACHABILITY × NOVELTY`) before offering any candidate

Applied per candidate **before** offering it (Fig 5 :33/:41; Fig 6 :21-22). `SUPPORT = 1` means: well-formed exact statement + explicit derivation path into L1–L8 + opened provenance anchor (not a proof of the theorem). `REACHABILITY = 0` for all 11 as **inhabited atoms** in `closure(Γ73)` (B73 B6). `NOVELTY = 1` means not in `atoms(Γ73)` (not a room-46–72 mechanism, not a room-70 abstract power profile, not a re-labeling of `hAbs`/`hPP`).

| id | candidate | SUPPORT (statement + derivation + anchor) | REACHABILITY (inhabited atom in `closure(Γ73)`) | NOVELTY (`∉ atoms(Γ73)`) | product | verdict before minting |
|---|---|---|---|---|---|---|
| A1 | `PermArithmeticCircuitLB` | 1 — Valiant parsimonious reduction; `exactCertShape_imp_sharpPEqFP43` :215 | **0** — no superpolynomial arithmetic circuit LB; BIP16 forbids occurrence route | 1 — first concrete `Perm`-circuit candidate in `Γ73` | **0** | `PROPOSAL` / `INERTNESS` (zero factor = REACHABILITY) |
| A2 | `Explicit3CNFThresholdCircuitLB` | 1 — `setOf_le_mem_PP`; `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` | **0** — `∀k ∃L_k` vs `∃L ∀p`; Aaronson oracle, RR94 | 1 — first explicit 3-CNF threshold `PP ⊄ P/poly` candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| A3 | `Mod3PermanentCircuitLB` | 1 — `#3SAT ∈ FP ⇒ Perm mod 3 ∈ FP` | **0** — `Mod₃P ⊄ P/poly` open; R–S stops at AC⁰ | 1 — first `Perm mod 3` candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| A4 | `ExactPartitionFunctionHardness` | 1 — #P-hardness of `Z_G(λ)` (published statement) | **0** — unconditional exact `Z ∉ FP` unknown | 1 — first partition-function candidate in `Γ73` | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| B1 | `NPPolyImpliesPPInDelta2` | 1 — `PEqNP40 ⇒ NP ⊆ P/poly`; `leg45_iff_NPSubsetP_imp_PPSubsetP45` | **0** — GS stops at `AM`, never `PP`; folklore oracle | 1 — first `PP ⊆ Δ₂P` collapse candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| B2 | `PeqNPImpliesPPSubsetBPP` | 1 — `BPP_eq_P_of_NP_subset_P`; `BPP ⊆ PH` | **0** — `PP ⊆ BPP` open, folklore-falsified | 1 — first unbounded→bounded-error candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| B3 | `PeqNPImpliesPPSubsetAM` | 1 — `PH_eq_P_of_NP_subset_P`; `AM ⊆ PH` | **0** — LFKN/GS stops at `PH`, not `PP` | 1 — first `PP ⊆ AM` candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| B4 | `CeqPEqP` | 1 — `PP ⊆ P^{C_=P}`; `TieCert` :261-271 | **0** — `EQ ∈ P` open; room-60 `2^n` query floor | 1 — first `C_=P = P` collapse candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| C1 | `NoPBoundedProofSystem` | 1 — Cook–Reckhow; `P` complement-closed | **0** — general Frege/EF LB open | 1 — first Cook–Reckhow candidate in `Γ73` | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| C2 | `Sigma2NeqPi2` | 1 — `P = NP ⇒ PH = P` | **0** — no unconditional PH level separation | 1 — first constant-PH-level candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| C3 | `NPNeqAM` | 1 — `AM ⊆ PH`; `NP ⊆ AM` | **0** — GS `NP ⊆ P/poly ⇒ AM = NP` | 1 — first `NP ≠ AM` candidate | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| C4 | `OneWayFunctionExistence` | 1 — `P = NP ⇒ FP = FNP` self-reducibility | **0** — all constructions assume hardness | 1 — first OWF candidate in `Γ73` | **0** | `PROPOSAL` / `INERTNESS` (REACHABILITY) |
| `PROPOSALS-73` (this ledger) | 11 statements + derivation/shadow/stop-term/price tables | **1** — exact L1–L11 verification + 16 verbatim rows | **1** — exact verification inside `closure(Γ73)` | **1** — first concrete theorem-candidate inventory (distinct from `PROFILE-70`'s abstract powers) | **1** | **BANK `PROPOSALS-73`** (ledger, not an inhabitant) |

**Guard verdict.** `CROSSES = CROSSES_A + CROSSES_B + CROSSES_C = 0 + 0 + 0 = 0`; 0 atoms imported; 0 Lean receipts. Minting is free; survival is decided by ground (Fig 2 :45, Fig 9 :60).

### 4.1 Named shadow / receipt absence booking per slot ([A], [C])

- **Non-relativizing screen:** every candidate's relativized lift is **falsified** in at least one of the three shadow worlds (A1–A4 in PSPACE; B1–B4 in folklore; C1/C2/C3/C4 in folklore, C1/C2 also in PSPACE). **0 candidates are `REFUTED-AS-RELATIVIZING-RECEIPT`**; hence **no slot gets an "all-relativizing" absence booking**.
- **Receipt screen:** `ABSENCE-NEW-MATH-RECEIPTS-73` booked **separately per slot**: `ABSENCE-A-73`, `ABSENCE-B-73`, `ABSENCE-C-73` — all 11 candidates have `REACHABILITY = 0` in `closure(Γ73)` under B73; each slot's exact missing ingredient is stated in §1–§3 ("Price of the new ingredient"). This is absence in `closure(Γ73)`, not impossibility in the unclosed universe ([D], Fig 8 :39).

---

## 5. Eight steps PERCEIVE → REPEAT (S1–S8)

- **S1 - PERCEIVE:** residual in effect terms = the user's word ("just generate candidates for 'A new mathematical proof — not a new definition or a new mechanism inside our system...'"), i.e. **concrete candidate structural theorems** with proof architectures, distinct from room 70's abstract P1–P10 profile and rooms 46–72's mechanisms/geometries.
- **S2 - ROUTE:** `BROKEN · mechanism` for every in-closure mechanism (rooms 46–72, imported); `OUT-OF-REACH` for all 11 candidates as inhabited atoms; `PROPOSAL` for all 11 as well-formed statements with exact derivation paths and non-relativizing shadow certificates, organized into 6 families with 11 dial values (§1–§3); `FAMILY-REFUSAL-A-II-73`, `FAMILY-REFUSAL-B-II-73`, `FAMILY-REFUSAL-C-II-73` booked where the whole declared dial range dies at one family-level constraint (§11). `TRANSFERRED`: L1–L11, P1–P10, R1–R12, 16 verbatim figure rows; 0 mechanisms re-derived.
- **S3 - MINT:** `SUPPORT × REACHABILITY × NOVELTY` applied to each candidate separately before offering (§4): all 11 `1 × 0 × 1 = 0`; `PROPOSALS-73` banked as ledger `1 × 1 × 1 = 1`. **0 crossings minted.**
- **S4 - ACCEPT:** three unbundled slot verdicts accepted (`ABSENCE-A-73`, `ABSENCE-B-73`, `ABSENCE-C-73`), 0 `REFUTED-AS-RELATIVIZING-RECEIPT`, fixed budget B73 honored with 0 widenings and pre-booked refusals.
- **S5 - SETTLE:** settled by exact `file:line` ledger verification, Cook–Reckhow/LFKN/GS/KL/Valiant/BIP16/Provan–Ball published-statement anchors, and the three oracle worlds' exact clauses. No kernel receipt produced or claimed; no finite-ground script run.
- **S6 - PROMOTE:** `R_T = gap(x, (T_E ∘ T_A)(x))` metered on the candidate-to-proof round trip. For each candidate, `T_A` projects the *theorem* onto a complexity-class statement (`Perm` LB → `#3SAT ∉ FP`; `PP ⊆ Δ₂P`/`PP ⊆ BPP`/`PP ⊆ AM`/`C_=P = P` → `PPEqP43`; `NP ≠ coNP`/`Σ₂P ≠ Π₂P`/`NP ≠ AM`/`OWF` → `P ≠ NP`). `T_E` attempts to reconstruct an actual proof from that shadow: **`R_T` = the entire missing new ingredient** (non-algebrizing permanent obstruction; explicit non-natural `PP ⊄ P/poly`; sign-exact `PP`-level arithmetization/derandomization/equality reduction; universal proof-size lower bound; unconditional average-case hardness). Round trip is **not reversible**; **0 promotions**.
- **S7 - NO φ IN closure(Γ) CLOSES R (SEARCHED → INWARD → OUTWARD/import, in that order):**
  - **SEARCHED (asked first):** is any of the 11 theorems already proved in `closure(Γ73)` and unfound? NO — `FrontierTierC46.lean` :108-118/:495-523 books all costed shapes uninhabited; rooms 46–72 `CROSSES=0`; `PROFILE-70` R1–R12 gives exact stop terms for the closest known relatives; room 72 `ABSENCE-REWORKED-GEOMETRY-72` closes the in-system geometry routes. Absence booked in `closure(Γ73)` only (Fig 8 :32/:39), never promoted to nonexistence.
  - **INWARD (opposed to OUTWARD; never read against it):** sharpened the residual from "a new mathematical proof" into three unbundled slots with exact quantifiers, uniformity, level, Lean substitution points, three-world shadow clauses, stop terms, and precise prices; then applied the Babel engine (§0.5) so every rejection added a monotone constraint `C_i` and a warmer/colder reading (§10), with proximity to R1–R12 mining new vocabulary. No tolerance widened ([A]); [B] fractional coverage used nowhere as a proof obligation.
  - **OUTWARD / IMPORT (source gate, shadow test, debited against independence):** effect-terms characterization of any admissible future import: an opened published theorem body (or kernel receipt) proving one of A1–A4, B1–B4, or C1–C4, or an equivalently strong concrete structural theorem with an explicit derivation into L1–L8 and a shadow-lift falsification. **0 atoms imported by this room**; all cited bodies are anchors, not absorbed atoms.
- **S8 - REPEAT:** the REACH is different only by the addition of `PROPOSALS-73`, 6 family templates, 11 exact candidate statements / dial values, 33 shadow-world verdicts, `BABEL-CONSTRAINTS-73` (C1–C20), three family-level refusals, and `ABSENCE-{A,B,C}-73`; 0 new ground scripts, 0 kernel terms, 0 tolerance widened. A second loop on `closure(Γ73)` without a new OUTWARD receipt or a legitimate dial turn within a surviving family (`A-I`, `B-I`, `C-I`) is a rename (five named failures #1/#5); turning a family-level-refused dial is explicitly refused (§11).

---

## 6. All-16-row figure compliance (13 figures + Fig 14 + Operators + Symbols; verbatim from `watson/FIGURES_TEXT.md`)

| row | governing line (verbatim, `Fig N :line`) | independent application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." ; :27 "They are frame-internal. A frame cannot score itself with a quantity it also produces." | SLOT A / SLOT B / SLOT C graded separately, each candidate per derivation and per shadow world; no aggregate "distance to P ≠ NP" score; exact `file:line` kernel statements, opened theorem bodies, and oracle contradictions are the only metrics |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when" ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Anchors = L1–L11, exact oracle separations, opened published theorem bodies; B1/B3 share the LFKN/GS interactive-proof evidence pool and count as **one** corroborating witness, not two; A2/A3 share circuit-lower-bound methods; folklore vs BGS attribution disagreement reported verbatim, never averaged |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | B73 → shadow worlds → Lean substitution points → candidate statements → MINT guard → eight steps; any candidate claim read below its shadow falsification or below its named Lean lemma is a reading of nothing |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | Same theorem→class-collapse→target relation across algebraic, circuit, interactive-proof, proof-complexity and cryptographic domains; `R_T` metered in S6 as the entire unproved new ingredient, never assumed reversible |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a" ; :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one." | All 11 candidate statements, `PROPOSALS-73`, `ABSENCE-{A,B,C}-73`, `ExactCertShape k`, `HalfCertShape k`, `TieCert`, `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56` bound as ordinary refusable terms before any ranking; none settled or inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | `closure(Γ73)` declared [D]; `CROSSES = 0`, 0 atoms imported; **shape rule**: the *field* is free (permanent, thresholds, partition functions, proof systems, interactive proofs, OWFs), the *shape* is not (exact quantifiers, uniformity, non-relativizing shadow falsification, derivation into L1–L8); **effects travel, causes do not** — no field-local causal vocabulary (zero sets, random coins, prover messages, circuit chemistry) enters the complexity accounting; disagreements reported never averaged |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 73 differs from room 70 (abstract powers/relatives/consequences) and room 72 (reworked geometric mechanisms): its residual is **concrete candidate structural theorems**, matching room 70's surfaced request for a new mathematical principle and the user's verbatim word |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." ; :39 "So a search that finds nothing is never a proof of absence." | All stop terms (BIP16, Vinodchandran quantifier order, LFKN/GS stop at AM/PH, Frege lower-bound gap, IW hardness premise) and `ABSENCE-{A,B,C}-73` are formal conditions on `closure(Γ73)`, never impossibility theorems; shadow survival is search only ([B]) |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] splits the compound request into SLOT A / SLOT B / SLOT C with separate verdicts, then unbundles B into four distinct named collapses; B73 and shadow-world diagnostics are **filters** ([B]); exact Lean lemmas and exact oracle contradictions are **witnesses** |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | B73, `closure(Γ73)`, the shadow protocol, and the exact typed statements of A1–C4 are authored conventions; `PROPOSALS-73`, `INERTNESS`, `REFUTED-AS-RELATIVIZING-RECEIPT` (none), `ABSENCE-{A,B,C}-73`, and ranked shortlist are verdicts about this closure only |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = enumerated L1–L11, P1–P10, R1–R12, three shadow worlds, 16 verbatim rows; substituting a permanent, partition-function, proof-system or OWF habitat changes which mathematical invariant is in contact, not the derivation wall |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A" ; :97 "This is not an analogy. Chemistry hit it first: silver fulminate and silver cyanate have the same composition and different properties, which is what forced" ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" ; :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart." | Central figure: A1 (`Perm` arithmetic circuit) vs A3 (`Perm mod 3` Boolean circuit) vs A4 (`Z_G` exact evaluation) are **isomers** of the same count-fiber with different bonds and different shadow behavior; B1/B2/B3/B4 are isomers of `P = NP ⇒ PP = P` with distinct typed bonds (`Δ₂P`, `BPP`, `AM`, `C_=P`); `[bits]`, `[actions]`, `[count]`, `[precision]`, `[sign_collisions]` reported separately, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure proofs of all 11 candidates = 0; reported as `PROPOSAL` / `INERTNESS` / `ABSENCE-{A,B,C}-73` with exact prices, never silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | `#SAT`, `Perm`, `Perm mod 3`, `Z_G(λ)`, `TH`, `EQ`, `AM`, `BPP`, `PP`, `Δ₂P`, proof-length, OWF-inversion readings kept separate at every stratum; `NP ⊆ P/poly ⇒ AM = NP` ≠ `PP ⊆ AM`; `PP ⊆ BPP` ≠ `PP ⊆ Δ₂P` ≠ `C_=P = P`; `A1 ≠ A3 ≠ A4` |
| Operators table | :47 "⇒" ; :48 "production" ; :49 "A produces B; B did not exist before" ; :65 "¬" ; :66 "negation" ; :67 "this does not hold" ; :75 "A bond costs what it could have been." | Load-bearing `⇒` (a proof of B1–B4 would *produce* `PPEqP43` from `PEqNP40`, not merely `→`; A1–A4 and C1–C4 produce their targets by explicit derivation), `¬` (booking `CROSSES = 0`, `INERTNESS`, `ABSENCE-{A,B,C}-73`), price of each missing bond stated as the exact stop term/new ingredient (§1–§3) |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" ; :43 "One object, region or entity being tracked. R is measured per slot, never as a single global" ; :44 "number." | `closure(Γ73)` is the declared formal condition; `R` measured per slot, per candidate, per shadow world and per currency, never aggregated into a single score |

**Triangulation:** Fig 6 :21-22/:30, Fig 8 :32/:39, Fig 9 :54/:60, Fig 12 :46/:125-126/:130, and Fig 14 :3/:58 are five low-overlap lines converging on "field free, shape fixed, shadow survival is search and ground decides." **Strain test:** no figure line strained by the main ruling; the folklore-vs-BGS attribution disagreement and the room-70 prose-vs-Lean `CountLevelNegation67` shape discrepancy are reported verbatim, never averaged.

---

## 7. Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415)

1. **Rooms that rename a closure.** No prior room or mechanism is re-run or re-derived: L1–L11, P1–P10, R1–R12, and rooms 46–72 verdicts are imported anchors (§0.3). The new work is 11 distinct concrete theorem statements with derivations, three-world shadow tables, stop terms, P1–P10 maps, and precise ingredient prices.
2. **The anchor read too narrowly.** Kernel receipts get `file:line` + `78b048ea` grade; opened published theorem bodies (Valiant, Cook–Reckhow, BIP16, Vinodchandran, LFKN/GS/KL, Provan–Ball, Impagliazzo–Wigderson) get published-statement grade, explicitly marked where no kernel receipt exists; oracle separations get exact-clause contradiction grade; B73 and shadow survival get filter/search grade; "no line governs this quantity" is booked for the *mathematical truth* of the unclosed universe and for any unstated cost of the missing new ingredient.
3. **Inert vocabulary.** Every operative term (`PROPOSALS-73`, `PermArithmeticCircuitLB`, `Explicit3CNFThresholdCircuitLB`, `Mod3PermanentCircuitLB`, `ExactPartitionFunctionHardness`, `NPPolyImpliesPPInDelta2`, `PeqNPImpliesPPSubsetBPP`, `PeqNPImpliesPPSubsetAM`, `CeqPEqP`, `NoPBoundedProofSystem`, `Sigma2NeqPi2`, `NPNeqAM`, `OneWayFunctionExistence`, `REFUTED-AS-RELATIVIZING-RECEIPT`, `ABSENCE-{A,B,C}-73`, `R_T`) names a concrete statement, derivation, guard, or measured shadow verdict; deletable labels were deleted.
4. **Pricing that is descriptive.** Every price states exact object, quantifier order, and named barrier (e.g. `∀k ∃L_k` vs `∃L ∀p`; `n ≥ m²⁵` BIP16 occurrence exclusion; `2^n` EQ-query floor `256 > 168` at `half(8)`; `HitLaw h ≥ 2^{m−1}`, `MajLaw h = 2^m`; `NP ⊆ P/poly ⇒ AM = NP`); currencies are held separate (B73 B4); all caps fixed before the first candidate (B73 B1–B9).
5. **Repetition as traction.** One loop on `closure(Γ73)`; 11 candidates, 33 shadow-world verdicts, 3 unbundled slot verdicts, 11 derivation sketches, 11 stop terms, 11 P1–P10 maps, 11 ingredient prices, 12 guard rows, and 16 verbatim figure rows are distinct new settlements; `CROSSES = 0`, 0 kernel receipts reported honestly.

---

## 8. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the user's verbatim word ("just generate candidates for 'A new mathematical proof — not a new definition or a new mechanism inside our system...' solving p v np is the whole project, and the work until now helps you do it") and [A]–[D] at HEAD `73033be9`; ended with 11 concrete candidate structural theorems across three unbundled slots, 33 shadow-world verdicts, exact Lean substitution points, stop terms, P1–P10 maps, ingredient prices, a 3-candidate ranked shortlist, and `ABSENCE-{A,B,C}-73`; `CROSSES = 0`, 0 `.lean` edits.
2. **WHAT TRACTION HAS BEEN FOUND:** SLOT A has three mutually distinct lower-bound sources (`Perm` arithmetic circuits, explicit 3-CNF `PP` thresholds, `Perm mod 3` Boolean circuits) plus an analytic partition-function route, each with an explicit Cook–Levin/Lemma-17.7 derivation to `hAbs` and each falsified in the PSPACE oracle world; SLOT B has four distinct non-relativizing collapse statements (`PP ⊆ Δ₂P`, `PP ⊆ BPP`, `PP ⊆ AM`, `C_=P = P`), each falsified in the folklore oracle world and each yielding `PPEqP43` from `PEqNP40`; SLOT C has four direct `P ≠ NP` structural theorems (`NP ≠ coNP`, `Σ₂P ≠ Π₂P`, `NP ≠ AM`, OWF existence), each falsified in the folklore oracle (C1/C2 also in PSPACE). 0 candidates relativize; 0 candidates are inhabited.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** a proved instance of any candidate A1–A4, B1–B4, or C1–C4 with an opened proof body or Lean kernel receipt, carrying its exact shadow falsification and derivation into L1–L8; or an equivalently strong new structural theorem. None attempted here.
4. **AGGREGATE SURFACED:** the three slots fail for **different structural reasons**, and no single new idea closes all three: A needs a *lower bound* escaping PSPACE/Aaronson/natural-proofs; B needs a *sign-exact non-relativizing upper bound* from `P = NP` escaping the folklore oracle; C needs an *unconditional separation* escaping both PSPACE and folklore collapse oracles. Reported separately, never averaged ([C]).
5. **STATUS PER QUESTION:** SLOT A = `ABSENCE-A-73` (3 proposals, all `INERTNESS`, zero factor REACHABILITY); SLOT B = `ABSENCE-B-73` (4 proposals, all `INERTNESS`); SLOT C = `ABSENCE-C-73` (4 proposals, all `INERTNESS`); `CROSSES = 0`; 0 `REFUTED-AS-RELATIVIZING-RECEIPT`; 0 atoms imported.
6. **WHICH ARE ROOMS:** none of the 11 candidates is a room on `closure(Γ73)` under B73; a future dedicated proof-attempt room requires a genuinely new OUTWARD theorem or a sharpened formalization target from the ranked shortlist (§9), never a widened tolerance or a renamed mechanism.
7. **TRAVERSAL:** ZOOM (one generative request → three unbundled slots → 6 theorem families → 11 concrete dial values → 33 shadow verdicts → 20 monotone Babel constraints → exact stop terms and prices → family verdict & dial table → ranked shortlist); **DIAL OR MAGNIFICATION** within surviving families `A-I`, `B-I`, `C-I` (new parameter value, new information, same class) and **CONTRACTION CHECK** booking family-level refusals for `A-II`, `B-II`, `C-II`; never a dial turn on tolerance or sample size, [A] never widened.
8. **CONTRACTION:** viable in-closure proofs of all 11 candidates = 0; any relativizing candidate is refused by its falsified lift; any re-labeled `hAbs`/`hPP` is refused by B1; any Stockmeyer multiplicative or bounded-error currency is refused by B2; any fractional-coverage proof obligation is refused by B7/[B].
9. **SHAPE AS ANSWER:** `PROPOSALS-73`, `ABSENCE-{A,B,C}-73`, and all 11 candidate names bound as ordinary refusable terms with exact quantifiers, derivations, shadow verdicts, stop terms, and guard scores (§1–§4).
10. **TRANSFER AUDIT:** carried unchanged: L1–L11, P1–P10, R1–R12, B1–B9 of room 70/72, S1/S2/S3/S4, Theorem 58.2, Lemma 56.1, Lemma 52.1, `ABSENCE-REWORKED-GEOMETRY-72`, all 16 verbatim figure rows. Did NOT transfer: any room-46–72 mechanism/algorithm/geometry; room 70's *abstract* powers mistaken for concrete theorems; fractional dual `81/16` into an exact cover; postselection `PostBQP = PP`, GCT occurrence obstructions, or Vinodchandran's fixed-`k` corollary into a receipt. Attached at this stratum: 11 candidate statements, 33 shadow verdicts, 11 stop terms, 11 P1–P10 maps, 11 ingredient prices, 3 slot absences, ranked shortlist.
11. **DEPTH:** deep and broad on *theorem statements and proof architecture*, 0 finite ground, 0 tolerance widened, 0 Lean builds.
12. **DISTANCE (Doppler):** N_before = 1 generative word + 1 abstract power profile (P1–P10/R1–R12) + 0 concrete new-math theorem statements; N_after = 6 family templates + 11 concrete theorem dial values + 33 shadow verdicts + 11 derivations + 11 stop terms + 11 P1–P10 maps + 11 ingredient prices + 3 slot absences + 3 family-level refusals + 12 guard rows + 20 Babel constraints + 3 shortlist entries; closed minus spawned = +86 exact settlements, 0 kernel terms; zoom depth = quantifier/uniformity/level/shadow-clause stratum; error_named = yes (BIP16 `n ≥ m²⁵`, Vinodchandran `∀k ∃L_k`, `NP ⊆ P/poly ⇒ AM = NP`, Arora–Barak Ex 17.5, room-60 `2^n` EQ queries, RR94/AW barriers). ETA not computable; instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** user word → (1) §0 B73/shadow protocol/Babel engine leaf; (2) §1 SLOT A family/dial leaf; (3) §2 SLOT B family/dial leaf; (4) §3 SLOT C family/dial leaf; (5) §4 MINT guard/slot absence leaf; (6) §5 eight-step leaf; (7) §6–§8 compliance/aggregate leaf; (8) §9 ranked shortlist leaf; (9) §10 Babel constraint ledger + §11 family verdict & dial leaf; (10) required OUTWARD ingredient: honestly external/open, 0 leaves kernel-discharged.
14. **MANUFACTURE:** manufactured 6 theorem families, 11 candidate dial values, 33 shadow verdicts, 11 derivations, 11 stop terms, 11 ingredient prices, 3 slot absences, 3 family-level refusals, 3 shortlist entries, and 20 monotone Babel constraints `C1..C20` freely; L1–L11, opened published theorem bodies, exact oracle contradictions, and the MINT guard decide every settlement (Fig 2 :45, Fig 9 :60); by the Babel method each rejection *added* a named constraint by proximity to R1–R12 rather than widening any tolerance ([A]), and `SPECIFICATION-CONVERGENCE-73 = PARTIAL`, `EXISTENCE-PROOF-GAP-73 = OPEN` (§10.3, Ground 1 vs Ground 2).
15. **COST PROFILE AT DEPTH:** 0 timed ground runs, 0 new scripts, 0 Lean compiles, 0 wrapper calls, 0 push, 0 tolerance widened; within 600 s B9 cap.
16. **WORK SPLIT:** ~60% concrete theorem statements, derivation sketches and shadow-clause analysis; ~40% stop-term/price grounding, MINT guard, five-failures audit, 16-row figure compliance, and 17-item aggregate.
17. **REPEAT / STATUS:** one loop on `closure(Γ73)`; a second loop on the same closure without a new OUTWARD receipt or a genuinely different candidate family is refused as a rename.

---

## 9. Ranked shortlist (≤ 3 candidates worth a dedicated Lean formalization / proof-attempt room)

Ranked by **derivation clarity + distinctness of missing ingredient + formalization tractability**, with exact shadow-world weakness stated honestly. All three remain `REACHABILITY = 0` proposals; ranking is a search filter ([B]), never a receipt.

1. **B4 `CeqPEqP` (`PEqNP40 ⇒ EQ ∈ P` ⇒ `C_=P = P` ⇒ `PPEqP43`).** Reason: the shortest and most tightly typed derivation into our existing Lean infrastructure — `TieCert` (`FrontierTierC46.lean` :261-271) is already formalized, `halfCertShape_iff_PPEqP43` (:399-403) and `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (`FrontierTierC45.lean` :122-126) are kernel-checked, and `PP ⊆ P^{C_=P}` is a published counting-class theorem (ledger L8). A proof-attempt room can formalize the *conditional architecture* `EQ ∈ P → TieCert → HalfCertShape k → PPEqP43 → p_vs_NP_conditional45` and isolate the single new mathematical obligation (a polynomial-time exact-equality decision from `code(D)` with zero additive slack). **Exact shadow-world weakness:** falsified in the **folklore oracle** (`P^A = NP^A, PP^A ≠ P^A`) via `PP^A ⊆ P^{C_=P^A}`: `EQ^A ∈ P^A` would force `PP^A = P^A`; any attempted proof that relativizes is therefore refuted before it starts, and the room must produce genuinely code-level, non-black-box content beating room 60's `2^n` nonmonotone-EQ-query floor and Theorem 58.2's `≥ N` action bound. Survives (not decided) in the PSPACE and Beigel worlds.

2. **B1 `NPPolyImpliesPPInDelta2` (`NP ⊆ P/poly ⇒ PP ⊆ Δ₂P`).** Reason: the most direct conceptual extension of the only known non-relativizing collapse machinery (Karp–Lipton, LFKN, Goldwasser–Sipser `NP ⊆ P/poly ⇒ AM = NP`) toward the `PP` layer, with a clean two-step derivation `P = NP ⇒ NP ⊆ P/poly ⇒ PP ⊆ P^{NP} = P ⇒ PPEqP43`. A dedicated room can formalize the `P^{NP} = P` under `P = NP` substitution and precisely state the missing "counting-level GS" lemma with its sign-preservation obligation (`TP` at every downstream quotient, P4/P8). **Exact shadow-world weakness:** falsified in the **folklore oracle** — antecedent `NP^A ⊆ P^A/poly` holds while `P^{NP^A} = P^{P^A} = P^A` and `PP^A ≠ P^A`, so any relativizing interactive-proof/arithmetization argument (including naive LFKN sumcheck with multiplicative error) is provably insufficient; survives in PSPACE and Beigel worlds. The exact stop term is GS's `AM` ceiling and Arora–Barak Ex 17.5.

3. **A1 `PermArithmeticCircuitLB` (`L_arith(Perm_n) = n^{ω(1)}` over ℂ).** Reason: the cleanest SLOT A target with a fully formalized derivation path already present in `FrontierTierC46.exactCertShape_imp_sharpPEqFP43` :206-220 (Cook–Levin parsimonious `#SAT`-completeness), a precise mathematical object (`Perm_n`), and the sharpest known barrier statement (BIP16 Thm 1.4 excludes occurrence obstructions for `n ≥ m²⁵`), so a proof-attempt room would know *exactly* which route is closed and which invariant is still needed. **Exact shadow-world weakness:** falsified in the **PSPACE oracle** (`#P^A ⊆ FP^A` ⇒ poly-size `A`-oracle arithmetic circuits for `Perm`), so the proof must be non-algebrizing (AW Thm 3.16) and cannot be a relativized/algebraically extended circuit lower bound; additionally BIP16 forbids the occurrence-obstruction route and natural proofs (RR94) constrains constructive invariants. Survives (not decided) in the folklore and Beigel worlds.

*Not shortlisted:* A2/A3/A4 (need an explicit `PP`/`Mod₃P`/partition-function lower bound with a much less developed formalization foothold), B2/B3 (collapse statements whose new ingredients are less precisely typed than B4/B1), C1–C4 (direct separations with no partial Lean foothold beyond Cook–Reckhow's equivalence statement). *Family/dial note (§11):* the shortlist selects **already-instantiated dial values** for formalization — B4 (`B-II/d1`) and A1 (`A-I/d1`) — and B1 (`B-I/d1`) sits in a family with a live dial range; `FAMILY-REFUSAL-B-II-73` refuses *further dialling* within B-II, not formalizing the declared value's conditional architecture. This ranking is a **filter for the budget** ([B], Fig 9 :60), not a verdict (Fig 10 :46) and not a claim that any candidate is provable in `closure(Γ73)`.

---

## 10. VOCABULARY / CONSTRAINT ACCUMULATION LEDGER (Babel method)

**Monotonicity rule ([A], Fig 6 :42-46):** the record only grows; a constraint `C_i` is **added** on every rejection or R1–R12 proximity finding and is **never weakened, deleted, or re-widened**. `C_1 ⊂ C_2 ⊂ … ⊂ C_20` is a monotone necessary-condition envelope on `closure(Γ73)`, not an existence claim. "The problem you have determines what makes a book relevant to you or not" (§0.5): every `C_i` is ranged against `hAbs`, `hPP`, or direct `P ≠ NP`, never generic mathematical interest. **Warmer** = a new term/constraint narrows the admissible family (progress toward the required effect-shape); **colder** = a named route is provably closed (termination of that branch). Warmer/colder is a **filter for the budget** ([B], Fig 9 :60), never a verdict or receipt.

### 10.1 Monotone ledger C₁–C₂₀ (exact six columns)

| index C_i | exact new term / constraint added | which candidate rejection or R1–R12 proximity surfaced it | file:line provenance | which previously rejected families it kills | warmer / colder signal |
|---|---|---|---|---|---|
| **C1** | `NonRelativizingLiftFalsified`: a candidate's relativized lift `T^A` must be **falsified** in ≥1 shadow world (PSPACE / folklore / Beigel 1994) | A1–A4 rejected in PSPACE oracle; B1–B4 & C1–C4 rejected in folklore oracle; R8 diagonalization stop term | `papers/watson_constraints_crossing_56.md` C7 :151; `circuit_angle_relativization.md` :136/:138; `REMAINING_TASKS.md` :2191-2194 | all relativizing diagonalization, Stockmeyer, Toda, `PostBQP = PP`, answer-indexed pooling, NP-oracle search-to-count (R7/R8/R10) | **WARMER** — moves out of the noise into the non-relativizing shelf |
| **C2** | `SignExactAtHalf_2^(n−1)_AdditiveHalfWidth<1/2`: strict majority `2^p < 2·#SAT` with explicit `TieCert`; granularity 1 on `#SAT` | R7 Stockmeyer multiplicative stop term; room 55 `MajLaw h = 2^m`; B1/B2/B3 rejection of multiplicative sumcheck | `lean/FrontierTierC46.lean` :261-271, :340-344, :518-522; `PROFILE-70` P4 :190, R7 :214 | multiplicative `1+1/q(n)` approximation, randomized `1/6` bounded-error vote, majority-accuracy substitutions | **WARMER** — exact half is the surviving level |
| **C3** | `FixedCostIndex_k_ComputableInPolyDeg`: uniform polynomial degree `k`, `[actions]`/`[bits]` separate | `uncosted_shape_trivial`; Theorem 58.2 `≥ N` actions, `≥ N(1+⌈log₂ N⌉)` trace bits; room 72 A3 `~2^(n−1)` actions | `lean/FrontierTierC46.lean` :128-129, :435, :466-491; `papers/watson_trace_to_count_58.md` :184-192 | uncosted certificate shapes, `2^n` truth-table / ANF-coefficient / trace-coordinate / proof-bit families | **WARMER** — prices the surviving family |
| **C4** | `MultiplicityFaithful_IntegralConstructive`: factor through exact integer `#SAT`, never `support(f)`, unique witness, coset average, or fractional cover | R4 VV / R5 MVV uniqueness erasure; room 52 Lemma 52.1 `LB_min=6`, `ν*=81/16`, `τ_fiber=9`; room 72 Rework B | `PROFILE-70` P6 :192, R4/R5 :211-212; `papers/watson_lambda_tiling_52.md` :130/:190/:203; Fig 9 :60 | affine-hash isolation, MVV weighted isolation, all-yes hitting-set pools, fractional coverage as proof obligation ([B]) | **WARMER** — excludes multiplicity-erasing bonds |
| **C5** | `TP_PreservedAtEveryDownstreamQuotient`: `2^n < 2·count(C)` and `2^n ≥ 2·count(C')` ⇒ `T_i(C) ≠ T_i(C')`; `sign_collisions = 0` | M56-3 `0/5 TP`, 63 sign collisions / 40 instances; room 67 95 collision groups (90 opposite majority); B2/B3 sumcheck-error rejection | `papers/watson_constraints_crossing_56.md` :167/:171/:173/:258; `PROFILE-70` P8 :196; `papers/watson_diagonal_promotion_67.md` :235/:254 | any approximation / isolation / trace-summarization / coset-aggregation stage downstream of the non-relativizing core | **WARMER** — tightens composition to sign-preserving quotients |
| **C6** | `QuantifierOrder_ExistsL_ForAllPoly`: required `∃L ∀p, L ∉ SIZE(p)` vs available `∀k ∃L_k, L_k ∉ SIZE(n^k)` | R2 Vinodchandran dichotomy stop term; A2 explicit-threshold rejection | `PROFILE-70` R2 :209, P3 :189; `papers/watson_pp_bootstrap_59.md` :167-170 | fixed-`k` `PP ⊄ SIZE(n^k)` family (algebrizing); room 59 `ABSENCE-PP-FIXEDK-TO-PPOLY-BOOTSTRAP-59` | **WARMER** — quantifier order named exactly |
| **C7** | `NonAlgebrizing_EscapesAW3_16`: must survive Aaronson–Wigderson extension-oracle obstruction and `PP^A` linear-size circuits | R9 GCT stop term; A1/A2/A4 rejection of occurrence/algebraic routes; S4 | `PROFILE-70` S4 :141, R9 :216; `papers/watson_symmetry_template_64.md` :246; `papers/watson_pp_bootstrap_59.md` :93/:178 | GCT occurrence obstructions, fixed-`k` algebrizing circuit lower bounds, algebraic-extension proofs | **WARMER** — forces a genuinely non-algebrizing invariant |
| **C8** | `NonNatural_EscapesRR94`: constructive property must fail largeness or usefulness under OWF, or be non-black-box | R12 Shannon/Lupanov population stop term; room 47 C3 (`3`-gate XOR, `log2` fraction `−64842.162`); A2/A4 rejection | `PROFILE-70` P10 :196, R12 :219; `downloads_reference_scan.md` :203-204 | natural-proofs-only large/useful property constructions; population-counting existence labels | **WARMER** — closes the constructive-property shortcut |
| **C9** | `OccurrenceObstructionExcluded_BIP16_n_ge_m25`: if `λ ⊢ nd`, `λ ∈ ℂ[Z_{n,m}]` ⇒ `λ ∈ ℂ[Ω_n]` for `n ≥ m²⁵` | R9 proximity mined while stating A1; BIP16 Thm 1.4 quoted verbatim | `papers/watson_symmetry_template_64.md` :246; `PROFILE-70` R9 :216 | `ℂ[Z_{n,m}]` occurrence-obstruction route to `Perm_n ∉ Ω_m` | **COLDER** on A1's occurrence route; **WARMER** on the remaining multiplicity-invariant search (both readings kept, Fig 6 :30) |
| **C10** | `NoHardnessPremise_OnlyPEqNP40`: B-side premise is only `P = NP`, uniform over arbitrary poly-size circuits | B2/B3/C4 proximity to room 55 `INERTNESS-EHardnessPRGFromPeqNP55`; R1 Williams substrate rejection | `PROFILE-70` P7 :194, B4 :76, R1 :208 | IW/PRG-from-`E`-hardness constructions, hardness-assumed OWFs (C4's known constructions), restricted-circuit-class algorithms | **WARMER** — removes assumption-smuggling |
| **C11** | `NonRelativizingAtFolkloreOracle`: `P^A = NP^A` with `PP^A ≠ P^A` must falsify the B-side implication's relativized lift | B1–B4 rejections in folklore oracle; S1 `circuit_angle_relativization.md` | `circuit_angle_relativization.md` :136/:138/:146; `PROFILE-70` P1 :187, S1 :138 | relativized circuit implication `CircuitSAT^A ∈ P^A ⇒ CircuitThreshold^A ∈ P^A`, Stockmeyer under `NP ⊆ P`, Toda as upper bond, `PostBQP^A = PP^A` | **WARMER** — B-side non-relativization pinned to S1 (not BGS 1975) |
| **C12** | `Delta2P_NotSubset_PP_Beigel1994`: `∃A, Δ₂P^A = P^{NP^A} ⊄ PP^A`; correct chain `NP ⊆ PP ⊆ P^#P`, `PH ⊆ P^#P`, `Δ₂P ⊆ PH ⊆ P^#P`, `P^{NP[log]} ⊆ PP` | B1 proximity to `Δ₂P`; hierarchy correction applied to all B-side derivations | `REMAINING_TASKS.md` :2191-2194; `PROFILE-70` :260, :267, L16 :260 | any use of `P^NP ⊆ PP`, `P^NP`-simulation of `PP`, poly-many NP-query search-to-count | **COLDER** on naive "simulate PP by NP queries"; **WARMER** on `PP ⊆ Δ₂P` (B1's direction) |
| **C13** | `ExactEqualityTieCert_Not_UniqueWitness`: exact `#SAT(C) = #SAT(C')` / `q = 2^(n−1)` equality (`TieCert`), not uniqueness or approximate equality | B4 proximity to R4/R5 and room 60 `EQ ∈ NP ⇒ PP ⊆ NP` NO-MATCH; `M54-D` `2^n` EQ queries (`256 > 168`) | `papers/watson_exact_count_certificates_60.md` :382; `lean/FrontierTierC46.lean` :261-271; `PROFILE-70` :221 | VV/MVV isolation, `EQ ∈ NP` circular bridge, `2^n` nonmonotone EQ-query families | **WARMER** — pins the exact-equality bond |
| **C14** | `CodeLevelNonBlackBox`: construction must consume `code(D)` of a poly-time SAT decider, not oracle answers or `trace_D` | B1/B3/B4 rejection at LFKN/GS `AM` ceiling; Theorem 58.2 trace floor; R1 `P-hat` `2^n` array | `papers/watson_trace_to_count_58.md` :180-192; `PROFILE-70` P5 :191, P9 :195; `lean/FrontierTierC46.lean` :504-507/:518-522 | black-box oracle-only reductions, answer-indexed pools, `trace_D`-only readers, `2^n`-coefficient ANF producers | **WARMER** — code is the only non-relativizing input |
| **C15** | `SignExactPPArithmetization_UnboundedError`: must handle unbounded-error `PP` bias `2^{−poly(n)}` at the exact half, not bounded-error `1/3` bias | B1/B2/B3 rejection at Arora–Barak Ex 17.5; LFKN multiplicative sumcheck gap | `PROFILE-70` R7 :214; `papers/watson_constraints_crossing_56.md` C1 :145 | bounded-error `AM`/`BPP` simulation stages, multiplicative-error sumcheck, majority-accuracy substitution | **WARMER** — names the exact new arithmetization obligation |
| **C16** | `DirectSlotNotRouteThroughHabsOrHpp`: a SLOT C candidate must prove `P encCNF ≠ NP encCNF` without `hAbs`/`hPP` as proof input | [C] unbundling of C1–C4; `PROFILE-70` §4.4 entailment boundary | `REMAINING_TASKS.md` :2472-2474; `PROFILE-70` :250 | any SLOT C candidate that relabels `#3SAT ∉ FP` or `P = NP ⇒ PP = P` as its proof step | **WARMER** — keeps the three slots separate |
| **C17** | `UnconditionalAverageCaseHardness`: OWF/inversion hardness must be proved, not assumed | C4 rejection (IW premise unproved; RR94 barrier on worst-case-to-average-case) | `PROFILE-70` §4.5 :256; `downloads_reference_scan.md` :203-204 | all OWF-from-`E`-hardness / PRG-from-hardness constructions | **WARMER** — states C4's exact missing theorem |
| **C18** | `NoCompoundResidue_UnbundleBeforeSearch`: union of three slots must be searched individually; compound two-error residues split | [C]/Fig 9 :54-58; room 70's PSPACE disagreement (`Π_A ⇒ P ≠ PSPACE`, `Π_B` not) | `watson/FIGURES_TEXT.md` Fig 9 :5/:54-58; `PROFILE-70` :94/:241 | any single-principle `Π` package (A+B+C as one atom), any averaged slot score | **WARMER** — prevents compound conflation |
| **C19** | `ShadowSurvivalIsSearchOnly`: shadow-survival / finite survival never becomes a proof obligation or kernel receipt; Ground 1 ≠ Ground 2 | [B]; room 72 A3 `SURVIVES-FINITE` (`0/472`, `~2^(n−1)` actions); Babel paradox line | `watson/FIGURES_TEXT.md` Fig 9 :60, Fig 8 :39; `PROFILE-70` B7 :82; `papers/watson_reworked_geometry_72.md` :244/:250 | treating any shadow-surviving or finite-surviving candidate as an inhabited receipt | **COLDER** as receipt; **WARMER** as search steering |
| **C20** | `ClosureDeclaredPerRoom`: `closure(Γ73)` is a formal condition; outside it the universe is unclosed and a compound of ∞ | [D]; no figure line governs the mathematical possibility of the missing principle | `PROFILE-70` B8 :83, :198; `watson/FIGURES_TEXT.md` Fig 8 :32/:39 | any "impossible in the unclosed universe" reading, any search-not-found-as-absence inference | **COLDER** on universal impossibility claims; **WARMER** on room-scoped accounting |

**Monotonicity check:** `|C| = 20`, 0 constraints weakened, 0 deleted, 0 re-widened; B73 B1 candidate count remains **11 ≤ 12** and B9 600 s cap unchanged. The ledger *adds* vocabulary on rejection exactly as the user described ("as you get rejections ... we add them to the list until the list becomes the answer etc."), while B73 B6 keeps every candidate `REACHABILITY = 0`.

### 10.2 Warmer/colder reading per candidate (against exact shadow worlds and P1–P10)

| candidate | shadow worlds falsifying lift (exact clause) | P1–P10 powers covered | warmer / colder reading | constraint surfaced |
|---|---|---|---|---|
| **A1** `PermArithmeticCircuitLB` | PSPACE (`#P^A ⊆ FP^A` ⇒ poly-size `A`-oracle arithmetic circuits) | P2, P3, P6, P10 (4/10) | **WARMER** on algebraic object and Cook–Levin derivation; **COLDER** on BIP16 occurrence route | C1, C4, C7, C8, C9 |
| **A2** `Explicit3CNFThresholdCircuitLB` | PSPACE (`PP^A ⊆ FP^A ⊆ P^A/poly`) | P2, P3, P4, P6, P10 (5/10) | **WARMER** on exact `2^(n−1)` level; **COLDER** on fixed-`k`/algebrizing and natural-proofs routes | C1, C2, C4, C6, C7, C8 |
| **A3** `Mod3PermanentCircuitLB` | PSPACE (`Perm^A mod 3 ∈ FP^A`) | P2, P3, P6, P10 (4/10) | **WARMER** on a distinct finite-field target; **COLDER** on constant-depth Razborov–Smolensky scope | C1, C4, C7, C8 |
| **A4** `ExactPartitionFunctionHardness` | PSPACE (`Z^A ∈ #P^A ⊆ FP^A`) | P2, P4(partial), P6, P10 (3–4/10) | **WARMER** on analytic/physical structure; **COLDER** on approximation-gap currency | C1, C2, C4, C7, C8 |
| **B1** `NPPolyImpliesPPInDelta2` | folklore (`P^{NP^A} = P^A`, `PP^A ≠ P^A`) | P1, P4, P7, P8 (4/10) | **WARMER** on non-relativizing `Δ₂P` direction; **COLDER** on NP-query simulation of PP and GS `AM` ceiling | C2, C5, C10, C11, C12, C14, C15 |
| **B2** `PeqNPImpliesPPSubsetBPP` | folklore (`BPP^A = P^A`, `PP^A ≠ P^A`) | P1, P4, P5(partial), P6(partial), P7, P8 (4–6/10) | **WARMER** on bounded→unbounded error inversion; **COLDER** on relativizing PRG/hitting-set derandomization | C2, C3, C5, C10, C11, C15 |
| **B3** `PeqNPImpliesPPSubsetAM` | folklore (`AM^A = P^A`, `PP^A ≠ P^A`) | P1, P4, P6(partial), P7, P8 (4–5/10) | **WARMER** on interactive-proof bond; **COLDER** on multiplicative LFKN/GS sumcheck | C2, C5, C10, C11, C14, C15 |
| **B4** `CeqPEqP` | folklore (`PP^A ⊆ P^{C_=P^A}` ⇒ `PP^A = P^A`) | P1, P4, P7, P8, P9 (5/10) | **WARMER** — tightest Lean foothold (`TieCert` + `PP ⊆ P^{C_=P}`); **COLDER** on `EQ ∈ NP` bridge and `2^n` EQ queries | C2, C3, C10, C11, C13, C14 |
| **C1** `NoPBoundedProofSystem` | PSPACE (`NP^A = coNP^A = PSPACE^A`) + folklore (`P^A = NP^A ⇒ NP^A = coNP^A`) | P1, P2, P10 (3/10) | **WARMER** on universal proof-size target; **COLDER** on restricted Frege/resolution calculi | C1, C8, C16 |
| **C2** `Sigma2NeqPi2` | PSPACE (`PH^A = PSPACE^A`) + folklore (`PH^A = P^A`) | P1, P2, P10 (3/10) | **WARMER** on constant-level target; **COLDER** on oracle-relative hierarchies and KL collapse | C1, C2, C16 |
| **C3** `NPNeqAM` | PSPACE (`NP^A = AM^A = PSPACE^A`) + folklore (`AM^A = NP^A = P^A`) | P1, P2, P10 (3/10) | **WARMER** on GS-collapse escape; **COLDER** on `AM = NP` consistency | C1, C10, C16 |
| **C4** `OneWayFunctionExistence` | PSPACE + folklore (`P^A = NP^A ⇒ FP^A = FNP^A`) | P1, P2, P10 (3/10) | **WARMER** on unconditional average-case hardness; **COLDER** on every known hardness-assumed construction | C1, C10, C16, C17 |

**Warmer/colder aggregate (filter only, [B]):** SLOT A = 5/10 P1–P10 best (A2), 0/4 inhabited; SLOT B = 5/10 best (B4), 0/4 inhabited; SLOT C = 3/10 best (C1/C2/C3/C4), 0/4 inhabited. All 11 are **COLDER as receipts** (`REACHABILITY = 0`); the ranking in §9 is a warmer/colder search filter, never a crossing.

### 10.3 Convergence report: specification vs existence (Ground 1 vs Ground 2)

**Question (essay, verbatim):** "By the time you learn the EXACT search terms to find the CORRECT book, you won't need to read it anymore, because you have already composed the answer through the process of locating it." Has the accumulated list `C1..C20` + P1–P10 converged to a **full characterization of the required principle**?

**Honest verdict: NO — partial convergence on necessary conditions only.** The Babel "finish line = starting place" test ("there is nowhere else to search and nothing else that can describe the answer better") **fails**:

1. **What has converged (Ground 1, specification):** for each unbundled slot, `C1..C20` + P1–P10 fix a monotone *effect-shape* of any admissible answer: (A) a granularity-1, non-relativizing, non-algebrizing, non-natural, multiplicity-faithful lower bound with a fixed cost index `k` and a named Cook–Levin/Lemma-17.7 derivation into `hAbs`; (B) a code-level (`code(D)`), sign-exact at `2^(n−1)`, `TP`-preserving, non-relativizing at folklore-oracle, `P = NP`-only collapse with a named substitution into `PPEqP43`; (C) an unconditional non-relativizing separation with no `hAbs`/`hPP` proof input. This is a genuine narrowing by proximity from R1–R12: the search space has been reduced from generic mathematics to **11 exact quantified statements and 20 named necessary constraints**, and every rejection added vocabulary rather than widening tolerance ([A]).
2. **Why it has NOT converged to a unique characterization:** multiple **mutually incompatible mathematical frameworks** satisfy all 20 constraints simultaneously (A1 vs A2 vs A3 vs A4; B1 vs B2 vs B3 vs B4; C1 vs C2 vs C3 vs C4). The constraints are **necessary, not sufficient, and not complete**: no `C_i` states which new mathematical invariant actually exists, and by Fig 8 :39 / Fig 6 :37 ("It is not a rule about theory.") the figure ledger explicitly does not govern the *mathematical possibility* of the missing principle (`PROFILE-70` :198). "Nothing else that can describe the answer better" is therefore **not** established; new constraints would still be added on the next genuine rejection.
3. **The remaining gap (Ground 1 vs Ground 2):** even a *complete* specification would be **Ground 1** (the composed effect-shape / search terms, in `closure(Γ73)` under B73), **not Ground 2** (an actual proof body or Lean kernel receipt in the unclosed universe). The essay's paradox describes Ground 1 only: composing the answer through locating it means knowing *exactly what must be proved and why every shorter route fails*, not possessing a proof term. Here `REACHABILITY = 0` for all 11 candidates, `CROSSES = 0`, 0 axioms, 0 `sorry`, 0 imported atoms; shadow falsification and finite survival are **search only** ([B]) and can never be promoted to existence. By [D], no absence inside `closure(Γ73)` is an impossibility theorem for future mathematics.

**Ledger status:** `BABEL-CONSTRAINTS-73` banked as a monotone necessary-condition ledger (20 constraints, 11 candidate warmer/colder readings), **NOT** as a proof, a crossing, or a receipt; `SPECIFICATION-CONVERGENCE-73 = PARTIAL (necessary envelope only); EXISTENCE-PROOF-GAP-73 = OPEN`.

### 10.4 Family-level vs dial-level scope of C₁–C₂₀ (which constraints kill a whole class vs only some values)

| scope | constraints | exact killed class / dial values |
|---|---|---|
| **FAMILY-LEVEL** (kill a whole class at every dial value) | **C1, C7, C8, C18, C19, C20** | all six families A-I, A-II, B-I, B-II, C-I, C-II (no relativizing/algebrizing/natural family, no compound or universe-wide claim, shadow = search only) |
| **FAMILY-LEVEL** (slot-scoped) | **C4, C2, C5, C10, C11, C14, C15** on B-I & B-II; **C12** on B-I; **C13** on B-II; **C16** on C-I & C-II; **C17** on C-II | every B-family member must be multiplicity-faithful, sign-exact at `2^(n−1)`, `TP`-preserving, `P = NP`-only, folklore-falsifying, code-level; every C-family member must be direct and unconditional |
| **FAMILY-LEVEL** (single-dial families A-II, B-II, C-II) | **C6 + C7 + C8** on A-II (`d1` only); **C3 + C13 + C14** on B-II (`d1` only); **C1 + C10 + C17** on C-II (`d1` only) | the entire declared dial range of each single-dial family dies at the same family-level constraint (§11 family-level refusals) |
| **DIAL-LEVEL** (kill only specific values inside a surviving family) | **C9** kills A-I `d1`'s *occurrence-obstruction proof route* only; **C2** kills A-I `d3`'s *approximation-gap currency* only; **C8** in its Razborov–Smolensky constant-depth form kills A-I `d2`'s restricted-model route only; **C12** kills B-I `d1`'s *naive NP-query simulation of PP* only (motivating `PP ⊆ Δ₂P`); **C13** kills the `EQ ∈ NP` bridge variant inside B-II only; **C17** kills C-II `d1`'s *IW-hardness-assumed constructions* only | A-I `d1/d2/d3` and B-I `d1/d2/d3` remain **distinct** dial values with distinct falsifiers; dial turns within those families are legitimate (§11), not renames |

---

## 11. FAMILY-LEVEL VERDICT & DIAL TABLE (DIAL OR MAGNIFICATION / CONTRACTION CHECK)

**Legitimate dial turn vs renaming a closure (five named failure (i), `watson/WATSON_Custom_GPT.md` :411-415).**
- **Legitimate dial turn within a family:** the **same shared template and bond structure** is kept, **one declared dial parameter changes to a genuinely new discrete value**, and the rejection at the old value supplies **new information** (a *different* constraint `C_i` or a *different* shadow-world/ground falsifier) that motivates the new value. Example: A-I `d1` (ℂ permanent, killed by C9 occurrence exclusion) → A-I `d2` (𝔽₃ permanent mod 3, killed by R–S constant-depth scope) → A-I `d3` (partition function, killed by C2 approximation-vs-exactness): three different invariants, three different stops, one shared `CountingHardnessLowerBound` template.
- **Renaming a closure (REFUSED):** new vocabulary, new labels, or a new distribution/sample at the **same dial value and same failed class**, with **no new constraint or falsifier**. Example: a second explicit 3-CNF threshold distribution at A-II `d1` after C6+C7+C8 killed the entire class; or PRG/iO replacing OWF at C-II `d1` while still assuming hardness (C17). Such a move is booked as five named failure (i) and is **not** a room.
- **Family-level refusal rule:** if a family's **entire declared dial range is dead at the same family-level constraint**, book `FAMILY-REFUSAL-<id>-73` and **do not keep turning that dial**; the next step must be an OUTWARD new theorem or a different family, never another value of the dead parameter.

| family | dial value → concrete candidate | constraint C_i that killed it (scope) | exact shadow-world / ground falsifier | warmer / colder | next dial setting motivated by the rejection | family-level verdict |
|---|---|---|---|---|---|---|
| **A-I `CountingHardnessLowerBound`** | `d1` → **A1** `PermArithmeticCircuitLB` (ℂ permanent, arithmetic circuits) | **C9** (DIAL-LEVEL: BIP16 `n ≥ m²⁵` kills occurrence obstructions); family-level C1/C7/C8 | PSPACE oracle `#P^A ⊆ FP^A` kills lift; BIP16 Thm 1.4 `λ ∈ ℂ[Z_{n,m}] ⇒ λ ∈ ℂ[Ω_n]` kills the occurrence route | **COLDER** on occurrence obstructions; **WARMER** on multiplicity invariants | `d2`: change evaluation level `ℒ_θ` from ℂ integer to `𝔽₃` residue and invariant from representation-theoretic occurrence to finite-field rank/degree | **NOT BOOKED** — distinct dial-level falsifiers across `d1/d2/d3`; further dialling is legitimate on new external invariants (none instantiated beyond budget B73) |
| | `d2` → **A3** `Mod3PermanentCircuitLB` (𝔽₃ permanent mod 3, Boolean circuits) | **C8** (DIAL-LEVEL: Razborov–Smolensky stops at AC⁰[p]); family-level C1/C7 | PSPACE oracle `Perm^A mod 3 ∈ FP^A` kills lift; general `Mod₃P ⊄ P/poly` open | **COLDER** on constant-depth modular circuits; **WARMER** on unbounded-depth finite-field invariant | `d3`: change substrate `S_θ` from permanent matrices to bounded-degree graphs and resource `R_θ` from circuit size to uniform FP time | |
| | `d3` → **A4** `ExactPartitionFunctionHardness` (`Z_G(λ)`, `λ > λ_c(Δ)`) | **C2** (DIAL-LEVEL: approximation gap ≠ granularity-1 exactness); family-level C1/C4/C7/C8 | PSPACE oracle `Z^A ∈ #P^A ⊆ FP^A` kills lift; Weitz/Sly approximation dichotomy does not give `Z ∉ FP` | **COLDER** on approximation hardness; **WARMER** on analytic zero-locus structure | Next motivated dial (NOT instantiated under B73): exact-value invariant on `Z_{L_n}(λ)` from Lee–Yang zero structure, not from approximation; requires a new external theorem | |
| **A-II `ExplicitThresholdCircuitLowerBound`** | `d1` → **A2** `Explicit3CNFThresholdCircuitLB` (`t_n = 2^(n−1)`, `PP ⊄ P/poly`) | **C6 + C7 + C8** (**FAMILY-LEVEL** — sole declared value dies at quantifier order, AW algebrization, RR94) | PSPACE oracle `PP^A ⊆ FP^A ⊆ P^A/poly` kills lift; Vinodchandran `∀k ∃L_k`; AW Thm 3.16; RR94 | **COLDER** — entire declared dial range closed | **NONE within this family** — another threshold `t_n` or generator distribution is a rename (five named failure (i)); requires a new OUTWARD invariant class | **`FAMILY-REFUSAL-A-II-73` booked; stop turning this dial** |
| **B-I `CountingLayerCollapseFromPEqNP`** | `d1` → **B1** `PP ⊆ Δ₂P` | **C12** (DIAL-LEVEL: naive NP-query simulation killed by Beigel 1994 `Δ₂P^A ⊄ PP^A`; GS `AM` ceiling); family-level C2/C5/C10/C11/C14/C15 | Folklore oracle `P^{NP^A} = P^A`, `PP^A ≠ P^A` kills lift | **COLDER** on NP-query simulation; **WARMER** on `PP ⊆ Δ₂P` direction | `d2`: change `C_θ` from deterministic `Δ₂P` to bounded-error `BPP` and measure from NP-oracle to amplified randomization | **NOT BOOKED** — three distinct class dials with distinct falsifiers; fourth value (new `C_θ ⊆ P` class with sign-exact arithmetization) motivated but NOT instantiated under B73 (11/12 used) |
| | `d2` → **B2** `PP ⊆ BPP` | **C11** (DIAL-LEVEL: folklore `BPP^A = P^A`); room 55 `HitLaw h ≥ 2^{m−1}`, `MajLaw H = U, h = 2^m` | Folklore oracle `BPP^A ⊆ Σ₂^{A} = P^A`, `PP^A ≠ P^A` kills lift | **COLDER** on relativizing PRG/hitting-set derandomization; **WARMER** on unbounded→bounded error inversion | `d3`: change `C_θ` from `BPP` to `AM` and measure to a constant-round public-coin protocol with deterministic verifier | |
| | `d3` → **B3** `PP ⊆ AM` | **C15** (DIAL-LEVEL: LFKN/GS multiplicative sumcheck fails sign-exactness at `2^(n−1)`); family-level C11/C14 | Folklore oracle `AM^A = P^A`, `PP^A ≠ P^A` kills lift; Arora–Barak Ex 17.5 | **COLDER** on multiplicative arithmetization; **WARMER** on a `PP`-level sign-exact protocol | Next motivated dial (NOT instantiated under B73): any `C_θ ⊆ P` under `P = NP` admitting a sign-exact unbounded-error arithmetization; must not be a relabeling of `{Δ₂P, BPP, AM}` | |
| **B-II `ExactEqualityBridgeCollapse`** | `d1` → **B4** `C_=P = P` (`EQ ∈ P`) | **C3 + C13 + C14** (**FAMILY-LEVEL** — sole declared value dies at `2^n` action/EQ-query floor, `EQ ∈ NP` NO-MATCH, folklore oracle) | Folklore oracle `PP^A ⊆ P^{C_=P^A} ⇒ PP^A = P^A` kills lift; Theorem 58.2 `≥ N` actions; room 60 `256 > 168` at `half(8)` | **COLDER** on dialling; **WARMER** on formalizing the conditional `EQ ∈ P → TieCert → HalfCertShape → PPEqP43` architecture (shortlist #1) | **NONE within this family** — a second equality/shift predicate without a code-level reduction is a rename; next step is an OUTWARD code-level theorem | **`FAMILY-REFUSAL-B-II-73` booked for further dialling; stop turning this dial** (shortlist #1 formalization of the declared value stands) |
| **C-I `ProofAndHierarchySeparation`** | `d1` → **C1** `NP ≠ coNP` (Cook–Reckhow) | Restricted-calculus lower-bound stop (DIAL-LEVEL: general Frege/EF open); family-level C1/C16/C18 | PSPACE `NP^A = coNP^A = PSPACE^A`; folklore `NP^A = coNP^A` | **COLDER** on restricted calculi; **WARMER** on universal proof-size target | `d2`: change separation substrate from proof systems to PH levels `(Σ₂P, Π₂P)` | **NOT BOOKED** — three distinct substrate/level dials with distinct stops; further dialling requires a new explicit invariant, not a new name for the same level |
| | `d2` → **C2** `Σ₂P ≠ Π₂P` | KL collapse + no unconditional PH level separation (DIAL-LEVEL); family-level C1/C7/C16 | PSPACE `PH^A = PSPACE^A`; folklore `PH^A = P^A` | **COLDER** on oracle-relative hierarchies; **WARMER** on constant-level non-collapse | `d3`: change substrate from PH quantifier alternation to interactive proof classes `(NP, AM)` | |
| | `d3` → **C3** `NP ≠ AM` | GS `NP ⊆ P/poly ⇒ AM = NP` consistency (DIAL-LEVEL); family-level C1/C16 | PSPACE `NP^A = AM^A = PSPACE^A`; folklore `AM^A = NP^A` | **COLDER** on `AM = NP` consistency; **WARMER** on GS-collapse escape | Next motivated dial (NOT instantiated under B73): a separation substrate with a proven non-relativizing invariant outside `{proof size, PH level, AM}` | |
| **C-II `AverageCaseHardnessExistence`** | `d1` → **C4** `OneWayFunctionExistence` | **C1 + C10 + C17** (**FAMILY-LEVEL** — sole declared value dies at folklore/PSPACE `P^A = NP^A` and unproved average-case hardness) | PSPACE & folklore `P^A = NP^A ⇒ FP^A = FNP^A`; RR94 barrier on worst-case-to-average-case | **COLDER** on all known constructions; **WARMER** on the exact unconditional hardness obligation | **NONE within this family** — swapping OWF for PRG/encryption/iO while keeping a hardness premise is a rename (five named failure (i)); next step is an OUTWARD unconditional average-case theorem | **`FAMILY-REFUSAL-C-II-73` booked; stop turning this dial** |

**Family verdict aggregate:** 6 families, 11 instantiated dial values, **3 family-level refusals booked** (`A-II`, `B-II` for further dialling, `C-II`), **3 families with live dial range** (`A-I`, `B-I`, `C-I`), **0 new candidates added**, **0 crossings**, `CROSSES = 0`. TRAVERSAL canonical reading: **DIAL OR MAGNIFICATION** applies to `A-I` and `B-I` (distinct dial-level falsifiers, shared template, new information per turn) and to `C-I` (distinct substrate levels); **CONTRACTION CHECK** books the three family-level refusals where the whole declared range dies at one family-level constraint. Shadow survival and dial warmth remain search filters ([B]), never receipts.

---

## 12. Explicit no-receipt / no-claim statement

- **No receipt:** this room produced **zero Lean kernel receipts**, zero `.lean` declarations or edits, zero axioms, zero `sorry`/`admit`, zero modified prior papers or scripts, zero new ground scripts, zero new atoms in `closure(Γ73)` beyond `PROPOSALS-73`, `ABSENCE-{A,B,C}-73`, the guard/shortlist ledger, the `BABEL-CONSTRAINTS-73` monotone constraint ledger (`C1..C20`, specification only), the 6 family templates/dial table (§1–§3, §11), and the three `FAMILY-REFUSAL-*-73` bookings, and zero push. All cited kernel statements (`FrontierTierC45.lean`, `FrontierTierC46.lean`, `78b048ea`) and published theorems (Valiant, Cook–Reckhow, BIP16, Vinodchandran, LFKN/GS/KL, Provan–Ball/Goldberg–Jerrum/Sly, Impagliazzo–Wigderson, Beigel 1994, folklore/PSPACE/Aaronson oracles) are **anchors, not receipts produced here**.
- **No claim:** this room claims **no `P = NP`, no `P ≠ NP`, no `#SAT ∈ FP`, no `#SAT ∉ FP`, no `P = NP ⇒ PP = P`, no `PP ≠ P`, no algorithm, no lower bound, no crossing, and no proof** of any candidate A1–A4, B1–B4, or C1–C4. Every candidate is a **PROPOSAL** with `SUPPORT × REACHABILITY × NOVELTY = 1 × 0 × 1 = 0` as an inhabited atom; shadow falsification is a **search/non-relativization diagnostic only** ([B]), never a proof obligation or a kernel receipt. Every absence, family-level refusal, dial-level stop, stop term, price, warmer/colder reading, constraint `C_i`, and shortlist ranking is a formal condition on `closure(Γ73)` and B73; `SPECIFICATION-CONVERGENCE-73 = PARTIAL (necessary envelope only)` is a Ground-1 specification statement, **not** Ground-2 existence, and the essay's "you have already composed the answer" paradox is not claimed as a proof; the universe of polynomial-time machines, oracle worlds, arithmetic/Boolean circuits, proof systems, and future mathematics is unclosed and a compound of infinity ([D]).

**NO P VS NP CLAIM. Circle.**
