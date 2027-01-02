# PvNP Lean

> **This repository contains a Lean-checked conditional theorem `P ≠ NP`, modulo two clearly named open mathematical statements.** No unconditional proof of `P = NP` or `P ≠ NP` exists here.
>
> **FINAL CONDITIONAL P vs NP SYNTHESIS** — [Details](docs/TIER_STATUS.html)

Last updated: 30 Dec 2026. Every committed Lean file compiles with `EXIT=0`, uses only the three standard axioms `propext`, `Classical.choice`, `Quot.sound`, and contains no `sorry`, `admit`, or added axiom. Full derivation history: `record/TETHER_VPVNP_TRANSFER_RECORD.md`; detailed status page: [docs/TIER_STATUS.html](docs/TIER_STATUS.html).

## What Lean proves

### 1. The conditional theorem — `FrontierTierC45.lean`

`p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF ≠ NP encCNF`

In plain English: **if both of the following statements are true, then P ≠ NP.**

- `hAbs`, named `ValiantReceiptAbsence36`, says `#3SAT ∉ FP`: no single fixed polynomial-time program can output the exact number of satisfying assignments of every 3-CNF formula. (The name refers to Valiant's theorem that counting 3-SAT solutions is complete for counting in polynomial time, `#P`.)
- `hPP`, named `PEqNP40 → PPEqP43`, says `P = NP ⇒ PP = P`: if deciding satisfiability is polynomial-time, then deciding whether *more than half* of a polynomial-time randomized computation's paths accept is also polynomial-time. Through the equivalence `PP = P ⇔ #P = FP` proved in the same file, that means a fast SAT decider would give a fast exact counter.

**Why both are needed:** if `P = NP`, the second statement gives a fast exact counter, contradicting the first. Neither statement alone is known to imply `P ≠ NP`; together they are equivalent to it over the lemmas proved here. They cannot simply be assumed as axioms: adding either as an axiom would make the file compile, but `#print axioms` would expose it, so the result would not be a proof of `P ≠ NP`.

### 2. Arora–Barak Lemma 17.7 — `PP = P ⇔ #P = FP`

Proved in both directions in Lean. In plain English: *deciding majority-vote polynomial-time computation is exactly as hard as computing exact solution counts in polynomial time.* This is the bridge that converts a decision-to-counting implication into the contradiction above. Also proved: `#P ⊆ FP ⇒ P = NP`, and `P ≠ NP ⇒ #3SAT ∉ FP`.

### 3. The certificate-shape interface — `FrontierTierC46.lean` (23 theorems)

This file answers: *what would a solution have to look like, and how would Lean use it?*

- `ExactCertShape k`: a fixed-degree-`k` polynomial-time procedure that, given the code of a fast SAT decider, produces a certified exact count. Proved equivalent to `#P ⊆ FP`.
- `HalfCertShape k` and `TieCert`: a fixed-degree-`k` procedure for the strict majority question ("more than `2^{n−1}` solutions?") together with an exact tie predicate (`#SAT(C) = 2^{n−1}`). Proved equivalent to `PP = P`.
- `uncosted_shape_trivial`: with **no** cost bound, such a certificate is trivial — enumerate all `2ⁿ` assignments. This is why *describing* the object is not the same as *paying* the polynomial cost.
- `shape_substitution`, `shape_substitution_exact`, `shape_substitution_half`: proved Lean terms showing that any such cost-paid certificate, together with `hAbs`, yields `P encCNF ≠ NP encCNF` using only the three standard axioms.

The **properties** a solution must have are therefore fully proved. What is missing is **existence at polynomial cost**.

### 4. The exact-equality route — `FrontierTierC48.lean`, `FrontierTierC49.lean`

A shorter route to the same conclusion is formalized in `FrontierTierC48.lean`: if, from the **code** of a polynomial-time SAT decider, one can build a polynomial-time procedure deciding whether two 3-CNF formulas have **exactly the same** number of solutions (zero additive slack), and one has `hAbs`, then Lean derives `P encCNF ≠ NP encCNF` (`exactEquality_arch_into_conditional45`).

That route relies on one further statement, `thresholdComparisonEQ49`: turning an exact-equality test into a "more than half?" test in polynomial time using only equality queries. A published attribution was corrected during this work: **`PP ⊆ P^{C_=P}` is not a theorem** — Green (1993) and Rothe (1999, Thm 4.12) give oracle separations `PP^A ⊄ P^{C_=P^A}`. What is published, and now proved in Lean in `FrontierTierC49.lean`, is `PP ⊆ NP^{C_=P}` (`pp_subset_NPWithOracle_EQOracle48`) and exact tie detection in `P^{C_=P}`. The comments in `FrontierTierC48.lean` were corrected accordingly.

## What is still open, and why current methods do not settle it

Four named statements remain unproved:

- `#3SAT ∉ FP` (`hAbs`);
- `P = NP ⇒ PP = P` (`hPP`);
- polynomial-time exact equality of solution counts, built from the SAT decider's code (`ExactEqualityFromCode56`);
- polynomial-time threshold comparison from equality queries alone (`thresholdComparisonEQ49`).

There are consistent oracle worlds in which each is false: relative to a PSPACE oracle, exact counting is easy (`#P^A ⊆ FP^A`), so `hAbs` fails; relative to a folklore oracle, `P^A = NP^A` while `PP^A ≠ P^A`, so `hPP` fails. Any proof must therefore be **non-relativizing** — it must use the actual description of the formula or the code of the decider, not merely yes/no answers to queries.

Extensive finite-ground and cross-domain work has mapped what such a principle cannot look like. Presence-only yes/no access cannot distinguish a specimen or formula with one solution from one with many (identical all-yes transcripts; one versus two cells in the same state are indistinguishable to any OR-type test). Stoichiometric chemistry does supply exact one-to-one counting once the objects exist, but preparing one molecule per satisfying assignment of an arbitrary 3-CNF formula *is* the `#SAT` computation itself. Thermodynamic-limit approximations blur the exact halfway boundary. No tested algorithm family, recursion scheme, symmetry argument, or published framework crosses the gap. All of these are conditions on the examined ground, not proofs that no new mathematical principle can exist. Exact failing terms and receipts are in `papers/` and `REMAINING_TASKS.md` (edit-only, outside the repository).

## How WATSON searches the field library

The WATSON skill imports `papers/research_field_taxonomy_89.md` (1,303 curated fields with verified Wikipedia links), `papers/constraint_sorted_field_priority_94.json` (every field sorted by its engagement with the 48 named constraints/attributes `C1..C48`, boosted for fields that already use mathematics and for network↔circuit effect-shape transfer), `papers/generative_worklist_94.json`, `papers/self_insert_generative_overlay_92.md` (the general template grafted into each field and use case), and `papers/generative_bond_library_93.json` (the navigable library of generated candidate bonds).

For each field and use case WATSON fills the 9-slot self-insert template (actors, separate currencies, pinned anchor, existence vs exact multiplicity vs exact-half boundary, a generated ordinary-term candidate, preservation under encoding and oracle worlds, banked wall, separate-currency price, typed Lean shape, falsifier), generates at least two candidate bonds and two deeper subcases, then tests each with D1-D5. A qualitative refusal is booked additively as a named constraint and the field list is re-sorted (negative carving), so the search narrows without widening the fixed tolerance. Wikipedia links and generated bonds are search-grade only: only a Lean kernel receipt (`EXIT=0`, the three standard axioms, `0 sorryAx`) can settle a formal statement.

## Current status table

| Statement / Lean file | Status | What Lean checks |
|---|---|---|
| `P ≠ NP` unconditionally | **OPEN** | No proof in either direction; no axiom beyond the three standard ones; no `sorryAx` |
| `FrontierTierC45.lean` — conditional theorem and Lemma 17.7 | **PROVED** | `p_vs_NP_conditional45`; `PP = P ⇔ #P = FP` in both directions |
| `FrontierTierC46.lean` — certificate interface | **PROVED** | 23 theorems: certificate equivalences, cost-free triviality, substitution into `P ≠ NP` |
| `FrontierTierC48.lean` — exact-equality conditional bridge | **PROVED (conditional)** | 15 theorems: an exact-equality decider plus `hAbs` yields `P ≠ NP` |
| `FrontierTierC49.lean` — published `PP ⊆ NP^{C_=P}` | **PROVED** | 9 theorems: majority-decision inclusion, exact tie detection, equivalence of the deterministic threshold step |
| `FrontierTranslation95.lean` — translation & kernel test of top import candidates | **PROVED (0 crossings)** | 30 theorems, strictly the three standard axioms, `0 sorryAx`; all 18 top-ranked field imports reduce to three already-named unpaid bonds (`NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`/`PPEqP43`, `ExactEqualityFromCode56`), plus exact typed equivalences for eight extended leads; no new atom or receipt for `hAbs`/`hPP` |
| `FrontierNewAtom104.lean` — 21 `NEW-ATOM-CANDIDATE` reverse-obligation test | **PROVED (0 crossings)** | 16 theorems, strictly the three standard axioms, `0 sorryAx`; all 20 `EQMemP48 → ∃ k, X k` reverses reduce to `EQMemP48` + `PPSubsetPCeqP48` via Lemma 17.7 and canonical fingerprint `C ↦ (SharpSAT C : ℤ)`; `EpsilonNetHalfSign101 0 k → PPEqP43` and `hAbs → ¬ EpsilonNetHalfSign101 0 k` proved at zero tolerance; no inhabitant of `hAbs` or `hPP` |
| `FrontierComposition113_b02.lean` — new cross-field compositions toward `OrderPredicate110` (`papers/composition_113.md`) | **PROVED (0 crossings)** | 37/37 axiom prints strictly the three standard axioms, `0 sorryAx`; three new cross-field compositions (incidence adjacency min-cut, relay-polarity spanning-tree τ, geometric route critical path) all landed exact kernel-receipted failing terms (capacity saturation at `poly(|C|)`, polarity erasure between `SharpSAT = 2^n` and `SharpSAT = 1`, OR-currency collapse plus `Ω(2^n)` route-table size); `OrderPredicate110` not advanced; b01 `refusal_runtime_budget_113_b01` booked, uncompiled b01 not committed |
| `FrontierThreshold110.lean` — anatomy of the single unpaid link (`papers/threshold_110.md`) | **PROVED (0 crossings)** | 92/92 axiom prints strictly the three standard axioms, `0 sorryAx`; minimal order predicate `OrderPredicate110` with exact relation `EQMemP48 ∧ OrderPredicate110 ↔ PPEqP43 → FingerprintBridge108`; 13-atom lattice: 45 off-diagonal implications proved, 111 not derivable with exact failing terms/oracle separations; equality-only halving adversary lemma; pinned ε-net tightness (`TightSatBound110`) is the exact obstruction to the degenerate `D := false` witness; corpus cross-check finds no existing un-smuggled supplier |
| `FrontierHinge121_b02.lean` — two new C14 non-relativizing mechanisms (`papers/hinge_121.md`) | **PROVED (0 crossings)** | 38/38 axiom prints strictly the three standard axioms, `0 sorryAx`; tautological-variable padding (`SharpSAT (padTautIter121 C m) = 2^m * SharpSAT C`, failing term `padding_ladder_no_halving121`) and canonical-prefix Shannon descent (`canonical_shannon_split121`, failing term `canonical_shannon_needs_count121`); both genuinely non-relativizing via CNF syntax (`v ∉ C.vars`, `isFirst` under `encCNF`) yet count-driven rather than order-driven; b01 `refusal_runtime_budget_121_b01` booked, uncompiled b01 not committed |
| `FrontierAltCycle131_b{01,02}.lean` — Lean cycle-invariance test (`papers/altcycle_131.md`) | **PROVED (0 crossings)** | 2 EXIT=0 receipts, 44/44 axiom prints strictly the three standard axioms, `0 sorryAx`; `tpAlt131_imp_fullTurn131`: TP survives a full alternating turn iff carried by every phase-plus-residual boundary; `alternation_is_invariant_neutral131` gives two explicit models with identical `fan-out → fan-in → mutual → recursive → re-entry` role order, one TP-preserving and one erasing TP at fan-in on `(q, 0)` with no downstream recovery (Lemma 56.1 / Cor 56.2/56.3 shape); seed instantiation reproduces `canonicalFiberSign118_nonneg` at fan-in, `canonical_shannon_needs_count121` + `eqOnly_adversary_no_halving` at fan-out/mutual, zero tolerance at fan-in, Theorem 58.2 floor at re-entry |
| Closure theorem — the field-import program reduces to one binary switch (`papers/closure_theorem_133.md`) | **PROVED (0 crossings; records-only synthesis)** | Composes receipted equivalences `OrderPredicate110 ↔ PPEqP43 ↔ #P = FP ↔ ¬ hAbs`: the entire 1,347-field / 2,694-bond / 1,294-test program reduces to `#3SAT ∈ FP` vs `#3SAT ∉ FP`; `(ground − Ψ_b)` and `(budget − T_b)` are the same switch, so `CROSSES = 0` is invariant; oracle worlds exist on both sides, so no relativizing argument decides it. Barrier on a technique class — not a truth-value theorem, not independence, no unconditional P=NP/P≠NP claim |
| `FrontierBoundary117_b{01,02}.lean` — kernel-checked `CROSSES = 0` boundary (`papers/boundary_117.md`) | **PROVED (0 crossings)** | 2 EXIT=0 receipts (b01 3/3, b02 2/3), 34/34 axiom prints strictly the three standard axioms, `0 sorryAx`; `OrderBond117 ↔ OrderPredicate110 ↔ PPEqP43`, `TieBond117 ↔ EQMemP48`, `EQMemP48 → (OrderBond117 ↔ thresholdComparisonEQ49)`, `CrossesZeroCondition117b02` (protocol-relative no-derivation from tie-only bonds, compatible with order), plus a 4-class forbidden-currency barrier taxonomy; explicitly NOT `¬ OrderPredicate110` and NOT an unconditional impossibility of P=NP or P≠NP |
| `FrontierNonRel118_b{01,02}.lean` — direct non-relativizing construction attempt (`papers/nonrel_118.md`) | **PROVED (0 crossings)** | 2 EXIT=0 receipts attempt 1/3, 34/34 axiom prints strictly the three standard axioms, `0 sorryAx`; three mechanisms attempted: arithmetization/GapP-style sign (failing term `canonicalFiberSign118_nonneg` — all-+1 canonical weights give constant nonnegative sign, no GapP cancellation), uniform diagonalization (failing term `diagonal_shift_gives_no_witness118` + `diagonal_search_full_read_floor118`, fixed-point search costs `SharpSAT C + 1` queries), and counting-fiber/PCP/derandomization transfer check (only `PP ⊆ NP^{C_=P}` and equality tie in cone); honest restricted-fiber `constantFiberOrder118_correct` on constant CNFs only, not `Set.univ`; no face or `OrderPredicate110` advanced |
| `FrontierCountingFiber114_b02.lean` — counting-fiber half in our own currency (`papers/counting_fiber_114.md`) | **PROVED (0 crossings)** | 18/18 axiom prints strictly the three standard axioms, `0 sorryAx`; kernel-graded analogue of `gln`'s `HasCircuitOfLevel.exists_solutionCount_eq`: `exists_solutionCount_eq_114_sharpSAT` gives `(Finset.univ.filter (r C)).card = ∑ w, propIndicator114 (p C (wordOf114 m w))` at `Fintype.card A = 3m + 1`, landing on `SharpSAT C`; separate `[bits]`/`[actions]` price; explicitly NOT a count evaluator and NOT `OrderPredicate110` / `PPSubsetPCeqP48`; b01 `refusal_runtime_budget_114_b01` booked, uncompiled b01 not committed |
| `FrontierConjunction112.lean` — exact equivalence of the two faces (`papers/conjunction_112.md`) | **PROVED (0 crossings)** | 11/11 axiom prints strictly the three standard axioms, `0 sorryAx`; `¬ hAbs ↔ PPEqP43`, `hAbs ∧ hPP ↔ ¬ PEqNP40`, `¬(hAbs ∧ hPP) ↔ PEqNP40`; proving `¬(hAbs ∧ hPP)` IS proving uniform `P = NP`, proving `hAbs ∧ hPP` IS proving uniform `P ≠ NP`; conditional45 hypotheses equivalent to its own conclusion at uniform strength; neither face inhabited |
| `FrontierUnlimited108.lean` — unlimited-budget definitive test of the 30 `NEW-ATOM-CANDIDATE` unpaid reverses (`papers/unlimited_108.md`) | **PROVED (0 crossings)** | 78/78 axiom prints strictly the three standard axioms, `0 sorryAx`; all 30 reverses are neither provable nor refutable unconditionally and are exactly equivalent to `EQMemP48 → FingerprintBridge108` (`∃ k, CanonicalFingerprint103 k`); sole remaining unpaid named ingredient `PPSubsetPCeqP48` ≡ `thresholdComparisonEQ49` (oracle-separable); equality-only binary search fails by three `omega` counterexamples (equality gives the tie but no order); bridge-free zero-tolerance face implications `epsilonNetHalfSign101_zero_imp_hPP` and `epsilonNetHalfSign101_zero_refutes_hAbs`; neither face inhabited |
| `FrontierSubstituteHAbs105.lean` — `ExactCalibratedWitness103` substitute test (`papers/substitute_hAbs_105.md`) | **PROVED (0 crossings)** | 37/37 axiom prints strictly the three standard axioms, `0 sorryAx`; 10/10 top tightened field-native candidates reduce to `SharpPSubsetFP40` / `ExactCertShape k` and are refuted under `hAbs`; `ExactCalibratedWitness103` remains **unpaid** (0/377 at distance 0; closest is `SparseIncoherentRecovery101_empty_inhabited` at distance 1, blocked by `SparseIncoherentRecovery101_no_uniform_lift`); no inhabitant of `hAbs` or `hPP` |
| `FrontierSubstituteHPP106.lean` — manufactured `hPP` substitutes (`papers/substitute_hPP_106.md`) | **PROVED (0 crossings)** | 29/29 axiom prints strictly the three standard axioms, `0 sorryAx`; three refusable substitutes (`HalfThresholdTieSubstitute106`, `CanonicalFingerprintTieSubstitute106`, `HalfSignZeroToleranceSubstitute106`) each with kernel-checked forward `→ PPEqP43`; 9/10 top tightened candidates reduce, 1 new substitute candidate; `BM3FixedCeilingTightened106` unconditionally refuted via `unboundedSharpSAT101`; no substitute inhabited, neither `hAbs` nor `hPP` inhabited |
| Exhaustive kernel sweep of all 709 TIP candidates (`lean/FrontierKernelSweep101_b{01..10}*.lean`, `FrontierKernelSweep104_b{01..05}.lean`, `papers/face_census_103.md`) | **PROVED (0 crossings)** | All 15 batches `EXIT=0` with `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]` and `0 sorryAx` (b01, b03, b06 repaired in fresh-budget rooms after named refusals); 709/709 field-native TIP statements tested: 95 reductions to named atoms, 31 `NEW-ATOM-CANDIDATE`, 12 unconditional refutations, 571 unconditionally inhabited; 108 currency-preserving candidates all substantive. `non_tip_rescreen_107` then rescreened all 1,897 excluded bonds and `FrontierMislabel109_b{01..04}.lean` recovered 61/61 as `REDUCED-TO-NAMED-ATOM` (205/205 within trio, `0 sorryAx`; b01 `[A]` overrun refused and booked): combined 770 tested = 156 reductions, 31 new-atom, 12 refuted, 571 inhabited; `residue_119` then recovered 524/524 `PLAUSIBLE` excluded rows as reductions (10 batches `EXIT=0`, 1,070/1,070 within trio, `0 sorryAx`): `residue_123` then recovered the final 1,314 `WEAK`/`NONE` rows (25 batches `EXIT=0`, 2,661/2,661 within trio, `0 sorryAx`): **all 2,606 library bonds now kernel-tested, 0 untested rows**, 1,897/1,897 excluded rows recovered as genuine reductions; final tally **1,992 reductions, 31 new-atom, 12 refuted, 571 inhabited**; authoritative face breakdown `hAbs` 1,455 / `hPP` 562 / `neither` 589 / `both` 0; neither `hAbs` nor `hPP` inhabited |
| `FrontierRealImport100.lean` — kernel test of real-world solved counterparts | **PROVED (0 crossings)** | 33 theorems, strictly the three standard axioms, `0 sorryAx`; Kirchhoff/Gauss/DLX/Hamming reduce to `MultiplicityFaithfulBasis98 k ↔ SharpPSubsetFP40` (refuted under `hAbs`), vNM EU to `NonRelativizingSignPreservingUpperBond56 hD`, Shannon/Hoare/Martin-Löf/Gödel to `PPEqP43`, Onsager to `PPEqP43 ∧ SharpPSubsetFP40`, DPLL to `SAT ∈ P`; Tomasulo width-bounded scheduling unconditionally refuted; FFK GapP identity proved over ℤ; no new atom or receipt for `hAbs`/`hPP` |
| `hAbs`, `hPP`, `ExactEqualityFromCode56`, `thresholdComparisonEQ49` | **OPEN** | Uninhabited; oracle-separable; not assumed as axioms |
| Cross-domain search (algorithms, biology, chemistry, physics, geometry, logic) | **MAPPED, NO CROSSING** | Exact finite counterexamples and shadow-world obstructions recorded in `papers/` |
| Research-field taxonomy & 3-track generative overlay (`papers/research_field_taxonomy_89.md`, `papers/constraint_sorted_field_priority_94.json`, `papers/generative_worklist_94.json`, `papers/watson_overlay{A,B,C}_*.md`, `papers/generative_bond_library_93.json`, `papers/{priority,worklist,overlay_coverage}_94_addendum.json`, `papers/rescore_120.md`) | **COMPLETE: 1,347/1,347 `TEMPLATE-IMPORT-TESTED`** | Pinned 1,303 curated fields Wikipedia-linked (99.2%) across 131 `C1..C48`-sorted rooms plus 44 append-only core complexity/math labels (ranks 1304..1347, 5 addendum rooms `C-watson-ADD-G38..G42`), 0 missing/extra/overlap, `C1..C229` disjoint, `CROSSES = 0`; 2,694 total bonds (2,606 pinned + 88 new dossiers), 1,865 subcases; all 44 `TEMPLATE-IMPORT-TESTED` with `SUPPORT × REACHABILITY × NOVELTY = 0` |
| `FrontierResidue123_b{01..25}.lean`, `FrontierResidue119_b{01..10}.lean`, `FrontierMislabel109_b{01..04}.lean` — exhaustive kernel test of the full 2,606-bond library (`papers/face_census_103.md`, `papers/residue_123.md`) | **PROVED (0 crossings; 0 untested rows)** | All 1,897 bonds excluded by generating-room paper judgment were genuine reductions (59 `MISLABELLED-TIP` + 522 `PLAUSIBLE` `hAbs` + 2 `PLAUSIBLE` `hPP` + 1,314 `WEAK`/`NONE`), recovered under anti-alias field-native definitions; 25/25 `residue_123` batches `EXIT=0`, 2,661/2,661 axiom prints strictly trio-only, `0 sorryAx`. Final 2,606-row census: 1,992 reductions, 31 new-atom, 571 inhabited, 12 refuted; faces `hAbs` 1,455 / `hPP` 562 / `neither` 589 / `both` 0 |
| `FrontierBoundary117_b{01,02}.lean` + `FrontierNonRel118_b{01,02}.lean` + `FrontierHinge121_b02.lean` — kernel-checked boundary and five non-relativizing mechanisms (`papers/boundary_117.md`, `papers/nonrel_118.md`, `papers/hinge_121.md`) | **PROVED (0 crossings)** | `OrderBond117 ↔ OrderPredicate110 ↔ PPEqP43`, `TieBond117 ↔ EQMemP48`, `EQMemP48 → (OrderBond117 ↔ thresholdComparisonEQ49)`, `CrossesZeroCondition117b02` (protocol-relative no-derivation from tie-only bonds; NOT `¬OrderPredicate110`, NOT an unconditional impossibility of P=NP or P≠NP), 4-class barrier taxonomy; five non-relativizing mechanisms (GapP sign, uniform diagonalization, counting-fiber transfer, tautological-variable padding, canonical-prefix Shannon descent) all hit exact kernel-checked failing terms |
| `papers/independence_122.md` — proof-theoretic independence scoping | **NEGATIVE CARVING (no independence result known)** | 20-source literature audit: no proof is known that full unbounded oracle-free P=NP is independent of PA or ZFC; weak bounded arithmetic unprovability for strong circuit lower bounds only; Shoenfield absoluteness blocks forcing on arithmetical sentences; oracle separations are not nonstandard models; exact conditional impact map on our named statements; finite failed-proof data cannot establish a Π⁰₁ universal negative; MANUFACTURE refused |

## Historical corridor state (snapshot, Run 1760 — retained, NOT current status)

P vs NP remains **OPEN**. No receipt in either direction exists in this repository, and no circuit lower bound is attempted or banked (route ceiling). The standing open objects are unchanged and precisely characterized: slot (ii) / the general-grade universal audit atom (owed), priced actions R1/R2/R3 (unpriced at general grade), and the cross-kind identity bond (named, not exhibited). Kernel receipts banked so far are TOY or TOY-SCHEMA grade (selection/flattening toys GB-1/GB-3/GC-1, facsimile bank, acceptance-layer specs, CF upstream correspondence proved at generable grade, Run 1759), each independently recompiled and hash-verified, none filling slot (ii) or crossing grade. Six-question audits and granularity syntheses are banked per thread in `papers/`; the visual maps (one web/two readings, where the gap is, atom spec, folding vs bounds, origin lineages) are on the generated site page `search_maps.html`. Standing discipline principles: named ≠ paid, spec ≠ receipt, and dependency forcing ≠ supplying with structural exhibition = supplying at its grade (Run 1734). Full derivation history: `record/TETHER_VPVNP_TRANSFER_RECORD.md`.

| Question | Status | Created | Last modified | Proof |
|---|---|---|---|---|
| P vs NP | **OPEN** (no claim, no receipt, no crossing) | n/a | n/a | n/a |
| Rung 1: 3-point antichecker vs 1-term DNFs, every n >= 4 | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| Rung 2: 5-point set vs 2-term DNFs, n = 8 | **CLOSED (proven)** | 30 Nov 2026, 14:28 | 30 Nov 2026, 20:08 | [Rung2.lean](lean/LeanReceipts/Rung2.lean) |
| Rung 3: 6-point set vs 3-term DNFs, n = 8 | **CLOSED (proven)** | 30 Nov 2026, 20:13 | 30 Nov 2026, 20:13 | [Rung3.lean](lean/LeanReceipts/Rung3.lean) |
| The s = 2 wall (a 2-term DNF correct on the 3-point set) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| COLLAPSE n = 7 (SAT_7 has a 3-term DNF) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| COLLAPSE n = 10 (a 13-term DNF) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| WITNESS n = 10 (balanced, 59,049 patterns) | **CLOSED (proven)** | 30 Nov 2026, 15:47 | 30 Nov 2026, 16:02 | [Solution.lean](lean/LeanReceipts/Solution.lean) |
| WITNESS n = 12 (chunked certification) | **CLOSED (proven)** | 30 Nov 2026, 13:56 | 30 Nov 2026, 17:00 | [Chunk12.lean](lean/LeanReceipts/Chunk12.lean) |
| Rung 4: 10-point set vs 4-term DNFs, n = 8 | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung4.lean](lean/LeanReceipts/Rung4.lean) |
| Rung 5 (the n=8 WITNESS ceiling): certificate subset vs 5-term DNFs | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung5.lean](lean/LeanReceipts/Rung5.lean) |
| Rung 6 / the n=8 ceiling: SAT_8 has a 6-term DNF (COLLAPSE) | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung6.lean](lean/LeanReceipts/Rung6.lean) |
| The minimum DNF size for SAT_8 is exactly 6 (both sides certified) | **CLOSED (proven)** | 1 Dec 2026 | 1 Dec 2026 | [Rung6.lean](lean/LeanReceipts/Rung6.lean) + [Rung5.lean](lean/LeanReceipts/Rung5.lean) |
| The s = 12 WITNESS (the fractional regime, n = 10): no 12-term DNF of length-10 terms is correct on the 51-point weighted certificate A12w (18 weighted ON points, total scaled weight 25; every pattern either errs on an OFF point or carries load <= 2; 25 > 12 * 2 = 24) | **CLOSED (proven)** | 2 Dec 2026 | 2 Dec 2026 | [ScratchS.lean](lean/LeanReceipts/ScratchS.lean) + [Rung12w.lean](lean/LeanReceipts/Rung12w.lean) |
| Terminal rung 1: the s = 2 scan receipt (packingcert_s2, apex_family_s2 - the family's first member, on the stronger PackingCert side) | **CLOSED (proven)** | 7 Dec 2026 | 7 Dec 2026 | [ApexInstances2.lean](lean/LeanReceipts/ApexInstances2.lean) |
| Terminal rung 2: the census-generator mint (B5QCensusGen - the structural invariant over the recursion, zero decides) | **CLOSED (proven, [propext]-pure)** | 7 Dec 2026 | 7 Dec 2026 | [B5QCensusGen.lean](lean/LeanReceipts/B5QCensusGen.lean) |
| The strata s = 3/4/5 at n = 8 (each a mechanical clone of the s = 2 chain, Python ground truth first) | **CLOSED (proven)** at exact parity with the s = 12 landing | 7 Dec 2026 | 7 Dec 2026 | [ApexInstances3.lean](lean/LeanReceipts/ApexInstances3.lean) |
| TASK A: the complement seal formalized (NP != coNP as a HYPOTHESIS implies EF not p-bounded in the toy; the canary verified three ways - HYPOTHESIS PRESERVED, never discharged) | **CLOSED (proven)** | 7 Dec 2026 | 7 Dec 2026 | [ConditionalComplementSeal.lean](lean/LeanReceipts/ConditionalComplementSeal.lean) |
| TASK B1: the EF toy + the EF-vs-Frege toy separation, BOTH SIDES (the extension-free fragment proves no proof of Astar; Classical.choice never spent) | **CLOSED (proven)** | 7 Dec 2026 | 7 Dec 2026 | [ToyEFSep.lean](lean/LeanReceipts/ToyEFSep.lean) |
| The EF toy's size-separation datum (the eR-tower family: toy-EF scales linearly at 2k+3, kernel-checked; the toy-Frege fragment proves nothing at any depth - the gap is a datum, not just a system fact) | **CLOSED (proven)** | 7 Dec 2026 | 7 Dec 2026 | [ToyEFTower.lean](lean/LeanReceipts/ToyEFTower.lean) |
| The S1_2 toy artifact (the toy bounded-arithmetic theory: 13 constructors incl. axBInd - the bounded-induction schema as the S1_2's defining rule - plus the soundness and the first derivation instances) | **CLOSED (proven)** | 7 Dec 2026 | 7 Dec 2026 | [ToyS12.lean](lean/LeanReceipts/ToyS12.lean) |
| The premise builders' toy artifacts (E-hardness Run 800; EF Run 811; S1_2 Run 814c; OWF Run 821) - each advances its Target NAME + TOY ARTIFACT, **TARGET NOT DISCHARGED** | **CLOSED (toys: ALL FOUR) / OPEN (premises)** | 7 Dec 2026 | 7 Dec 2026 | [PremiseEHardToy.lean](lean/LeanReceipts/PremiseEHardToy.lean) |
| The falsifier map's additions: the O4 width-flip obstruction (the failed-decode class flips FALSE->TRUE at wider widths - the greedy parser's arm-by-arm completion; 12 of A12w's 13 F-class OFF points flip) | **CLOSED (proven, [propext]-pure, zero decides)** | 7 Dec 2026 | 7 Dec 2026 | [Q11WidthFlip.lean](lean/LeanReceipts/Q11WidthFlip.lean) |
| Three new minDNF lower bounds from the banked witnesses (n = 12: >= 28; n = 14: >= 33; n = 16: >= 20) | **BANKED (Python ground)** | 7 Dec 2026 | 7 Dec 2026 | record run 814 |
| The literature sweep (Q10): the antichecker name PRE-EXISTS - Lipton-Young 1994; Krajicek 2017 (ECCC TR17-144, Def 4.11); Oliveira-Pich-Santhanam 2019/2021's Anti-Checker Hypothesis as the nearest open object - the novelty claim SCOPED TO THE DELTAS (explicit kernel-certified constructions; the quantified strata data; the uniform-in-(n,s) generator, open in both) | **BANKED (the SEARCHED stamp)** | 7 Dec 2026 | 7 Dec 2026 | record run 815 |
| The window-family induction (the per-(n,s) generator genWindow; the certificate-lift route PROVED; the four packing roots bound; the valuation-half LANDED: `satOfBits_pad_succ` + the four PadSlotAll fills) | **CAPSTONE UNCONDITIONAL**: `covered_grid_unconditional` : for every s ∈ {2..5}, every depth d, every s-term DNF, the kill at (8+d, s) with NO hypotheses | 7 Dec 2026 | 7 Dec 2026 | [WFamilyPadSlotVal.lean](lean/LeanReceipts/WFamilyPadSlotVal.lean) |
| **The s = 6-11 strata builds at n = 10 - OPEN, AWAITING TAKER** (the recipe proven 4x; the generators gen_scan_stratum_map.py + gen_scan_stratum_lean.py + rung_n10.py published; Run 816's complete Python ground truth banked as the prerequisite - the bool-semantics caveat voided by that table; ~2 h/file on a >= 64 GB machine; this machine's kills recorded at 41.6/40.6/31.6/20.4 GB) | **OPEN (handed off - Runs 806/809b)**; disputes via the issue templates | open | open | [limitations.html](docs/limitations.html) |
| The coverage-form capstone (the window family's completion-VALUE form: the n = 6 pair unconditional via the unsat-completion mechanism, the n = 8 pair banked with the persistent flip; cov_flip_dichotomy; coverage_packing_asymmetry consuming both capstones) | **CLOSED (proven)** | 7 Dec 2026 | 7 Dec 2026 | record run 863 |
| The range theorem (`R(n) = floor((k(n)-1)/2) <= floor(n/2) - 1`, slope exactly 1/2, zero fitted constants) | **CLOSED (proven)** | Dec 2026 | Dec 2026 | record run 908 |
| The seam coverage law: `coverage_full` (the carry implies the cap, proven for every n) with the per-width supply cap `maxI(n) <= n - 2` discharged in Lean at the enumerated 5..9 window (`full_coverage_window`); the kit's 8 accept-preservation lemmas as proven general theorems | **CLOSED (proven)** | 10 Dec 2026 | 10 Dec 2026 | [SeamCoverage.lean](banks/seam/SeamCoverage.lean) |
| The Tether's core certified in Lean (36 theorems at the corridor's standard: the semantic core, gates, and layers, in the standalone tether-lean repository, barrel-building green) | **CLOSED (proven)** | 12 Dec 2026 | 12 Dec 2026 | [tether-lean](https://github.com/IsaiahN/tether-lean) |
| The Tether library's first full barrel build (10,034 jobs, exit 0, at the axiom norm throughout; the one cross-module collision - two `capstone_row` declarations - caught and renamed) | **CLOSED (build receipt)** | 13 Dec 2026 | 13 Dec 2026 | [tether-lean](https://github.com/IsaiahN/tether-lean) |
| The kernel-checked Cryptomania chain link (at toy spec grade, the chain's implication stated and checked: the P = NP horn implies nothing is one-way; the conditional's premise - Cryptomania itself - stays unproven, never claimed) | **CLOSED (proven, toy spec)** | 13 Dec 2026 | 13 Dec 2026 | [CryptoChainSpec.lean](lean/CryptoChainSpec.lean) |
| The one-way-function frontier matrix (four-question matrix; the average-case frontier sits one polylog factor from excluding Pessiland - a measured frontier statement, rooms graded owed/held per row, no world selected) | **BANKED (frontier map)** | 14 Dec 2026 | 14 Dec 2026 | [loop_matrix_frame.md](papers/loop_matrix_frame.md) + [loop_approximator.md](papers/loop_approximator.md) |
| The two-currencies separation: no scalarization is faithful to both coordinate orders of the cost pair (bits, actions) - Pareto-incomparable pair `(2,0)`/`(0,1)`; the sum prefers the scan where the toy world rejects it | **CLOSED (proven)** | 16 Dec 2026 | 16 Dec 2026 | [TwoCurrencies.lean](lean/TwoCurrencies.lean) |
| The flattening lemma (ask the whole adaptive envelope, then replay offline: the flattened run returns the adaptive run's output for every oracle; envelope arithmetic proved; zero Classical.choice, clean grade) | **CLOSED (proven)** | 16 Dec 2026 | 16 Dec 2026 | [Flattening.lean](lean/Flattening.lean) |
| The TDP acceptance admission at toy grade, six faces: sectionwise closed-form kill, sectionwise backdoor kill, permutation face, trapdoor correctness, budget kill at the measured band (minimum failure 4 of 7 cells over all 56 pairs, computed not chosen), degree face (escapes every degree-4 map over all 16,807 tuples per key, tight against exact degree 5); the toy key's recoverability stated as a theorem, hiding enforced as a declared syntactic convention | **CLOSED (proven at toy grade)**; the real trapdoor class and the toy-scale lift stay priced | 16 Dec 2026 | 16 Dec 2026 | [TdpAcceptSpec.lean](lean/TdpAcceptSpec.lean) |
| The composed instrument receipt (the six banked toy receipts composed: universal property over the 8-member class, the x = 6 generalization-gap violator outside the class, the non-producing verifier; clean grade, independently rebuilt byte-identical) | **CLOSED (proven, toy grade)** | 17 Dec 2026 | 17 Dec 2026 | [ComposedInstrumentToy.lean](lean/ComposedInstrumentToy.lean) |
| The minimum viable structure as a real object (MV1-MV5 proved on the concrete banked model; the violating arrangement real and outside the certified class; the origin-not-existence collision capstone) | **CLOSED (proven, clean grade, toy)** | 17 Dec 2026 | 17 Dec 2026 | [InputArrangementToy.lean](lean/InputArrangementToy.lean) |
| The facsimile bank: all eleven banked facsimiles gathered unchanged into one kernel-checked receipt under a single axiom audit (grades stamped, never merged) | **CLOSED (proven, toy)** | 17 Dec 2026 | 17 Dec 2026 | [FacsimileBank.lean](lean/FacsimileBank.lean) |
| The verifier-seat receipt (256 candidates, 16 fingerprints; checking accepts/rejects with a collision theorem - distinct candidates, equal fingerprint, checking cannot author a candidate; TOY stamp) | **CLOSED (proven at finite grade)** | 17 Dec 2026 | 17 Dec 2026 | [VerifierSeatToy.lean](lean/VerifierSeatToy.lean) |
| The summary paper current version (v15, retitled: Conditional P != NP theorem, the certificate shape, and the barrier rooms; every stratum through Run 1825 carried with run stamps and falsifiers) | **BANKED (deposit)** | 29 Dec 2026 | 29 Dec 2026 | [doi:10.5281/zenodo.25766636](https://doi.org/10.5281/zenodo.25766636) |
| RandomInjToy built clean (the random-injection toy olean rebuilt and independently re-verified, EXIT 0, clean grade; the representation lesson from the earlier not-built attempt banked with it) | **CLOSED (proven, clean grade)** | 16 Dec 2026 | 18 Dec 2026 | [RandomInjToy.lean](lean/RandomInjToy.lean) |
| The lineage and descent frontier wave (Runs 1587-1610: the HN26 factor gap not closed in opened sources; two invariant sets banked; no finite-model container for PPT; typed gap analysis; descent, proof-valued-hybrid, and PCP-step-at-O searches not found; the meet-in-the-middle synthesis of the forward and backward reconstruction rooms; the LP-pair and ZK-bridge kernel gaps named unfilled - all closed at their named grades, NOT FOUND never ABSENT, the atom still owed) | **BANKED (frontier closures)** | 18 Dec 2026 | 18 Dec 2026 | [room_cd_meet_in_middle.md](papers/room_cd_meet_in_middle.md) |
| Price facsimile paid at toy grade (TwoCurrencyToy2: the two-currency price seat re-derived, 26 audited theorems, the separation axiom-free; counted as one fact with the banked TwoCurrencies, grade stamped) | **CLOSED (proven, toy grade)** | 18 Dec 2026 | 18 Dec 2026 | [TwoCurrencyToy2.lean](lean/TwoCurrencyToy2.lean) |
| Bond facsimile paid at finite grade (ZkBondSeatToy: distinct kinds, conversion, non-producing bond-check verifier; honest refusals - overlap is not a bond, state is not from operands; independently recompiled, hash-matched) | **CLOSED (proven, toy grade)** | 18 Dec 2026 | 18 Dec 2026 | [ZkBondSeatToy.lean](lean/ZkBondSeatToy.lean) |
| SelectionToy: flattening-scope commuting histories paid at toy grade (commuting fragment definitionally flat; order-sensitive fragment separated over all short candidates; selection cases under a stated exclusivity premise) | **CLOSED (proven, toy grade)** | 18 Dec 2026 | 18 Dec 2026 | [SelectionToy.lean](lean/SelectionToy.lean) |
| FoldBoundsToy: fold-bound separation proved at toy grade (one folded graph, two disciplines; agree iff depth <= 2, witness separates at depth 3; exact unsummed prices) | **CLOSED (proven, toy grade)** | 18 Dec 2026 | 18 Dec 2026 | [FoldBoundsToy.lean](lean/FoldBoundsToy.lean) |
| UniformFamilyToy: uniform-family separation schema paid (one process family for all n by induction; agreement iff length <= b1(n); exact price functions; toy-schema grade) | **CLOSED (proven, toy-schema grade)** | 18 Dec 2026 | 18 Dec 2026 | [UniformFamilyToy.lean](lean/UniformFamilyToy.lean) |
| GenerableBridgeToy: facsimile-grade correspondence sub-stamps (corridor-shape conversions refuted with supplied counterexamples; the upstream-import correspondence named as the next piece, not built this pass) | **BANKED (facsimile grade)** | 18 Dec 2026 | 18 Dec 2026 | [GenerableBridgeToy.lean](lean/GenerableBridgeToy.lean) |
| UpstreamGenerableToy: upstream correspondence proved at generable grade over the actual upstream definitions (corridor-to-generable direction; choice enters only through upstream theorems and is reported) | **CLOSED (proven, generable grade)** | 18 Dec 2026 | 18 Dec 2026 | [UpstreamGenerableToy.lean](lean/UpstreamGenerableToy.lean) |
| CorridorLiftToy: the named corridor lift refuted at generable grade (the lifted map is polynomial both ways but not injective, hence not one-way; the implication fails for that named pair) | **REFUTED (named lift, generable grade)** | 18 Dec 2026 | 18 Dec 2026 | [CorridorLiftToy.lean](lean/CorridorLiftToy.lean) |
| CrossingsFaceToy: crossings faces proved at correspondence grade | **CLOSED (proven, correspondence grade)** | 18 Dec 2026 | 18 Dec 2026 | [CrossingsFaceToy.lean](lean/CrossingsFaceToy.lean) |
| OtherLiftToy: other-lift classification refuted per named family | **CLOSED (refuted per named family)** | 18 Dec 2026 | 18 Dec 2026 | [OtherLiftToy.lean](lean/OtherLiftToy.lean) |
| DiamondBlowupToy: unfolding blowup proved at toy-schema grade | **CLOSED (proven, toy-schema grade)** | 19 Dec 2026 | 19 Dec 2026 | [DiamondBlowupToy.lean](lean/DiamondBlowupToy.lean) |
| InstrumentSchemaToy: instrument schema proved at toy-schema grade | **CLOSED (proven, toy-schema grade)** | 19 Dec 2026 | 19 Dec 2026 | [InstrumentSchemaToy.lean](lean/InstrumentSchemaToy.lean) |
| The GM-GP analyses and the GQ slot-(ii) invention watch (Runs 1771-1794: remainder linear law refuted with the s=6 regime break; re-reading audit scheme and pilot; reading-transform price collation; contact transport inventory; the slot-(ii) watch killing F6/F4/F7 and six composites at named slots until the queue exhausted; projection taxonomy note; library mining assessed - all closed at their named grades, the atom still owed) | **BANKED (document wave)** | 18 Dec 2026 | 19 Dec 2026 | [room_gq1_slotii_watch.md](papers/room_gq1_slotii_watch.md) + [projection_taxonomy.md](papers/projection_taxonomy.md) |
| Figure 14 (The Readings Projections, provisional) enters the canonical set: six readings as projections of one web, superposition defined and paradox dissolved by contact, the complete statement (collapse or completion) named open | **BANKED (framework; provisional)** | 12 Dec 2026 | 12 Dec 2026 | [Figure_14_The_Readings_Projections.svg](https://github.com/IsaiahN/tether-lean/blob/main/figures/svg/Figure_14_The_Six_Readings.svg) |
| The general-s step (a uniform antichecker generator) | **OPEN, frontier-priced** | open problems | | |
| EF not p-bounded; S1_2-provable anticheckers; E-hardness; OWFs | **OPEN, frontier-priced** | open problems | | |
| Depth-2 → depth-3 boundary (read-layer exchangeability; scoped negative, ground-certified; no poly-size state, natural or non-natural) | **BANKED (measured, Python ground)** | 23 Dec 2026 | 23 Dec 2026 | [findings_meaning.md](papers/findings_meaning.md) |
| Tier B depth-2 THR∘THR CAPP ("the mint"): `hL` closed; Thm 5.2 + `sens_bound` reduced to two named residues | **PARTIAL (kernel)** | 23 Dec 2026 | 23 Dec 2026 | [FrontierB3bMint.lean](lean/FrontierB3bMint.lean) (`9df97c2e`) |
| P = NP or P != NP | **OPEN** | n/a | n/a | n/a |

The Created and Last modified columns are the file-system times of the proof source that
carries the receipt (NTFS creation and last-write, read by the sync script on every publish),
so they cannot drift from the artifact.

What "CLOSED (proven)" means here: the statement is compiled and checked by the Lean 4 kernel
(pure core, version 4.36.0), with each receipt's axiom profile printed by the
checker scripts and consolidated in the generated [axioms.html](docs/axioms.html) - regenerated
on every sync; the generated page owns the norm, never a hand-written claim. No `sorryAx` anywhere. The axiom norm is per-theorem and audited (Run 794's consolidation sweep, 41 headline theorems, zero deviations): the certified norm is `[propext, Classical.choice, Quot.sound]` (Classical.choice enters via core's simp-proven list lemmas), with 8+ headlines stricter (`[propext, Quot.sound]` or `[propext]` pure). The Python ground agrees
with every Lean receipt by brute force.

---

## Transcript and security

- The full session transcript is published SANITIZED (full export through 31 Dec 2026, session `ses_debb546a6ffeSRnqzUtLl94cfG`, 1,162,914 lines): repo copy [record/p_np_session_transcript_2026-12-31.md.gz](record/p_np_session_transcript_2026-12-31.md.gz) (28.2 MB gzip, replacing the 7 Dec 28.2 MB snapshot so repo weight is unchanged), and the plain 105 MB markdown as a [GitHub Release asset](https://github.com/IsaiahN/PvNP-Lean/releases/download/transcript-2026-12-31/pvnp-lean-proof-transcript_2026-12-31.md) (outside git history, avoiding GitHub's 100 MB per-file limit). Redaction pass: 2 distinct GitHub PATs (4 occurrences), 8 URL-credential strings, 133 secret-file path references, 10,964 local user paths, 5,085 session IDs, 1,239 automation IDs, 15 personal emails; 0 residual secret matches verified before commit.
- The exposed token was ROTATED (the user action, confirmed); Push Protection is the last line of defense, not the first.
- The redaction pass is a MANDATORY pipeline step for any future transcript export; no unsanitized artifact ever reaches the remote.

## What this is

This repository is the receipt layer of a longer research record. The program: turn the
P vs NP question into a ladder of small statements, prove each one in a machine checker, and
measure how the ladder behaves. The toy setting is SAT_n over dense padded binary formula
encodings, with s-term DNFs as the proxy circuit class. The point of the toy is not to solve
P vs NP. The point is to have a place where every step is either machine-checked or explicitly
priced, so that nothing quietly becomes a claim.

The master derivation record (1,825 counted run-lines through Run 1825, each stamped with what was
found, what was wrong, and what would reverse it) is in `record/`. The interactive maps are in `docs/`
(the live counts regenerate from the record: [status](https://isaiahn.github.io/PvNP-Lean/status.html)).

## What has been proven (the novel parts)

1. **The canonical 3-point antichecker, uniform in n.** For every n >= 4, three explicit points
   kill every 1-term DNF pattern for SAT_n. Proven by case analysis in Lean: five miss cases and
   one covering case. No enumeration. This is the only rung with a closed form so far.
2. **The dual-measure method.** Rungs 2 and 3 are certified by a counting argument rather than
   enumeration: place the uniform measure on the ON points of the antichecker set; if every
   subcube avoiding the OFF points covers at most M ON points, and the ON mass exceeds s*M, then
   no s-term DNF is correct on the set (a cover would give mass at most s*M). Rung 2: M = 1,
   mass 3 > 2. Rung 3: M = 1, mass 4 > 3. The M = 1 claim itself is verified by a complete scan
   of all 3^8 = 6,561 subcubes at the Python ground, and the per-pair geometry (a cube covering
   two ON points must contain an OFF point) is proven in Lean by case analysis.
3. **The Pointwise3 / stepSat / geo_gen machinery.** The Lean formalization of the per-pair
   geometry as one induction with no hypothesis threading: a pointwise triple-relation
   (`Pointwise3`), a per-position fact (`stepSat`), a recursion (`geo_gen`), then generated
   pigeonhole trees. Rung 3's proof reuses rung 2's machinery verbatim; the pigeonhole tree
   (4 points in 3 cubes) is generated programmatically.
4. **The certified sharp-threshold fact.** At polynomial size, witness = separation. The rungs
   do not stack: the last rung is as hard as the whole problem. This is the reason the ladder is
   a measuring instrument and not a staircase.
5. **The per-k trichotomy and the fixed-n ceiling.** For each problem size k there are three
   possible worlds: WITNESS (an antichecker set exists and is printable), GAP (it exists but is
   not printable), COLLAPSE (a small circuit/DNF classifies everything correctly). At any fixed
   n the rung ladder terminates: past the minimum DNF size for SAT_n, no antichecker can exist,
   so the fixed-n ladder ends in COLLAPSE. n = 7 is the worked example: SAT_7 has a 3-term DNF,
   so no antichecker exists there at all (receipt7).
6. **The chunked certification pattern.** The n = 12 witness is certified as 32 independent
   chunks of 2^15 checks each, the receipt being the conjunction of the chunk propositions.
   This circumvents the memory axis of the kernel's limits and is the template for scaling the
   finite checks.

## What is not proven
1. **The s-strata beyond the certified ones.** The table's rung 4-6 rows are the n = 8
   WITNESS rungs - CLOSED (proven, 1 Dec 2026; the oleans verify). The open axis is the
   S-STRATA ladder: s = 1 closed at the UniformLadder-consumption level; **s = 2..5 CLOSED at
   exact parity** with the s = 12 landing (Run 804: four certified members, all on the stronger
   PackingCert side; the n = 8 window s = 1..5 fully bound); **s = 6..11 at n = 10 are OPEN,
   AWAITING TAKER** - handed off per Runs 806/809b (the recipe proven 4x, the generators
   published, Run 816's complete Python ground truth banked as the prerequisite; ~2 h/file on a
   >= 64 GB machine - this machine's kills recorded at 41.6/40.6/31.6/20.4 GB). The
   dual-measure pattern that closed the early strata (M = 1) breaks where M = 2 appears (the
   mixed certificate: per-pair geometry plus a separate argument for the co-coverable pairs).
2. **The general-s step.** A uniform generator: for every budget s, produce a small antichecker
   set with a short proof that it kills every s-term DNF. THE LITERATURE: the object exists
   under the name ANTICHECKER (Lipton-Young 1994; Krajicek 2017, ECCC TR17-144 Def 4.11;
   Oliveira-Pich-Santhanam 2019/2021's Anti-Checker Hypothesis as the nearest open object).
   The novelty claim SCOPES TO THE DELTAS (Run 815): explicit kernel-certified DNF-instrument
   constructions, the quantified strata data (integral -> fractional, nu* = 12.5), and the
   uniform-in-(n,s) generator - open in BOTH the literature and this record. It is not testable
   by finite computation; it is provable or refutable only by new mathematics. If found in
   feasible form with S1_2-provable correctness, it discharges one of the four open Targets
   and the general-s step at once.
3. **The four open Targets.** EF not p-bounded; S1_2-provable anticheckers; E-hardness
   (a hard truth table as the generator's input); one-way functions. Each now carries its
   NAME + TOY ARTIFACT (E-hardness Run 800; EF Run 811 - plus the size-separation datum;
   S1_2 Run 814c) and **NONE IS DISCHARGED**: the toy artifacts are derivative
   instrument-building - never evidence about the real objects. Each is priced at the
   frontier, certified three independent ways, and none is discounted.

4. **P vs NP itself.** Nothing in this repository proves, disproves, or approximates P = NP.
   The word "receipt" in this repo always means a machine-checked statement about the toy. The terminal P=?NP receipt is NOT DELIVERED (runs 210/795 verbatim).

## The shape of what an answer must look like

The record reduces the question to a truth table with two leaves and a standing cell:

- **WITNESS leaf (P != NP side):** an explicit, printable antichecker: a small set A of inputs
  and a verifier showing every polynomial-size circuit errs on A, plus the print chain (the
  construction is feasible and its correctness is provable in the weak theory). The rungs are
  finite, hand-sized rehearsals of this leaf.
- **COLLAPSE leaf (P = NP side):** an explicit small circuit (or DNF term family) that
  classifies SAT correctly at some n where anticheckers were hoped for. receipt7 is the toy
  version: SAT_7 genuinely has a 3-term DNF, so the n = 7 ladder is empty.
- **GAP (where we stand):** antichecker sets exist for the budgets tested but are not printable
  by any known efficient procedure. The Kabanets-Cai wall is the certified reason: an efficient
  procedure that finds hardness certificates would be an easy natural property breaking
  pseudorandom generators.

Any resolution of P vs NP through this lineage must land on one of the two leaves with a
ground-certified receipt: a finite object (a set and verifier, or a circuit) plus a
machine-checked correctness proof. Conditional implications do not land; they are recorded as
filters.

## The conditionals (proved implications in the map)

The map around the ladder holds one composition, eight inclusion rules and three proved
conditional implications. The load-bearing ones:

- **The complement-seal route:** NP != coNP implies EF not p-bounded. This is the cheapest
  known edge into the print chain, and it is one-directional.
- **The Upton-Young conditionality:** antichecker set existence is conditional on hardness
  premises. The set A in the WITNESS leaf does not come for free; it is exactly as hard as the
  hardness premise feeding it.
- **The Kabanets-Cai wall:** an efficient hardness-certifying test would break natural proofs
  and pseudorandom generators. This is the standing reason no one has built the generator.

Each conditional is recorded with its reversal condition. Convergence, analogies and agent
flags are filters, downgraded on sight (see `record/reverser_flag_notice.md`).

## The collapse on certain levels

Two collapse phenomena are certified and should not be confused:

1. **The fixed-n ceiling.** At any fixed problem size n, the antichecker ladder terminates:
   past the minimum DNF size of SAT_n every point set is correctly classified by some s-term
   DNF, so the ladder's last rung is a COLLAPSE receipt. This is a feature of the instrument:
   each n gives a bounded measurement window, not an ascent.
2. **The small-n collapse.** At n = 7 the collapse happens immediately (a 3-term DNF for SAT_7
   exists), which is why the WITNESS receipts start at n = 8. The boundary between COLLAPSE and
   WITNESS as n grows is itself measured (n = 7: COLLAPSE; n = 8, 10, 12: WITNESS at growing
   set sizes; the minimum DNF size at n = 10 is 13 terms).

## Repository layout

```
PvNP-Lean/
├── README.md            this status board and guide
├── lean/                the LeanReceipts package (pure Lean core 4.36.0)
│   ├── LeanReceipts/    Statement, Solution, Rung2, Rung3, Chunk12, Challenge
│   ├── scripts/         axiom-purity and receipt checkers
│   └── lakefile.toml, lean-toolchain
├── runs/                the run data: extraction, generation, closure, verification scripts
├── record/              the master derivation record, the census, the notices, the data files
└── docs/                the interactive maps and the converted documents (cross-linked; served by GitHub Pages)
```

## Verify

```
cd lean
lake build
lake env lean scripts/PrintAxioms.lean
```

Expected: the build completes with warnings only in Challenge.lean (the `sorry` frontier is
there by design: it mirrors what is proven so the gap between claimed and proven is visible).
PrintAxioms prints each receipt's axiom list; the honest profile is PER-THEOREM - the certified
norm `[propext, Classical.choice, Quot.sound]` for several headlines (Run 794), stricter for the rest
(`[propext, Quot.sound]` or `[propext]` pure): the generated [axioms.html](docs/axioms.html) owns it.

## The maps and documents

- [Literature graph](docs/problem_space_graph.html): the L0-L5 map of the literature and the import ledger.
- [P vs NP Venn](docs/p_np_venn.html): the grounded Euler-Venn map of the problem space.
- [Proto instrument](docs/proto_instrument.html): the failing-residual instrument.
- [The record](docs/record.html): all runs, stamped (the live count: [status](https://isaiahn.github.io/PvNP-Lean/status.html)).
- [The census](docs/census.html): theorem classes and ranks.
- [The truth table](docs/truth_table.html): the per-k trichotomy data.
- [The receipts](docs/receipts.html): the Lean artifact guide.
- [Why this program exists](docs/why.html): the deep why, in full.

## Why this program exists

The short version: not to win, but to make sure that if the win is reachable from here,
everything between here and there is already built and already true.

- **Why a toy ladder instead of direct attacks:** every known technique for P vs NP dies on a
  certified wall (relativization, natural proofs, algebrization). So the record builds the
  small things that must be true if the big thing is true, and measures how they grow. If
  P != NP, antichecker sets exist and are printable at every scale. If P = NP, small DNFs
  compute SAT at checkable sizes. Either way the toy tells the truth, because everything in it
  is machine-checked.
- **Why Lean:** the failure mode of this work is not being wrong; it is thinking you are right.
  A claim that is not machine-checked is a filter, never a verdict. Lean's kernel is the one
  judge that cannot be sweet-talked.
- **Why the ladder's shape matters:** the rungs are rehearsals of the WITNESS leaf; the
  COLLAPSE receipts (n=7, n=8) are rehearsals of the other leaf; and the place where the
  certificate's form changes (the integral-to-fractional transition at s=12) is data any
  closed-form proof must explain.
- **Why keep circling:** the residual either shrinks or the wall gets located more precisely.
  Neither is a reason to stop. The only stopping condition is a ground-certified receipt.

The full statement: [Why this program exists](docs/why.html).

## A note on honesty

The figures and the method this record runs on (the Tether figures and WATSON) are cited in the
record. The Tether figures come in two layers: the V4 slides are the presentation layer, and the
original long texts are the archival layer, kept verbatim as
`figures/FIGURES_TEXT_ARCHIVE_pre-V4.md` in the tether and tether-lean repositories (source
commit `9d5e269d`), so nothing depends on git history alone; where a slide and the archive
disagree on a rule, the archive and the code outrank the slide. Nothing here is a claim about the world; everything is either machine-checked, measured
at the Python ground, or explicitly marked as open and priced. When a result was wrong, the
record says so and keeps the retraction (run 190 retracted its own first extraction verdict).
The status header at the top of this file is the single source of truth for what is open and
what is closed.

**Puncture Clause paper (v1):** [papers/puncture/](papers/puncture/) - the self-difference convention that unifies the corridor's two instruments (the certificate side punctured the empty mask, the census core did not, and at f = 0 the family collapsed): the clause R*(z) = {nonempty masks sub : f(z XOR sub) = 0}, the nine fields verbatim, the backward-compatible one-operation delta, and the punctured-cube lemma (every extended field is a function of f away from z, so no field combination computes SAT(z) definitionally). Design grade, record-relative, definitional. Citable DOI: [10.5281/zenodo.25106953](https://doi.org/10.5281/zenodo.25106953). No P vs NP claim.

**Programme paper (v1):** [papers/program/](papers/program/) - the programme-level synthesis (Runs 1100-1166), written because the record outgrew the technical paper's title: the negative verdict's exact logical form (Run 1122: a finite conjunction over named indices, no species-wide quantifier), the seven-route census (1132-1138), the wall named as the LP integrality gap (1091), the demand closure by value, form and representation (1163-1165) with the mass named four ways (1166), the seam family with its fired falsifier (1123/1129/1143), FIND-nu and the decision-side asymmetry (1095/1127/1158), the self-audit and the portcullis (1110/1098), three retractions (1097/1141/1160), the four barriers (1113), and the four open objects that remain. Citable DOI: [10.5281/zenodo.25088894](https://doi.org/10.5281/zenodo.25088894). No P vs NP claim; s = 9 and s = 10 are constants.

**Formalization paper (v1):** [papers/v1/](papers/v1/) - the post-wrap stratum's kernel-certified certificates and measured laws; citable DOI: [10.5281/zenodo.25021290](https://doi.org/10.5281/zenodo.25021290) (Zenodo remains the citable DOI; the repo is the living home). No P vs NP claim anywhere; s = 9 and s = 10 are constants.

**Formalization paper (v2):** [papers/v2/](papers/v2/) - the post-v1 stratum (Runs 1018-1038): the four import reads (blossom LANDED Run 1028 - the K-pair = the blossom dual's Z = 0 case, BLOSSOM-1; C1 DEAD Run 1029 - the identity unwritable in the record's currency, transversal matroids not contraction-closed per Ingleton-Piff; C2 LANDED Run 1027 - the failing step located, the birth-channel price unbanked; C3 LANDED Run 1031 - the pure-assembly law re-derives as the cover bound's instantiation, 250/250, v = 1408 extremal-legal), the usefulness resolution (Runs 1025/1032 - RR94's main theorem: the barrier block COMPLETE, conditional only on PRF existence), the four borders (BGS75 non-relativizing; RR94 non-natural; Mahaney82 density-gated; Ladner75 landscape-aware - the corridor's sparse hardness intermediate-shaped under P!=NP), the C9 gate FIRED (Run 1030 - n(k) = k forced by the bookkeeping, the three tests passed, Run 1011 preserved side by side), the v = 1408 determination (Run 1038 - the assembly lemma stands at the seam class, the datum the constructor's named target), and the scored corridor-transform round (Run 1037 - NO AT SCOPE, honestly dead at the measured scope); version marker v2 dated 2026-12-09 in main.tex; THE COMPILE GAP RESOLVED (Run 1040): the corrected PDF extracted from the author's Overleaf compile, md5-verified against the Zenodo deposit byte-for-byte, and landed here as A_Machine_Verified_Antichecker_Ladder_v2.pdf (389,517 bytes, md5 d6480fa2225e37ab42d9448f5a4ffc6c). Citable DOI (v2): [10.5281/zenodo.25024501](https://doi.org/10.5281/zenodo.25024501) (Zenodo remains the citable DOI; the repo is the living home; the all-versions DOI [10.5281/zenodo.25021289](https://doi.org/10.5281/zenodo.25021289) resolves to the newest deposit). No P vs NP claim anywhere; s = 9 and s = 10 are constants.
**Formalization paper (v3):** [papers/v3/](papers/v3/) - the post-v2 stratum (Runs 1040-1099): the constructor fire's adjudicated branch (iii) with the why-the-transport answer (Run 1061); the certified demand rows at 6/9/11 (Run 1066) and the transport NO strengthened at doubled extent (Run 1067); THE WALL NAMED (Run 1091: supply and demand are one LP, the depth column is the integrality gap, gap 0 at the Koenig tier, 1 at the seam tier, 2 at the deep tier); the five library reads (Runs 1087/1089/1094/1097: the classical DNF techniques 4x to 40x below the ladder; the rank instrument retracted with a certified counterexample; no magnification theorem instantiates; the rate-distance analogy refused); the design exhaustion and the missing construction's price (Runs 1072/1074/1093/1096: no knob makes depth gain at birth, the bump pad costs a full unit); the input-model invariance result (Runs 1071/1085); the decision-side translation layer and FIND-nu (Runs 1076/1077/1095); D5's cross-purpose tie (Run 1090); the portcullis fired and held (Runs 1088/1098); and the composition drafted with its two remaining items named (Run 1092). Citable DOI (v3): [10.5281/zenodo.25060278](https://doi.org/10.5281/zenodo.25060278) (the all-versions DOI 10.5281/zenodo.25021289 resolves to the newest deposit). No P vs NP claim anywhere; s = 9 and s = 10 are constants.
