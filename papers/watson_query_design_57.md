# WATSON ROOM 57: query-design injectivity on `#SAT(φ)` (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file, `scripts/newmath_57_ground.py`, and its exact output `scripts/newmath_57_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     if an explicitly constructed family of poly(n) SAT-decision
             queries q_1(φ),...,q_m(φ) can have an answer vector
             (D(q_1),...,D(q_m)) INJECTIVE on the exact count #SAT(φ) for
             arbitrary 3-CNF formulas, then name the surviving family, the
             structural condition for injectivity, and its exact unpaid
             residual; if every relativizing query design is REFUTED by the
             shadow test and every explicit finite family is killed by an exact
             collision pair (φ, ψ with #SAT(φ) != #SAT(ψ) but identical answer
             vector) or by the fixed action bars, then book the named REFUTED /
             SURVIVES-FINITE / OUT-OF-REACH / INERTNESS settlements and leave
             the injective poly(n) query-design bond uninhabited (A != B:
             different acts, so the ground test was run). SUPPORT x
             REACHABILITY x NOVELTY is evaluated BEFORE minting; any zero
             factor forces INERTNESS-<name>57 and mints NO candidate for that
             item.
HOURS:       one records-only derivation + one exact Python ground test
             (3.127 s wall clock; 5 fixed populations / 2321 exact 3-CNF
             formulas / 564,744 exact unordered formula pairs / 8 named query
             families = 40 family-population measurements; 50,243 exact
             identity checks with 0 failures; exact integer collision-pair
             counts and collision witnesses; 1 [B] search-only greedy
             diagnostic with 20 fixed steps). 0 Lean compiles, 0 wrapper
             calls, 0 kernel receipts.
PRIOR CASE:  HEAD 18553a74: p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF !=
             NP encCNF; Lemma 17.7 PP = P <=> #P = FP kernel-checked
             (50d8329c, e6417d03); #P subseteq FP^NP <=> PP subseteq P^NP is
             the precise equivalence this room tests in constructive
             query-design form; papers/circuit_angle_relativization.md
             (CROSSES = 0 across C1-C9; exact circuit phrasing; §6.1-6.2 BGS
             attribution disagreement); papers/watson_candidate_46.md
             (8190 > 1208, nnz = 2^(n-1)-1, pigeonhole; standing falsifier
             q > 2^(n-1)); papers/watson_algorithmic_method_53.md
             (code-inspection collision groups; CROSSES = 0);
             papers/watson_short_proofs_54.md (EQ-query finder 2^n vs
             threshold n+1; q1/q2 bars, desc_C convention);
             papers/watson_derandomization_55.md (HitLaw h >= 2^(m-1) vs
             MajLaw H = U); rooms 46-56 refutations B3/B4/B5/B10/B11/B12
             imported as prior-case constraints, never re-derived.
ANALOGUE:    a key that opens one lock (a poly-time SAT decider) is not a
             graduated scale that reads the exact number of keys in the lock
             (actors = SAT-decision query designer / answer vector / exact
             count #SAT; currency = query count m [actions], query description
             [bits], count precision [count units], collision_pairs [pairs],
             all four separate and never summed; anchor = exact 2^n truth
             tables and exact integer collision enumeration). Monty-Hall
             fractional coverage is search only ([B]).
LIMIT:       closure(Gamma57) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every finite-ground settlement below is a formal condition on this
             declared closure and fixed budget, never an impossibility proof
             for arbitrary polynomial-size 3-CNF formulas or arbitrary query
             families. No crossing atom is supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_57_ground.py` and emitted verbatim into `scripts/newmath_57_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 exhaustive `3CNF_3` | `n = 3`; all `2^8 = 256` formulas over the 8 distinct-literal 3-clauses on 3 variables | 256 formulas; 9 distinct counts; 32,640 pairs |
| B2 exhaustive small-clause `3CNF_4` | `n = 4`; all formulas with `≤ 2` clauses over 32 clauses (`1 + 32 + 496 = 529`) | 529 formulas; 4 distinct counts; 139,656 pairs |
| B3 deterministic samples | SplitMix64 seed `145931`; 512 distinct formulas each at `n ∈ {4,5,6}`; `0 ≤ |φ| ≤ 24` clauses | 512 / 512 / 512 formulas; 16 / 29 / 50 distinct counts; 130,816 pairs each |
| B4 eight fixed query families | `Q1` var-fix marginals, `Q2` var-pair fixings, `Q3` variable identification (quotient), `Q4` clause addition + cardinality markers, `Q5` self-product/cardinality thresholds, `Q6` weight-parameterized (Hamming layers + binary-weight probes), `Q7` 0-query syntax clause count, `Q8` full truth-table point queries | 8 × 5 = 40 family-population measurements; 2321 formulas; 564,744 exact unordered pairs |
| B5 fixed action bars | `q1(d) = 8d + 32` (carried bar, rooms 46/53/54/55/56) and `q2(d) = 2d + 8` (tighter a-priori bar, room 54); `desc(φ) = 3 + ⌈log₂(n+1)⌉ + |φ|·(3 + 3(1 + ⌈log₂(2n+1)⌉))` bits | both reported; never re-widened, neither coefficient tuned after any number |
| B6 collision definition | unordered pair `{φ, ψ}` in one population with `#SAT(φ) ≠ #SAT(ψ)` and identical answer vector; exact integer arithmetic | exact counts and first witnesses recorded in §S5 |
| B7 wall-clock cap | 300 s, hard abort → `BUDGET_ABORTED` + refusal booked | 3.127 s, `status = OK`, `budget_aborted = false` |
| B8(i) identity tolerance | **0** failures allowed, exact bitmask/integer arithmetic | 0 failures on 50,243 exact identity checks (`Q3` substitution vs quantification 19,814; `Q5` threshold identity 27,852; `Q8` point-sum = count 2,321; `Q7` `3CNF_3` count law 256) |
| B8(ii) precision | exact integer `#SAT(φ)`, additive precision `< 1` (0 error) at `count = 2^(n−1) ± 1` | held |
| B8(iii) refusals booked before the run | (i) relativizing poly(n) SAT-query reduction is REFUTED by S1/S2 (`NOVELTY = 0`, `INERTNESS-RelativizingQueryDesign57`); (ii) finite-population zero collisions are SURVIVES-FINITE on that population only, never a uniform theorem; (iii) syntax-indexed success on `3CNF_3` is not a uniform poly(n) query family; (iv) `2^n` point queries determine the full truth table but violate fixed linear action bars; (v) pigeonhole and Monty-Hall fractional coverage are filters/search diagnostics, never verdicts; (vi) exact integer arithmetic only, no tolerance widened after any number; (vii) finite ground is not an asymptotic proof or kernel receipt; (viii) no P=NP / P≠NP claim | all enforced |
| B8(iv) four separate prices | `(a) query_count m` [actions], `(b) query_description_bits` [bits], `(c) count_precision` [count units], `(d) collision_pairs` [pairs] reported in separate columns, **never summed** (Fig 12 :125-130) | held apart |
| B8(v) [B] search diagnostic | greedy query selection over the union of `Q1,Q2,Q3,Q4,Q6` (exponential `Q8` excluded), max 20 steps, `sample_n4` only; metric = distinct-count pairs per answer-vector group | 20 steps; count-class collisions `120 → 97`; search only, never a verdict |
| B8(vi) claim boundary | no P = NP / no P != NP claim | held |

**Code-defect disclosure at identical budget ([A]).** All defects were corrected before the first results JSON was emitted, at **identical budget, identical populations, identical families, identical bars, identical tolerances**: (1) the initial SplitMix64 seed XOR omitted `mod 2^64`, and an earlier LCG sampler had low-bit correlation that stalled sampling; corrected to the declared SplitMix64 recursion; (2) `measure_family` initially indexed witness formulas by tuple slot 3 (the action count `m`) instead of slot 0, emitting integer `0`/`8` as clause lists; corrected to slot 0; (3) `measure_family` initially indexed `query_description_bits` by slot 5 (formula description) instead of slot 4; corrected; (4) the `Q3` quotient cross-check initially allowed `x_j` free in the existential quantification instead of forcing `x_j := x_i`, producing false identity failures; corrected to `phi[x_j <- x_i](a) = phi(a with bit j := bit i)`; (5) the greedy column builder initially used builder index in place of flattened query index; corrected; (6) `Q7`'s pigeonhole filter initially treated its 0-query syntax integer as a binary alphabet of size `2^0 = 1`, later corrected to `2^⌈log₂(|U_n|+1)⌉` (its declared syntax-index bits); (7) an incorrect pair-sum assertion in `measure_family` was removed (same-vector-different-count pairs are the metric, not all pairs). No `n`, population size, family definition, `q1`, `q2`, wall cap, seed, or tolerance was widened or re-dialed.

- **[B] Monty-Hall fractional coverage.** The greedy diagnostic (20 fixed steps), the exact-half boundary probe (up to 3 formulas per sample bracketing `2^(n−1)`), and the deterministic population samples are fixed search/selection diagnostics used to locate discriminating instances, not proof obligations and not receipts. All settlements below are discharged by exact integer collision-pair counts, exact collision witnesses `(φ, ψ)`, exact identity checks, exact bar comparisons, or verbatim published theorem statements.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "`#P ⊆ FP^NP` from `P = NP` via query design" splits into two named errors with different statuses, separated before minting:
  1. **M1 (open, non-relativizing upper-bound bond):** `#P ⊆ FP^NP` in constructive form: an explicitly constructed, syntax-indexed, `poly(n)`-query family `q_1(φ),...,q_m(φ)` whose `D`-answer vector is injective on exact `#SAT(φ)` for arbitrary 3-CNF `φ`. This room manufactures finite query-family candidates for M1 only.
  2. **M2 (settled, relativizing hub):** `#P ⊆ FP^NP ⟺ PP ⊆ P^NP` (Arora–Barak Lemma 17.7, kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`, hence `P = NP ⇒ PP = P` via the open leg). **IMPORTED**, never re-derived, never counted as traction on M1.
  3. A second unbundling inside M1 separates four prices that are never summed: **(a)** `query_count m` [actions], **(b)** `query_description_bits` [bits], **(c)** `count_precision` [count units], **(d)** `collision_pairs` [pairs]. It also separates the **information-theoretic pigeonhole filter** (`#distinct_counts ≤ 2^m` necessary for a binary answer vector) from the **exact collision witness** that actually falsifies injectivity, and the **full truth-table `2^n` baseline** (`Q8`, exact but exponential actions) from a **poly(n) injective family** (uninhabited). UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE imports M2 and books the absence of a crossing atom in `closure(Gamma57)`.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma57)` = `closure(Gamma55)` (`18553a74`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/watson_derandomization_55.md`, rooms 50/51/52/53/54/55/56 ground scripts and results, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf) + this room's `scripts/newmath_57_ground.py`, `scripts/newmath_57_ground_results.json`, `papers/watson_query_design_57.md`, and the published statements cited in §0. Outside `closure(Gamma57)` the universe is **unclosed and a compound of infinity**: all polynomial-size 3-CNF families, all possible SAT-decision query schemes, all decider codes, and the evolving literature are not closed by this declaration. Every "REFUTED", "SURVIVES-FINITE", "OUT-OF-REACH", or "INERTNESS" below is a formal condition on this declared closure and fixed finite ground, never an impossibility proof outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact venue/page/URL; finite-ground settlements anchor to exact bitmask, integer collision-pair, and identity computations in `scripts/newmath_57_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged, per `circuit_angle_relativization.md` §6.1-6.2) | **REFUTES** every relativizing query design: relativizing `#P^A ⊆ FP^{NP^A}` is equivalent to `PP^A ⊆ P^{NP^A}`; since `P^A = NP^A`, `P^{NP^A} = P^A`, so it would give `PP^A ⊆ P^A`, contradicting `PP^A != P^A`. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count and any fixed relativizing query family that treats `D` as an oracle. Published theorem statement. |
| **S3 necessity of non-relativization** | Arora–Barak Exercise 17.5 (PDF p.386): "Note that we do not know whether P = NP implies that exact computation of functions in #P can be done in polynomial time."; `PEqNP_imp_PPEqP43` uninhabited at `tierc_43` (`e6417d03`) | **CONFIRMS** that any surviving injective `poly(n)` family must be syntax-indexed / non-black-box in a way that fails under S1/S2; syntax-indexing of the query *syntax* is necessary but not sufficient (room 53 `CodeInspectCountBond` absence). |
| **S4 information-theoretic filter (not a verdict)** | A binary answer vector of `m` queries has at most `2^m` distinct values; injectivity on exact count forces `#distinct_counts ≤ 2^m`, hence `m ≥ ⌈log₂(#distinct_counts)⌉` | **FILTER ONLY** ([B], Fig 9 :60): on `sample_n6` only 50 distinct counts occur among 512 formulas, so `m ≥ 6` is necessary on that population, not `2^n`; pigeonhole alone does NOT refute `poly(n)` queries. Exact collision witnesses discharge the verdicts. |

**Shadow-test consequence.** Any FIXED query family that relativizes is REFUTED by S1/S2 and booked inert (`NOVELTY = 0`, ROUTE = REFUTED, NO candidate minted). A surviving family must be syntax-indexed / non-black-box so that its construction or interpretation has no oracle-relative simulation. Every family actually minted in this room is a concrete syntax-indexed *finite-ground object*; none is an asymptotic non-relativizing construction, and none escapes S1/S2 as a proof of M1. The exact structural condition for injectivity on a population `P` is stated in §S5.8; the exact collision falsifier for each tested family is given in §S5.1-S5.7.

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) an explicitly constructed query family `q_1(φ),...,q_m(φ)` of SAT-decision predicates, (b) the `D`-answer vector `V(φ) ∈ {0,1}^m`, (c) the exact count `#SAT(φ)`, (d) the typed bond `V(φ) = V(ψ) ⇒ #SAT(φ) = #SAT(ψ)` (injectivity on exact count). Symmetry: query design, binary answer vector, exact count, and collision witness are NOT interchangeable (Fig 9 :60); scale: uniform `poly(n)` over arbitrary 3-CNF formulas, not a fixed clause universe and not an oracle transcript.
- **3-CNF ground domain:** actors = clauses (3 distinct literals on 3 distinct variables), exact `2^n`-bit truth tables, exact integer counts; currency = `desc(φ)` [bits], `count` [count units]; anchor = exhaustive `2^(2^n)` formula enumeration at `n = 3`, exhaustive `≤ 2`-clause enumeration at `n = 4`, fixed SplitMix64 samples at `n ∈ {4,5,6}`.
- **Query-family domain:** actors = the 8 named families `Q1..Q8`, each query an NP predicate derived from `φ`'s syntax; currency = `query_count m` [actions], `query_description_bits` [bits], `collision_pairs` [pairs], never summed; anchor = exact bitmask evaluation and exact integer collision grouping.
- **Barrier / equivalence domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}`, `#P`, `FP^NP`, `PP`, `P^NP`; currency = oracle queries + time; anchor = published S1/S2/S3 statements and imported kernel Lemma 17.7 receipts.
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] (M1 open vs M2 imported; four separate prices; pigeonhole filter vs exact collision witness; `Q8` exponential exact baseline vs poly(n) injective bond). Dependency order (Fig 3 :20-23): shadow test → fixed budget → exact collision measurement → settlement → Lean-shape specification. A claim about asymptotic injectivity read below the fixed finite-ground break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION.** Can an explicitly constructed family of `poly(n)` SAT-decision queries `q_1(φ),…,q_m(φ)` have an answer vector `(D(q_1),…,D(q_m))` INJECTIVE on the exact count `#SAT(φ)` for arbitrary 3-CNF formulas `φ`?

In effect terms, `D` answers one bit per query (`D(ψ) = 1 iff ∃ x : ψ(x) = 1`). The designer chooses each `ψ = q_i(φ)` by inspecting `φ`'s syntax in `poly(n, |φ|)` time; the vector `V(φ) = (D(q_1(φ)),...,D(q_m(φ)))` must satisfy `V(φ) = V(ψ) ⇒ #SAT(φ) = #SAT(ψ)`. By Lemma 17.7 (`#P ⊆ FP^NP ⟺ PP ⊆ P^NP`), an injective `poly(n)` family would put `PP ⊆ P^NP`, hence `P = NP ⇒ PP = P` via the open leg `PEqNP_imp_PPEqP43`. The exact obstruction is two-fold and unbundled:
1. **Relativization (M57-A, shadow test):** any uniform oracle-reduction query family fails in the folklore oracle world (`P^A = NP^A`, `PP^A != P^A`) and under Beigel 1994. Surviving injectivity must use non-relativizing, syntax-indexed structure.
2. **Collision (M57-B..I, exact finite ground):** every concrete syntax-indexed poly(n) family tested here has an exact collision pair `(φ, ψ)` with `#SAT(φ) ≠ #SAT(ψ)` and identical answer vector, or violates the fixed action bars. The only 0-collision family is `Q8` with `m = 2^n` (exponential actions).

**Shape as an ordinary bound term (`SHAPE57`, Fig 5 :65-66):** slots = `(D : SAT-decision oracle/decker, Q = (q_1,...,q_m) syntax-indexed in poly(n,|φ|), V(φ) = (D(q_1),...,D(q_m)), #SAT)`; bond = `⇒` (non-relativizing production of exact count injectivity, `⇒` not `→`); falsifiers = S1 (`P^A = NP^A, PP^A != P^A`), S2 (Beigel 1994), exact collision pairs `(φ, ψ)` with `V(φ) = V(ψ)` and `#SAT(φ) ≠ #SAT(ψ)`, and fixed bars `q1`, `q2`; prices = `(a) query_count m` [actions], `(b) query_description_bits` [bits], `(c) count_precision` [count units], `(d) collision_pairs` [pairs], kept separate; exact ground witness = `φ = (~x0 ∨ ~x1 ∨ ~x2) ∧ (~x0 ∨ ~x1 ∨ x2)` (`#SAT = 12`) vs `ψ = (~x0 ∨ ~x1 ∨ ~x2) ∧ (~x0 ∨ ~x1 ∨ ~x3)` (`#SAT = 13`) with identical `Q1`/`Q7` vectors. Bound before the run; it accrues a residual like any other term.

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| generic relativizing poly(n) SAT-oracle query reduction (`#P ⊆ FP^NP` treated as black-box search-to-count) | **REFUTED** (inert, not minted) | S1/S2 refute any relativizing query design; NOVELTY = 0 relative to `circuit_angle_relativization.md` C6 and rooms 46/53/54/55; booked `INERTNESS-RelativizingQueryDesign57` |
| non-relativizing query synthesis extracted from an arbitrary poly-time SAT decider's code | **BROKEN · rebinding** (premise not supplied) | SUPPORT = 0: room 53 settled all four code-inspection maps as finite memorization / truth-table tabulation; no in-closure receipt supplies syntax-indexed injective query synthesis; booked `INERTNESS-NonBlackBoxQuerySynthesis57` |
| `Q1 VarFixMarginal57` / `Q2 VarPairFix57` | **BROKEN · mechanism** | polynomial actions (`m = 2n`, `4·C(n,2)`), exact collision pairs on every tested population; e.g. `Q1` 54,800 collision pairs on `exhaustive_n4_le2` with `m = 8 ≤ q2 = 92` |
| `Q3 VarIdentifyQuotient57` | **BROKEN · mechanism** | quotient/identification erases count information; 67,594 collision pairs on `sample_n6` (`m = 15`) |
| `Q4 ClauseAdditionMarker57` | **BROKEN · mechanism** | clause addition + cardinality markers (`m = 8·C(n,3)+n`); collisions on every population plus fixed `q1`/`q2` violations from `n = 5` |
| `Q5 SelfProductThreshold57` | **BROKEN · mechanism** | fixed `m = 12` threshold queries `count ≥ c` for `c ∈ {1,2,3,4,8,16}`; 33,959 collision pairs on `sample_n6` (only 7 distinct vectors) |
| `Q6 WeightParameterized57` | **BROKEN · mechanism** (with n = 3 restricted survival) | Hamming-layer + binary-weight probes (`m = 3n+3`); 0 collisions on `exhaustive_n3` (probes cover all 8 assignments), 353 / 436 / 1004 collision pairs at `n = 4,5,6` |
| `Q7 SyntaxClauseCount57` | **TRANSFERRED** (exact restricted-class law, not a crossing mechanism) | `#SAT = 8 − |φ|` on `3CNF_3` (0 collisions, 0 SAT actions), REFUTED from `n = 4` by exact witness `12 vs 13` |
| `Q8 FullTruthTablePoint57` | **BROKEN · mechanism** (exact finite leg, exponential action price) | 0 collisions on all 5 populations (`m = 2^n`, `sum of answers = #SAT`), but first `q2` violation at empty formula on `sample_n5` (`32 > 20`) and 23 violations on `sample_n6` (`64 > 2d+8`) |

Only M57-Q1..Q8 are minted (8 distinct named finite-ground objects). `ROUTE = REFUTED` applies to the relativizing query-design reduction: a term held is false for the required quantity, and what is owed is a refusal, not an explanation.

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>57` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `(a) query_count` [actions], `(b) query_description_bits` [bits], `(c) count_precision` [count units], `(d) collision_pairs` [pairs] in their own units, never summed; `cost(R)` is the unattached non-relativizing injective `poly(n)` query bond; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of C1-C9 or rooms 46/53/54/55/56) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-RelativizingQueryDesign57** | 1 — cslib `SharpP.exists_deterministic_approxCount_of_NP_subset_P`, room 46 `SelfReduceDPLL46`, room 53 `INERTNESS-BlackBoxCount53` | 1 — S1/S2 shadow test + exact 40 family-population ground measurements | **0** — verbatim relativizing relabeling of `circuit_angle_relativization.md` C6 and rooms 46/53/54/55; S1/S2 REFUTED | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY); ROUTE = **REFUTED** by S1/S2 |
| **INERTNESS-NonBlackBoxQuerySynthesis57** | **0** — room 53's four code-inspection maps collapsed to finite memorization / full truth-table tabulation; no in-closure or published receipt supplies syntax-indexed injective `poly(n)` query synthesis from an arbitrary decider's code | 1 — S1/S3 shadow test + room 53 collision-group ledger | 1 — distinct named non-black-box synthesis error | **0** | **INERTNESS: mint NO candidate** (zero factor = SUPPORT) |
| **M57-Q1 `VarFixMarginal57`** | 1 — self-reducibility of SAT under partial assignment (room 46 C1 lineage) | 1 — 5 populations, `m = 2n` exact evaluations, 0 identity failures | 1 — first exact collision-pair census for variable-fixing marginals as an injectivity test; room 46 C1 priced decision-tree *branch explosion*, not count-vector collisions | **1** | MINT |
| **M57-Q2 `VarPairFix57`** | 1 — depth-2 self-reducing decision tree | 1 — 5 populations, `m = 4·C(n,2)` exact evaluations | 1 — separates depth-2 marginal refinement from depth-1; no prior room measured its collision pairs | **1** | MINT |
| **M57-Q3 `VarIdentifyQuotient57`** | 1 — variable-identification quotient map (room 56 quotient audit is a different quotient: sign-collision of 5 maps, not SAT-query injectivity) | 1 — 5 populations, 19,814 exact substitution-vs-quantification identity checks, 0 failures | 1 — first exact collision census for `φ[x_j ← x_i]` as a SAT-query family | **1** | MINT |
| **M57-Q4 `ClauseAdditionMarker57`** | 1 — clause-addition self-reduction + cardinality markers | 1 — 5 populations, `m = 8·C(n,3)+n` exact evaluations | 1 — C4/C5 of `circuit_angle` price additive precision, not clause-marker answer-vector collisions; distinct object | **1** | MINT |
| **M57-Q5 `SelfProductThreshold57`** | 1 — self-product `k` disjoint copies + cardinality marker `≥ c^k` gives exact `(count ≥ c)` (27,852 exact identity checks) | 1 — 5 populations, fixed `m = 12` | 1 — first finite-ground separation of fixed-budget self-product thresholds (`c ∈ {1,2,3,4,8,16}`) from full count determination; room 54's EQ-query finder is a different currency | **1** | MINT |
| **M57-Q6 `WeightParameterized57`** | 1 — Hamming-weight layer and binary-weight point predicates | 1 — 5 populations, `m = 3n+3` exact evaluations | 1 — first weight-parameterized query collision census; room 55's weighted hitting sets are a different object | **1** | MINT |
| **M57-Q7 `SyntaxClauseCount57`** | 1 — exact `3CNF_3` count law `#SAT = 8 − |φ|` (256 formulas, 0 failures) | 1 — 5 populations, 0 SAT actions, exact integer collision pairs | 1 — first restricted-class injectivity law with `m = 0` and its exact `n = 4` falsifier (`12 vs 13`) | **1** | MINT |
| **M57-Q8 `FullTruthTablePoint57`** | 1 — 2,321 exact point-sum = count identities | 1 — 5 populations, `m = 2^n`, 0 collisions | 1 — first exact collision-vs-action-bar receipt for the full truth-table query baseline in query-design currency (distinct from room 54's `proof_bits = 2^n + (n+1)` and room 46's `2^(n+1)-2` DPLL actions) | **1** | MINT |

**Product verdict before minting:** 8 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1 × 1 × 1 = 1` and are minted below; the relativizing query-design item has product `0` (NOVELTY = 0, ROUTE = REFUTED by S1/S2) and the decider-code synthesis item has product `0` (SUPPORT = 0), booked as `INERTNESS-RelativizingQueryDesign57` and `INERTNESS-NonBlackBoxQuerySynthesis57` with NO candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_57_ground.py`; exact output `scripts/newmath_57_ground_results.json`; Python exact integer and `Fraction` arithmetic, 3.127 s, `status = OK`, `budget_aborted = false`, 0 identity failures on 50,243 checks.

### S5.0 Ground conventions (fixed before the run)

A 3-CNF formula is a set of clauses, each of exactly 3 literals on 3 distinct variables over `x_0,...,x_{n−1}`. Each clause is falsified by `2^(n−3)` assignments; its truth table is the exact `2^n`-bit integer `clause_mask`; `tt(φ) = ∧_{c ∈ φ} clause_mask(c)`; `#SAT(φ) = tt(φ).bit_count()`. Query evaluation is `D(ψ) = 1 iff tt(φ) & mask(ψ) ≠ 0`; for `Q3` the query formula is `φ[x_j ← x_i]` and `D` is evaluated on that substituted formula. Collision pairs are exact unordered formula pairs `{φ, ψ}` in one population with `#SAT(φ) ≠ #SAT(ψ)` and identical answer vector (exact `Fraction` rate reported in JSON). `(a) query_count m` [actions], `(b) query_description_bits` [bits, auxiliary query parameters only, excluding `φ`], `(c) count_precision` [count units, exact integer], `(d) collision_pairs` [pairs] are reported separately, never summed.

| population | n | formula count | clause universe `8·C(n,3)` | distinct counts | unordered pairs | `desc(φ)` min..max [bits] |
|---|---|---|---|---|---|---|
| `exhaustive_n3` | 3 | 256 | 8 | 9 | 32,640 | 5..125 |
| `exhaustive_n4_le2` | 4 | 529 | 32 | 4 | 139,656 | 6..42 |
| `sample_n4` | 4 | 512 | 32 | 16 | 130,816 | 6..366 |
| `sample_n5` | 5 | 512 | 80 | 29 | 130,816 | 6..438 |
| `sample_n6` | 6 | 512 | 160 | 50 | 130,816 | 6..438 |

### S5.1 Exact collision tables: `(a) m` [actions], `(b) query_description_bits` [bits], `(d) collision_pairs` [pairs]

`q1(d) = 8d + 32`, `q2(d) = 2d + 8`; `q1v`/`q2v` = number of formulas in the population for which `m` exceeds that bar. `ph` = pigeonhole filter `#distinct_counts > vector_alphabet` (True/False, or `not_eval` above the `2^24` filter cap); filter only, never a verdict ([B]).

**`exhaustive_n3` (256 formulas, 32,640 pairs, 9 distinct counts):**

| family | (a) `m` | (b) desc bits | distinct vectors | (d) collision pairs | rate | q1v / q2v | ph |
|---|---|---|---|---|---|---|---|
| Q1 VarFixMarginal57 | 6 | 18 | 28 | 14,148 | 1179/2720 | 0 / 0 | False |
| Q2 VarPairFix57 | 12 | 72 | 166 | 474 | 79/5440 | 0 / 0 | False |
| Q3 VarIdentifyQuotient57 | 3 | 12 | 8 | 18,767 | 18767/32640 | 0 / 0 | **True** |
| Q4 ClauseAdditionMarker57 | 11 | 30 | 12 | 10,907 | 10907/32640 | 0 / 0 | False |
| Q5 SelfProductThreshold57 | 12 | 72 | 6 | 8,680 | 217/816 | 0 / 0 | False |
| Q6 WeightParameterized57 | 12 | 32 | 256 | **0** | 0 | 0 / 0 | False |
| Q7 SyntaxClauseCount57 | 0 | 0 | 9 | **0** | 0 | 0 / 0 | False |
| Q8 FullTruthTablePoint57 | 8 | 24 | 256 | **0** | 0 | 0 / 0 | False |

**`exhaustive_n4_le2` (529 formulas, 139,656 pairs, 4 distinct counts):**

| family | (a) `m` | (b) desc bits | distinct vectors | (d) collision pairs | rate | q1v / q2v | ph |
|---|---|---|---|---|---|---|---|
| Q1 VarFixMarginal57 | 8 | 24 | 1 | 54,800 | 6850/17457 | 0 / 0 | False |
| Q2 VarPairFix57 | 24 | 144 | 25 | 48,608 | 6076/17457 | 0 / 1 | False |
| Q3 VarIdentifyQuotient57 | 6 | 24 | 1 | 54,800 | 6850/17457 | 0 / 0 | False |
| Q4 ClauseAdditionMarker57 | 36 | 172 | 2 | 36,662 | 797/3036 | 0 / 1 | not_eval |
| Q5 SelfProductThreshold57 | 12 | 72 | 2 | 54,272 | 6784/17457 | 0 / 0 | False |
| Q6 WeightParameterized57 | 15 | 55 | 105 | 432 | 18/5819 | 0 / 0 | False |
| Q7 SyntaxClauseCount57 | 0 | 0 | 3 | 38,400 | 1600/5819 | 0 / 0 | False |
| Q8 FullTruthTablePoint57 | 16 | 64 | 505 | **0** | 0 | 0 / 0 | False |

**`sample_n4` (512 formulas, 130,816 pairs, 16 distinct counts):**

| family | (a) `m` | (b) desc bits | distinct vectors | (d) collision pairs | rate | q1v / q2v | ph |
|---|---|---|---|---|---|---|---|
| Q1 VarFixMarginal57 | 8 | 24 | 67 | 23,355 | 23355/130816 | 0 / 0 | False |
| Q2 VarPairFix57 | 24 | 144 | 282 | 2,031 | 2031/130816 | 0 / 1 | False |
| Q3 VarIdentifyQuotient57 | 6 | 24 | 29 | 37,223 | 37223/130816 | 0 / 0 | False |
| Q4 ClauseAdditionMarker57 | 36 | 172 | 41 | 20,028 | 5007/32704 | 0 / 1 | not_eval |
| Q5 SelfProductThreshold57 | 12 | 72 | 7 | 12,104 | 1513/16352 | 0 / 0 | False |
| Q6 WeightParameterized57 | 15 | 55 | 261 | 353 | 353/130816 | 0 / 0 | False |
| Q7 SyntaxClauseCount57 | 0 | 0 | 21 | 5,097 | 5097/130816 | 0 / 0 | False |
| Q8 FullTruthTablePoint57 | 16 | 64 | 376 | **0** | 0 | 0 / 0 | False |

**`sample_n5` (512 formulas, 130,816 pairs, 29 distinct counts):**

| family | (a) `m` | (b) desc bits | distinct vectors | (d) collision pairs | rate | q1v / q2v | ph |
|---|---|---|---|---|---|---|---|
| Q1 VarFixMarginal57 | 10 | 40 | 98 | 37,958 | 18979/65408 | 0 / 0 | False |
| Q2 VarPairFix57 | 40 | 320 | 343 | 4,300 | 1075/32704 | 0 / 1 | not_eval |
| Q3 VarIdentifyQuotient57 | 10 | 60 | 78 | 51,730 | 3695/9344 | 0 / 0 | False |
| Q4 ClauseAdditionMarker57 | 85 | 575 | 71 | 24,265 | 24265/130816 | 1 / 25 | not_eval |
| Q5 SelfProductThreshold57 | 12 | 72 | 7 | 17,283 | 2469/18688 | 0 / 0 | False |
| Q6 WeightParameterized57 | 18 | 78 | 311 | 436 | 109/32704 | 0 / 0 | False |
| Q7 SyntaxClauseCount57 | 0 | 0 | 25 | 4,518 | 2259/65408 | 0 / 0 | False |
| Q8 FullTruthTablePoint57 | 32 | 160 | 460 | **0** | 0 | 0 / 1 | not_eval |

**`sample_n6` (512 formulas, 130,816 pairs, 50 distinct counts):**

| family | (a) `m` | (b) desc bits | distinct vectors | (d) collision pairs | rate | q1v / q2v | ph |
|---|---|---|---|---|---|---|---|
| Q1 VarFixMarginal57 | 12 | 48 | 97 | 58,588 | 14647/32704 | 0 / 0 | False |
| Q2 VarPairFix57 | 60 | 480 | 355 | 8,967 | 1281/18688 | 0 / 23 | not_eval |
| Q3 VarIdentifyQuotient57 | 15 | 90 | 94 | 67,594 | 33797/65408 | 0 / 0 | False |
| Q4 ClauseAdditionMarker57 | 166 | 1,298 | 63 | 31,262 | 2233/9344 | 1 / 80 | not_eval |
| Q5 SelfProductThreshold57 | 12 | 72 | 7 | 33,959 | 33959/130816 | 0 / 0 | False |
| Q6 WeightParameterized57 | 21 | 105 | 338 | 1,004 | 251/32704 | 0 / 1 | False |
| Q7 SyntaxClauseCount57 | 0 | 0 | 25 | 4,843 | 4843/130816 | 0 / 0 | False |
| Q8 FullTruthTablePoint57 | 64 | 384 | 503 | **0** | 0 | 0 / 23 | not_eval |

### S5.2 Exact collision witnesses (the falsifiers)

**Canonical witness (kills `Q7` syntax count and `Q1` single-variable marginals on `exhaustive_n4_le2`, `m = 8`, `desc = 42` bits, `q1 = 368`, `q2 = 92`, both inside bars):**
- `φ = (~x0 ∨ ~x1 ∨ ~x2) ∧ (~x0 ∨ ~x1 ∨ x2)`, `#SAT(φ) = 12` (4 falsified assignments: `{3, 7, 11, 15}`).
- `ψ = (~x0 ∨ ~x1 ∨ ~x2) ∧ (~x0 ∨ ~x1 ∨ ~x3)`, `#SAT(ψ) = 13` (3 falsified assignments: `{3, 7, 15}`).
- `Q7` vector = `(2)` for both (`|φ| = |ψ| = 2`); `Q1` vector = `(1,1,1,1,1,1,1,1)` for both (every variable fixing has a satisfying assignment). Different exact counts, identical answer vectors: injectivity fails.

**Other first exact witnesses (verbatim from `first_collision_witness` in the results JSON, bit vectors printed as `0`/`1` strings; `Q7` prints the integer clause count):**

| population | family | `#SAT(φ)` | `#SAT(ψ)` | identical answer vector |
|---|---|---|---|---|
| `exhaustive_n3` | Q1 | 2 | 3 | `111111` |
| `exhaustive_n3` | Q2 | 4 | 5 | `111111111111` |
| `exhaustive_n3` | Q3 | 1 | 2 | `111` |
| `exhaustive_n3` | Q4 | 2 | 3 | `11111111111` |
| `exhaustive_n3` | Q5 | 4 | 5 | `111100111100` |
| `sample_n4` | Q2 | 6 | 8 | 24-bit vector (JSON) |
| `sample_n4` | Q3 | 1 | 2 | `111111` |
| `sample_n4` | Q5 | 4 | 5 | `111100111100` |
| `sample_n4` | Q6 | 2 | 3 | `011000001000000` |
| `sample_n5` | Q6 | 2 | 3 | `001100000000000000` |
| `sample_n6` | Q3 | 1 | 3 | `111111111111111` |

All exact clause lists for every witness are stored in `scripts/newmath_57_ground_results.json` under `first_collision_witness.phi_clauses` / `psi_clauses` (indices into the declared canonical clause universe `all_3clauses(n)`).

### S5.3 Restricted class where injectivity holds: `3CNF_3`

**Exact finite law (256 formulas, 0 identity failures):** on `3CNF_3` (all `2^8 = 256` formulas over the 8 distinct-literal 3-clauses on 3 variables), each clause is falsified by a **unique** assignment and these 8 assignments are pairwise distinct, so `#SAT(φ) = 8 − |φ|`. Hence the 0-query syntax-indexed vector `Q7 = (|φ|)` has **0 collision pairs** across 32,640 formula pairs and 9 distinct counts. `Q6` (weight-parameterized, `m = 12`) and `Q8` (full truth-table, `m = 8`) also have **0 collisions** on `exhaustive_n3`: `Q6`'s binary-weight probes enumerate all 8 assignments at `n = 3`, so it coincides with `Q8` there.

**Exact failure at `n = 4`:** the canonical witness above (`#SAT = 12` vs `13`, both `|φ| = 2`) refutes `Q7` and `Q1`; `Q6` first collides on `exhaustive_n4_le2` (`#SAT = 13` vs `14`, 432 pairs). Restricted-class success is SURVIVES-FINITE on that class only and is **not** a uniform poly(n) family (B8(iii)).

### S5.4 Identity checks (50,243 exact checks, 0 failures)

| identity | scope | checks | failures |
|---|---|---|---|
| `Q3`: syntax substitution `φ[x_j ← x_i]` equals bitmask quantification `a ↦ φ(a with bit j := bit i)` | all 5 populations, all `C(n,2)` pairs | 19,814 | 0 |
| `Q5`: answer `D(ψ_{k,c})` equals exact `(count ≥ c)` for `k ∈ {2,3}`, `c ∈ {1,2,3,4,8,16}` | all 2,321 formulas × 12 | 27,852 | 0 |
| `Q8`: `Σ_a D(φ ∧ [x = a]) = #SAT(φ)` | all 2,321 formulas | 2,321 | 0 |
| `Q7`: `#SAT(φ) = 8 − |φ|` | `exhaustive_n3` (256 formulas) | 256 | 0 |

### S5.5 Fixed action bars: `Q8` exactness vs exponential price

`Q8` has **0 collision pairs on all 5 populations**, and its point-query sum is the exact count on 2,321/2,321 formulas. Its action price is `m = 2^n`, while `desc(φ) = 3 + ⌈log₂(n+1)⌉ + |φ|·(3 + 3(1 + ⌈log₂(2n+1)⌉)) = Θ(|φ|)`; for the empty formula `desc = 6` bits, `q2(6) = 20`. First fixed-bar violation: `sample_n5` empty formula (`m = 32 > q2 = 20`, 1 `q2` violation); `sample_n6` has 23 `q2` violations (`64 > 2d+8` for `d ≤ 27`); `q1` violations = 0 within the declared cap (`q1(6) = 80 ≥ 64`). `Q4` is the only other family with a `q1` violation inside the cap (`m = 85 > q1(6) = 80` at `sample_n5`, `m = 166 > 80` at `sample_n6`).

### S5.6 [B] Search-only greedy diagnostic (not a proof obligation)

Over the 89-column poly(n) query pool at `sample_n4` (`Q1,Q2,Q3,Q4,Q6`; `Q8` exponential queries excluded), greedy minimization of distinct-count collisions per answer-vector group starts at `C(16,2) = 120` and after 20 fixed steps reaches **97** (19 of the 20 selected queries are `Q4` clause-addition markers, 1 is `Q1:6`). The search never reaches 0 count-class collisions within 20 queries on 512 formulas; even if it did, a finite-sample search result is a filter/diagnostic, never a uniform family (Fig 9 :60, [B]).

### S5.7 [B] Exact-half boundary probe (search diagnostic only)

From each sample, up to 3 formulas bracketing `2^(n−1)` were located and recorded (not added to the population): `sample_n4` counts `7 / 8 / 9` (`half = 8`), `sample_n5` `15 / 16 / 17` (`half = 16`), `sample_n6` `31 / 32 / 33` (`half = 32`). These match the `half`/`plus`/`minus` currency of rooms 46/53/54/55 and serve only as discriminating-instance search.

### S5.8 Structural condition for injectivity and exact collision falsifier

For a query family `F` and population `P`, write `V_F(φ) = (D(q_1(φ)),...,D(q_m(φ)))`.
- **Structural condition (exact, finite):** `V_F` is injective on exact count over `P` **iff** the partition of `P` induced by `V_F` refines the partition induced by `#SAT`: for all `φ, ψ ∈ P`, `V_F(φ) = V_F(ψ) ⇒ #SAT(φ) = #SAT(ψ)`. Necessary information-theoretic filter: `#distinct_counts ≤ |range(V_F)| = 2^m` for a binary vector; for a syntax-indexed integer vector (Q7), `≤ 2^syntax_index_bits`.
- **Exact collision falsifier:** an explicit pair `(φ, ψ) ∈ P` with `V_F(φ) = V_F(ψ)` and `#SAT(φ) ≠ #SAT(ψ)`. The canonical falsifier for `Q1`/`Q7` is in §S5.2; all other falsifiers are enumerated in §S5.1-S5.2 and in full in the results JSON.
- **Asymptotic requirement (uninhabited):** a uniform `poly(n, |φ|)` syntax-indexed family `F` whose collision falsifier is absent for *all* 3-CNF formulas at all `n`, escaping S1/S2. No such family exists in `closure(Gamma57)`.

### S5.9 Candidate settlement ledger

| candidate | settlement | exact failing term / exact residual |
|---|---|---|
| `INERTNESS-RelativizingQueryDesign57` | **INERTNESS** (zero factor: NOVELTY = 0) + **REFUTED** | S1 folklore oracle `P^A = NP^A, PP^A != P^A` and S2 Beigel 1994 refute every relativizing poly(n) query reduction; relabeling of C6 and rooms 46/53/54/55; no candidate minted |
| `INERTNESS-NonBlackBoxQuerySynthesis57` | **INERTNESS** (zero factor: SUPPORT = 0) | room 53 code-inspection collapse; no in-closure receipt supplies non-relativizing query synthesis; no candidate minted |
| M57-Q1 `VarFixMarginal57` | **REFUTED-with-exact-term** | 54,800 collision pairs on `exhaustive_n4_le2` with `m = 8 ≤ q2 = 92`; canonical witness `12 vs 13` |
| M57-Q2 `VarPairFix57` | **REFUTED-with-exact-term** | 2,031 / 4,300 / 8,967 collision pairs at `n = 4/5/6`; `q2` violations from `n = 4` empty formula (`24 > 20`) |
| M57-Q3 `VarIdentifyQuotient57` | **REFUTED-with-exact-term** | 18,767 collisions on `exhaustive_n3` (pigeonhole `2^3 = 8 < 9`), 37,223 at `sample_n4`, 67,594 at `sample_n6`; 19,814 identity checks, 0 failures |
| M57-Q4 `ClauseAdditionMarker57` | **REFUTED-with-exact-term** | 20,028 / 24,265 / 31,262 collisions at `n = 4/5/6`; `m = 85 > q1(6) = 80` at `sample_n5`, `166 > 80` at `sample_n6` |
| M57-Q5 `SelfProductThreshold57` | **REFUTED-with-exact-term** | fixed `m = 12`, only 7 distinct vectors, 12,104 / 17,283 / 33,959 collisions at `n = 4/5/6` (`4 vs 5` witness); 27,852 threshold identity checks, 0 failures |
| M57-Q6 `WeightParameterized57` | **SURVIVES-FINITE at n = 3 only / REFUTED-with-exact-term from n = 4** | 0 collisions on `exhaustive_n3` (probes cover all 8 assignments); 432 (`13 vs 14`), 353 (`2 vs 3`), 436, 1004 collisions at `n = 4..6` |
| M57-Q7 `SyntaxClauseCount57` | **SURVIVES-FINITE restricted `3CNF_3` / REFUTED-with-exact-term from n = 4 / OUT-OF-REACH** | `#SAT = 8 − |φ|`, 0 collisions / 256 formulas; canonical `n = 4` witness `12 vs 13` (38,400 collisions on `exhaustive_n4_le2`) |
| M57-Q8 `FullTruthTablePoint57` | **SURVIVES-FINITE (0 collisions, exact count) / REFUTED-with-exact-term (`q2`) / OUT-OF-REACH** | `m = 2^n`, 0 collisions on all 5 populations, 2,321 point-sum identities; first `q2` violation `32 > 20` at `sample_n5` empty formula, 23 violations at `sample_n6` |
| M1 crossing (injective poly(n) query family) | **CROSSES = 0 in `closure(Gamma57)`** | no minted family is injective on exact count beyond its declared restricted finite population; no non-relativizing synthesis atom in closure |

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

Round trip: class-level `#P ⊆ FP^NP ⟺ PP ⊆ P^NP` → explicit query-design question → shadow test → 8 named query families → exact collision-pair ground → back to class level. The trip is **not reversible**: `R_T = gap(x, (T_E ∘ T_A)(x))` is the entire non-relativizing injective `poly(n)` query-design bond. Every finite candidate round-trips its own arithmetic correctly (50,243 exact identity checks, 564,744 exact pair comparisons) while failing to round-trip *count-vector injectivity* (collision pairs > 0) or the *polynomial action law* (`m = 2^n`). **PROMOTE: 0 candidates promoted to a crossing; 0 kernel receipts.**

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is an injective `poly(n)` SAT-decision query family already in `closure(Gamma57)` and unfound? NO: `tierc_45` left `PEqNP_imp_PPEqP45` uninhabited; `circuit_angle_relativization.md` audited C1-C9 with CROSSES = 0 (C6 Stockmeyer relative error refused on `q > 2^(n−1)`); `watson_candidate_46.md` killed 3 decision-to-majority candidates; `watson_algorithmic_method_53.md` killed 4 code-inspection candidates; `watson_short_proofs_54.md` settled the EQ-query finder (`2^n` vs `n+1`); `watson_derandomization_55.md` proved `MajLaw` `H = U`; rooms 50/51/52/56 settled Lambda-bond, tiling and quotient candidates. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the query-design residual to exact numerals: the `3CNF_3` law `#SAT = 8 − |φ|` (0 collisions) and its `n = 4` falsifier (`12 vs 13`); `Q3` pigeonhole `2^3 = 8 < 9` (18,767 collisions); `Q5`'s 12 fixed threshold queries collapsing to 7 distinct vectors (33,959 collisions at `n = 6`); `Q6`'s weight-layer/probe success at `n = 3` and 432 collisions on `exhaustive_n4_le2`; `Q8`'s exact `2^n`-query baseline (`0` collisions, `32 > 20` first `q2` violation). New named measurement: **CID (Count-Injectivity Deficit)**: the minimum number of collision pairs among declared `poly(n)` families at fixed budget is 353 (`Q6` on `sample_n4`), while the unique 0-collision family `Q8` pays `m = 2^n` [actions]; on `exhaustive_n3`, syntax-indexing drops the deficit to 0 with `m = 0` but dies at `n = 4`. This is an exact statement on the declared closure, not an impossibility theorem outside it.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a uniform `poly(n, |φ|)` syntax-indexed query designer producing `m = poly(n)` SAT-decision queries whose `D`-answer vector refines the `#SAT` equivalence relation on arbitrary 3-CNF formulas, using structure of `φ` that has no oracle-relative simulation". Source gate: published theorem or kernel receipt; must fail under S1/S2 if relativized; must not be Stockmeyer relative-error approximation, black-box oracle search, code-inspection memorization, or a restricted-class syntax law. **0 atoms imported into `closure(Gamma57)` by this room** (S1/S2/Lemma 17.7 are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: two zero-factor inertness bookings and ten named settlements/refusals were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; `THE_FORMULA.md` :34-35). The residual narrows from "can explicit `poly(n)` SAT-decision queries determine `#SAT(φ)`?" to "the exact Lean-shape specification in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving finite legs and the uninhabited bond)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite leg (`Q8` full truth-table query family, and the `3CNF_3` syntax law; finite ground only, no crossing):**
```
-- Exact finite truth-table query injectivity, U_n = Fin n -> Bool
def PointQuery (φ : Fin n → Bool → Bool) (a : Fin n → Bool) : Prop := φ a = true

def PointQueryVector (φ : Fin n → Bool → Bool) : Fin (2 ^ n) → Bool :=
  fun a => decide (PointQuery φ a)

def CountEqPointQuerySum (φ : Fin n → Bool → Bool) : Prop :=
  (Finset.univ.filter (fun a : Fin n → Bool => φ a = true)).card =
    (Finset.univ.filter (fun a : Fin n → Bool => PointQuery φ a)).card
-- finite-ground receipt: 2321/2321 exact point-sum identities, 0 collisions on all 5 populations;
-- (a) m = 2^n actions, first q2 violation 32 > 20 at sample_n5 empty formula (desc = 6 bits).

def SyntaxCountLaw3 : Prop :=
  ∀ (φ : List (Clause 3)),
    φ.Nodup → (∀ c ∈ φ, clauseOnVars c {0,1,2}) →
    #SAT φ = 8 - φ.length
-- finite-ground receipt: 256/256 exact identities, 0 collision pairs for Q7 on exhaustive_n3;
-- exact n=4 falsifier: (~x0 ∨ ~x1 ∨ ~x2) ∧ (~x0 ∨ ~x1 ∨ x2) [#SAT=12] vs
--                      (~x0 ∨ ~x1 ∨ ~x2) ∧ (~x0 ∨ ~x1 ∨ ~x3) [#SAT=13].
```

**Required (uninhabited) injective `poly(n)` query-design bond, `SHAPE57` as an ordinary term:**
```
def InjectiveCountQueryFamily (hD : SAT ∈ P (encCNF 1)) : Prop :=
  ∃ m : ℕ → ℕ, PolynomiallyBounded m ∧
    ∃ Q : (Σ n, CNF3 n) → Fin (m ·) → CNF,
      PolyTime (fun p i => Q p i) ∧
      (∀ (n : ℕ) (φ ψ : CNF3 n),
        (∀ i : Fin (m n), hD.decide (Q ⟨n, φ⟩ i) = hD.decide (Q ⟨n, ψ⟩ i)) →
          #SAT φ = #SAT ψ)

theorem injectiveCountQueryFamily_iff_sharpP_subset_FPNP
    (hD : SAT ∈ P (encCNF 1)) :
    InjectiveCountQueryFamily hD → #P ⊆ FP^NP
```
`InjectiveCountQueryFamily` demands a uniform `poly(n)` query designer whose `D`-answer vector refines the `#SAT` equivalence relation on all 3-CNF formulas. By Lemma 17.7 it implies `PP ⊆ P^NP` and hence, modulo the open leg `PEqNP_imp_PPEqP43`, `P = NP ⇒ PP = P`. By S1/S2 it must be non-relativizing; by §S5.9 no family in `closure(Gamma57)` inhabits it. `(a) m` prices actions [actions]; `(b)` auxiliary query parameters price description [bits]; `(c)` exact `#SAT` equality prices count precision [count units]; `(d) collision_pairs` prices the ground refusal [pairs]. They are never summed. **No inhabitant exists in `closure(Gamma57)`, and none is claimed.**

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | M1, M2, M57-Q1..Q8 and the two zero-factor inertness bookings kept in separate slots; no aggregate "query-design progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Kernel receipts anchor formal statements, exhaustive/collision-pair integer arithmetic anchors finite verdicts, published theorem statements anchor barriers; S1 and S2 share one relativization evidence pool, counted as one witness |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → collision ground → settlement → shape; any asymptotic injectivity claim read below the `n ≤ 6` finite-ground break is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :33 "The three guards are a product, not a checklist." ; :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | Guard applied before minting; `SHAPE57`, `CID`, `SyntaxCountLaw3`, `InjectiveCountQueryFamily` bound before the run; `CID` refusable, not inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Factor table applied before minting; no crossing composition found; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 57 differs from room 55 (hitting-set/PRG derandomization) and room 56 (joint constraint conjunction / automorphism quotient): residual is query-family injectivity on exact `#SAT` |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma57)` declared [D]; CROSSES = 0 and the two INERTNESS bookings are formal conditions inside it, not impossibility proofs |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound unbundled per [C] into M1/M2, four separate prices, pigeonhole filter vs collision witness, `Q8` vs poly(n); fixed bars, greedy search and boundary probe are filters, exact collision pairs are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET`, `desc(φ)`, `q1`/`q2`, clause-universe encoding, and `closure(Gamma57)` are conventions; REFUTED/SURVIVES-FINITE/OUT-OF-REACH/INERTNESS verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma57)` with 5 populations, 2321 formulas and 8 families; no claim that other query families cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond is typed (`V(φ) = V(ψ) ⇒ #SAT(φ) = #SAT(ψ)`); `(a) query_count` [actions], `(b) query_description_bits` [bits], `(c) count_precision` [count], `(d) collision_pairs` [pairs] held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `InjectiveCountQueryFamily` = 0; reported as OUT-OF-REACH / INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Marginal, quotient, clause-marker, threshold, weight, syntax-count and point-query readings kept distinct; "query" vocabulary does not identify a 0-collision finite population with a uniform injective family |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (`V(φ) = V(ψ) ⇒ #SAT(φ) = #SAT(ψ)`), `¬` (booking of CROSSES = 0, 2 INERTNESS and all exact collision witnesses); price of the missing bond is `m = 2^n` or collision pairs > 0 |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma57)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57 and Fig 9 :60 are three low-overlap lines converging on "no crossing query-design atom in `closure(Gamma57)`, required import is a non-relativizing injective `poly(n)` query family". World corroboration: S1 folklore oracle, Beigel 1994, Arora–Barak Exercise 17.5, Lemma 17.7 receipts; none overrules the figures. Strain test: no strained line; the BGS attribution disagreement in §0 S1 is reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `18553a74` with the single question "can explicitly constructed `poly(n)` SAT-decision queries have an answer vector injective on exact `#SAT(φ)`?"; ended with a decisive shadow-test verdict (relativizing query design REFUTED), a SUPPORT = 0 inertness booking for decider-code synthesis, 8 minted query-family objects settled by exact collision ground, 1 NOVELTY = 0 inertness booking, and the uninhabited `InjectiveCountQueryFamily` shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 5 fixed populations / 2321 formulas / 564,744 exact unordered pairs / 40 family-population measurements; 50,243 exact identity checks with 0 failures; exact `3CNF_3` law `#SAT = 8 − |φ|` (0 collisions, 256 formulas); canonical `n = 4` collision witness (`12 vs 13`, `Q1`/`Q7` inside `q2`); `Q3` pigeonhole collision `2^3 = 8 < 9` (18,767 pairs); `Q5` 12 threshold queries collapsing to 7 vectors; `Q6` n = 3 survival and `n = 4` failure (432 pairs); `Q8` 0 collisions on all 5 populations with `m = 2^n` and first `q2` violation `32 > 20`; named measurement `CID` (count-injectivity deficit).
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `InjectiveCountQueryFamily`, `#P ⊆ FP^NP`, `PP ⊆ P^NP`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP` remain uninhabited. Closure requires an OUTWARD non-relativizing syntax-indexed query designer whose `poly(n)` answer vector refines `#SAT` for all 3-CNF formulas (or a proof that no such designer exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting; zero factors NOVELTY = 0 and SUPPORT = 0; `3CNF_3` restricted injectivity vs `3CNF_4` falsifier; four separate prices; pigeonhole filter vs exact collision witness; `Q8` exponential exact baseline; BGS attribution disagreement reported.
5. **STATUS PER QUESTION:** (M57-Q1..Q5) REFUTED-with-exact-term; (M57-Q6) SURVIVES-FINITE at n = 3 only / REFUTED from n = 4; (M57-Q7) SURVIVES-FINITE restricted `3CNF_3` / REFUTED from n = 4 / OUT-OF-REACH; (M57-Q8) SURVIVES-FINITE exact finite leg / REFUTED `q2` / OUT-OF-REACH; (M1 crossing) CROSSES = 0; (M2) imported kernel receipt, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on query-design injectivity (all 8 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on a non-relativizing syntax-indexed query designer, or a separate room on `hAbs` / the Lambda-bond C-PROD line (outside this room's single question).
7. **TRAVERSAL:** ZOOM (class-level `#P ⊆ FP^NP` → explicit query-family stratum → exact collision-pair and bar numerals), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `InjectiveCountQueryFamily` = 0; S1/S2 force non-relativization, room 53 forces SUPPORT = 0 for code-inspection synthesis, and the fixed ground kills every explicit syntax-indexed poly(n) family tested.
9. **SHAPE AS ANSWER:** `SHAPE57`, `SyntaxCountLaw3`, `CID`, `InjectiveCountQueryFamily` written as ordinary terms with falsifiers (S1/S2/exact collision witnesses) and four separate prices; all 8 minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP43`, `hAbs`, M2, oracle attribution correction, room-46 `q > 2^(n−1)` and `q1(d)` action law, room-54 `q2(d)` and `desc` convention, room-55 `MajLaw`, CROSSES = 0 ledger. Did NOT transfer: `3CNF_3`'s `#SAT = 8 − |φ|` into `3CNF_4` (round-trip loss: canonical witness `12 vs 13`); `Q6`'s n = 3 full-probe coverage into a uniform law (loss: 432 collisions on `exhaustive_n4_le2`); `Q8`'s exactness into polynomial actions (loss: `m = 2^n`, `32 > 20`); Monty-Hall/greedy search into injectivity (loss: filter not witness). Attached at this stratum: `CID`, exact collision-pair census, 50,243 identity checks, 8 named query families.
11. **DEPTH:** deep and narrow: one question, 2321 formulas, 8 families, 3.127 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open query-design question; N_after = 2 zero-factor INERTNESS bookings + 8 settled candidates + 2 named measurement objects (`CID`, `SyntaxCountLaw3`) + 1 uninhabited Lean-shape bond. Closed minus spawned = +13 named refusals/out-of-reach bookings, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = query-family / collision-pair / action-bar stratum; error_named = yes (exact collision witnesses `12 vs 13`, `2 vs 3`, `1 vs 2`, exact pair counts `54,800`, `67,594`, `33,959`, `32 > 20`). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `InjectiveCountQueryFamily` → (1) relativizing reduction leaf: INERTNESS (NOVELTY = 0) + S1/S2 REFUTED; (2) code-inspection synthesis leaf: INERTNESS (SUPPORT = 0); (3) Q1/Q2/Q3/Q4/Q5 leaves: REFUTED exact collision witnesses; (4) Q6 leaf: SURVIVES-FINITE n = 3 / REFUTED from n = 4; (5) Q7 leaf: SURVIVES-FINITE `3CNF_3` / REFUTED from n = 4 / OUT-OF-REACH; (6) Q8 leaf: SURVIVES-FINITE exact finite leg / REFUTED `q2` / OUT-OF-REACH; (7) M2 leaf: imported kernel receipt, not re-derived; (8) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 8 query families freely; exact collision ground and shadow test decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 3.127 s Python exact ground, 0 Lean compiles, 0 wrapper calls, 0 tolerance widened.
16. **WORK SPLIT:** generation/test-heavy (~75% family design, exact collision ground and identity checks, published-receipt verification, ~25% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma57)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma57)` declared in §0 before the census; `closure(Gamma55)`, M1/M2, C1-C9, and rooms 46/53/54/55/56 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for formal in-repo statements, exact cslib names at pinned rev, exact published theorem statements plus venue/page/URL for S1/S2/S3, exact bitmask/collision-pair/identity arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE57`, `CID`, `SyntaxCountLaw3`, `InjectiveCountQueryFamily`, M57-Q1..Q8, the two `INERTNESS` bookings, `q1`, `q2`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; seven code defects corrected at identical budget/populations/families/bars/tolerances before the final results JSON; `(a) query_count` [actions], `(b) query_description_bits` [bits], `(c) count_precision` [count], `(d) collision_pairs` [pairs] all in their own units and never summed (Fig 12 :125-130); Monty-Hall/greedy search and pigeonhole booked as filters, never witnesses; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (query-design injectivity on exact `#SAT`), one new ground test with 8 named families and exact collision witnesses, 8 new named settlements and 2 zero-factor inertness bookings; M2, room-46 falsifiers and rooms 53/54/55 absences imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**NO EXPLICIT `poly(n)` SAT-DECISION QUERY FAMILY TESTED IN `closure(Gamma57)` IS INJECTIVE ON EXACT `#SAT(φ)` FOR ARBITRARY 3-CNF FORMULAS.** Shadow test first: the folklore oracle with `P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged) plus Beigel 1994 `P^{NP} ⊄ PP` REFUTE every relativizing `poly(n)` query design, so any surviving family must be syntax-indexed / non-black-box in a way that escapes relativization; `PP` is not known to be in `P^NP`. Decider-code query synthesis has SUPPORT = 0 (room 53's code-inspection collapse), booked `INERTNESS-NonBlackBoxQuerySynthesis57`; the relativizing query reduction has NOVELTY = 0, booked `INERTNESS-RelativizingQueryDesign57`. Eight genuinely novel syntax-indexed query families passed SUPPORT × REACHABILITY × NOVELTY (= 1) and were settled by exact ground over 2321 formulas / 564,744 pairs: `Q1`..`Q5` are REFUTED by exact collision witnesses inside or outside the fixed bars (canonical witness `12 vs 13` with all 8 marginal answers TRUE and `m = 8 ≤ q2 = 92`); `Q6` survives only on `exhaustive_n3` (0 collisions) and dies at `n = 4` (432 pairs, `13 vs 14`); `Q7` proves the exact restricted-class law `#SAT = 8 − |φ|` on `3CNF_3` (0 collisions, 0 SAT actions) and dies at `n = 4` (38,400 pairs on `exhaustive_n4_le2`); `Q8` is exact on all 5 populations (0 collisions, 2,321 point-sum identities) but pays `m = 2^n` actions, first `q2` violation `32 > 20`. The exact structural condition is partition refinement (`V_F(φ) = V_F(ψ) ⇒ #SAT(φ) = #SAT(ψ)`), and the exact falsifier is any collision pair `(φ, ψ)` with different counts and identical answer vector. The required non-relativizing bond `InjectiveCountQueryFamily` is typed in §8 and remains **uninhabited**; `CROSSES = 0` in `closure(Gamma57)`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma57)` beyond its own ground script/results and this paper. `PointQuery`, `PointQueryVector`, `CountEqPointQuerySum`, `SyntaxCountLaw3`, `InjectiveCountQueryFamily`, and `injectiveCountQueryFamily_iff_sharpP_subset_FPNP` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and equivalence statements are published-statement / cslib-declaration / kernel-receipt anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `#P ⊆ FP^NP`, `PP ⊆ P^NP`, `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, or `PP = P`, and does not assert that no injective `poly(n)` query family exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0`, the two `INERTNESS` bookings, and the OUT-OF-REACH verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exhaustive collision-pair counts and identity checks are finite integer facts.
