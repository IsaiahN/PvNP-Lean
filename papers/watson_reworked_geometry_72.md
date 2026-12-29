# WATSON ROOM 72: REWORK OF THE TWO FAILING GEOMETRIC MECHANISMS — DESCRIPTION-INDEXED ADAPTIVE RE-POOLING AND MEASURE-GUIDED CANTOR MIX-AND-MATCH (records-only)

MODE: grounded. Records-only rework of two previously failing mechanisms; **0 `.lean` edits**, 0 Lean builds, 0 kernel receipts, 0 existing paper or script modified, 0 push. Disjoint deliverables: `PvNP-Lean/papers/watson_reworked_geometry_72.md` + `PvNP-Lean/scripts/newmath_72_ground.py` + `PvNP-Lean/scripts/newmath_72_ground_results.json`. LOCAL COMMIT ONLY (main session pushes sequentially). No `P = NP`, no `P ≠ NP`, no `#SAT ∈ FP`, no `#SAT ∉ FP`, no `P = NP ⇒ PP = P` claim; no `sorry`, `admit`, or `axiom` used or smuggled. **CROSSES = 0.**

```
DECIDES:     if a description-indexed polynomial-action pool family (REWORK A)
             or a measure-guided exact-cover / coset-refinement coupling
             (REWORK B) recovers #SAT(phi) at additive precision < 1/2 at the
             exact half 2^(n-1) on explicit 3-CNF, non-relativizing, with
             [bits], [actions], [count], [precision] separate, then book
             CROSSING-72 with its exact receipt; if both fail exact ground
             under the fixed budget B72 and the shadow worlds (folklore oracle
             P^A=NP^A, PP^A!=P^A; Beigel 1994 P^{NP} not subset PP; Theorem
             58.2; Lemma 56.1), then book ABSENCE-REWORKED-GEOMETRY-72 with
             the exact price of the missing ingredient. A = B -> don't run it:
             the two acts are distinct, the two reworks are UNBUNDLED and
             never merged, and 0 tolerance is widened ([A]).
HOURS:       one exact finite-ground run: 261.009 s CPython big-int bitmask
             arithmetic, 472 exact 3-CNF formulas across n=3..8 for REWORK A (3 schemas),
             exact coset lattices n=2..7 plus ONE complete n=8 RREF census
             (7,866,259 cosets) for REWORK B (3 schemas); 0 Lean compiles,
             0 wrapper calls, 0 kernel receipts; expected information = exact
             first failing n, falsifier, action/bit/precision separation, and
             R_T round-trip gap, held apart from the time it took (Fig 12 :126-130).
PRIOR CASE:  HEAD 0133d73c (WATSON ROOM 72 launch, REMAINING_TASKS.md :2427-2444);
             HEAD dcd87236 (room 71 VERSIONS-71, CROSSES=0); room 68 Q6
             all-yes hitting-set adversary; room 57 Q1-Q8 query collisions;
             room 62 pysearch_counting_functional_62.md (26,520 behavior
             classes, TRUTH_SUM 2^n); room 65 pysearch_recursion_schemes_65.md
             (first uniform death n=6 MAJORITY_MINUS, exact 31 vs value 32,
             additive error 1); room 52 watson_lambda_tiling_52.md Lemma 52.1
             LB_min <= tau_fiber <= tau_pair <= Lambda*, TRIBES_4 LB_min=6,
             fractional dual 81/16, tau_fiber=9 (k<=8 infeasible over
             7,866,259 cosets); Theorem 58.2 (room 58); Lemma 56.1 (room 56).
ANALOGUE:    (A) a lab technician who stops choosing assay pools from the
             previous day's yes/no strip and instead cuts pools from the
             specimen's own barcode and incidence map, with a saturation
             ceiling that silently hides how many positive cells a pool holds;
             (B) a machinist who steers a finite grid of straight cuts with a
             flour-density map of where the material actually lies, then has
             to make the cuts whole. Actors = pool/coset/certificate; currency
             = [bits] description, [actions] D-calls or leaves, [count] exact
             #SAT or cover size, [precision] additive error, held separate and
             never summed (Fig 12 :125-126); anchor = exact bitmask #SAT,
             exact coset-lattice numerals, opened barrier statements. Effects
             travel, causes do not (Fig 6 :30): barcodes, assay chemistry,
             density maps and cutting tools do not enter the accounting;
             only effect-shapes do. Monty-Hall fractional coverage is search
             only ([B]).
LIMIT:       closure(Gamma72) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             At 10^6 games / one year of lifetime, cost does NOT stay flat:
             A3's trace-indexed exact actions grow ~2^(n-1) (15 -> 375 across
             n=3..8 on the fixed ground) and Rework B's exact coset lattice
             grows from 11 cosets at n=2 to 7,866,259 at n=8. Every verdict
             below is a formal condition on closure(Gamma72) and B72, never an
             impossibility theorem for arbitrary polynomial-time machines,
             circuit families, or future mathematics. P VS NP: OPEN.
```

---

## 0. Before-room declarations: verbatim [A]–[D], fixed budget, closure, shadow test

Between-room questions from the user, quoted verbatim and shaping every section:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

User's word for this room, verbatim (`REMAINING_TASKS.md` :2428-2429): **"can you rework the repooling to fit or the cantor mix and match set to fit?"** The word "or" is a union, not a partition (Fig 9 :54): **REWORK A and REWORK B are two unbundled sub-questions with separate verdicts, never merged, never averaged** (Fig 1 :19; Fig 2 :40). Under [C], the two independent moves are: (1) `UNBUNDLE` the compound user request into A (description-indexed pooling) and B (measure-guided Cantor refinement), each with its own falsifier and its own failure mechanism; (2) `IMPORT-OR-ABSENCE` test each reworked mechanism against the `SUPPORT × REACHABILITY × NOVELTY` guard and the shadow worlds before minting anything.

### 0.1 Fixed budget B72 — declared BEFORE the first run, never widened ([A])

| item | fixed value (declared before first run) | pre-booked refusal, never re-widened |
|---|---|---|
| B1 exactness boundary | additive half-width **`< 1/2`** at exact half **`2^(n−1)`**; granularity **1** on `#SAT(φ)` for every explicit 3-CNF; near-half probes `2^(n−1)−1`, `2^(n−1)`, `2^(n−1)+1` | no ±1 slack, no multiplicative `1+1/q(n)`, no randomized bounded-error `1/6`, no asymptotic / saddle-point / thermodynamic free-energy-density currency, no majority-accuracy substitution (room 46 B2; room 55 `MajLaw`; room 69 §4.3) |
| B2 action / description bars | `q1(d)=8d+32`, `q2(d)=2d+8` **[actions]**, `d=desc(φ)` **[bits]** (room-57 convention: `3+ceil(log2(n+1))+k*(3+3*(1+ceil(log2(2n+1))))`); `[bits]`, `[actions]`, `[count]`, `[precision]` reported **separately, never summed** | `ACTION_BAR_REFUSAL` on cap; no `2^n` truth-table, no full-cube or all-`2^n` coset action for a polynomial claim; no Pareto trade-off passed off as a conversion rate (Fig 12 :125-126) |
| B3 REWORK A ground | `n = 3..8`; **≤ 3** concrete description-indexed pool schemas; stratified families `THRESHOLD_RANDOM_3CNF`, `TRIBES_LIKE_3CNF`, `PLANTED`, `READ_TWICE`, `MAJORITY_HALF/PLUS/MINUS`; ≤ 24 formulas/family/n; fixed SplitMix64 seed `7257`; exact big-int bitmask `#SAT` cached | no new schema after seeing ground, no post-hoc family addition, no re-seeding |
| B4 REWORK B ground | `n = 2..8`; exact full coset lattice `n ≤ 7` (≤ 388,000 cosets, ≤ 3,600,000 split edges); **COMPLETE** `n=8` RREF lattice for `TRIBES_4` only (7,866,259 cosets; **NO Λ* DP at n=8**); **≤ 3** measure-guided coupling schemas; exact cover search `k ≤ 9`, ≤ 300,000 nodes, ≤ 180 s/call | `MESH_STUCK`, `NO_COVER_WITHIN_K`, `BNB_CAP`, `COVER_SEARCH_CAP` booked as named refusals; never raise `k`, node cap, or lattice size |
| B5 wall-clock cap | 900 s total; actual `261.009 s`, `status = OK`, `identity_failures = 0` | `BUDGET_ABORTED` on cap, no resume with widened limits |
| B6 identity checks | **0** failures allowed: `#SAT = tt.bit_count()`, uniform dual feasibility, `LB_min ≤ τ_fiber ≤ Λ*`, T1 (`g48`/`g50` imported, unmodified) | any identity failure aborts the run as `IDENTITY_FAILURE` |
| B7 pre-booked refusals | (i) answer-indexed/relativizing reworks: folklore oracle `P^A=NP^A, PP^A≠P^A` + Beigel 1994 `P^{NP} ⊄ PP`; (ii) trace-only readers: Theorem 58.2 (`≥ N` actions, `≥ N(1+⌈log₂ N⌉)` trace bits); (iii) all compositions: Lemma 56.1 (`Rel` closed under composition); (iv) fractional coverage `81/16` search-only [B]; (v) `SUPPORT × REACHABILITY × NOVELTY` guard; (vi) finite ground = `SURVIVES-FINITE` only; (vii) no `P=NP`/`P≠NP` claim; (viii) [A] never re-widened | zero factor ⇒ `INERTNESS` with factor named; no crossing claim without an exact receipt |

### 0.2 [B], [C], [D] in force

- **[B]** `81/16`, `7/4`, `27/8`, dual weights, mesh candidate counts, and B1/B2/B3 search orders are **selection diagnostics only**. They steer an exact search (that is the entire rework of Rework B) but are never a proof obligation, never an integral cover, and never a conversion rate from fractional coverage to an `< 1/2` certificate.
- **[C]** `UNBUNDLE` produces two disjoint mechanisms with disjoint failure locations: A fails at the **pool-information / action** boundary (the answer vector of a polynomial description-indexed family cannot determine `#SAT`, or the exact trace-indexed counter costs `~2^n` actions); B fails at the **integrality** boundary (`τ_fiber = 9` against fractional dual `81/16`, a lattice obstruction that no steering heuristic can remove). `IMPORT-OR-ABSENCE` is applied separately to each (§4).
- **[D]** `closure(Γ72)` = HEAD `0133d73c` in-repo TierC up to `FrontierTierC46` (`78b048ea`, EXIT=0 trio-only, 0 `sorryAx`) + `PROFILE-70` P1–P10 + rooms 52/56/57/58/62/65/68/70/71 exact verdicts + `watson/FIGURES_TEXT.md` (16 verbatim rows) + this room's exact finite ground; declared as a **formal condition**. Every absence below is absence in `closure(Γ72)` under B72, never an impossibility theorem in the unclosed universe.

### 0.3 Starting ledger (imported, not re-derived)

| # | exact statement | verified source |
|---|---|---|
| L1 | All-yes hitting-set adversary: pools chosen from previous yes/no answers admit `2^n` consistent hitting sets with distinct `#SAT` | room 68 Q6; room 57 Q1–Q8; room 62 `pysearch_counting_functional_62.md` (26,520 behavior classes, `TRUTH_SUM 2^n`); room 68 L4/L5 |
| L2 | First uniform death of description-indexed syntax recursion: `n=6 MAJORITY_MINUS`, exact `31` vs value `32`, additive error `1` | `pysearch_recursion_schemes_65.md` :314, :326-328 |
| L3 | Lemma 52.1 `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*`; `TRIBES_4`: `LB_min=6`, fractional dual `81/16=5.0625`, `τ_fiber=9`, `k≤8` infeasible over 7,866,259 cosets | `watson_lambda_tiling_52.md` :130, :190, :195, :203 |
| L4 | Theorem 58.2 / Cor 58.3: `f(trace_D(T))=#SAT(T)` on `Ω_N` iff `Q_D(T)={0,...,N−1}`; `≥ N` actions, `≥ N(1+⌈log₂ N⌉)` trace bits | `watson_trace_to_count_58.md` :180, :184-192 |
| L5 | Lemma 56.1 (`Rel` closed under composition); C1..C9 incl. C6 `IntegralConstructive`; shadow worlds S1 folklore oracle, S2 Beigel 1994 | `watson_constraints_crossing_56.md` :143-153, :258; `circuit_angle_relativization.md` :136/:138 |
| L6 | `FrontierTierC46` costed shapes uninhabited; `CROSSES = 0` through room 71 | `lean/FrontierTierC46.lean` :108-118, :495-523; `watson_analogue_versions_71.md` :392 |

### 0.4 Domain census (before any figure line; Fig 14 :178-196 readings built per domain)

- **R (residual), arity 5, symmetry, scale:** (a) the target exact shape (uniform poly-time `< 1/2` at `2^(n−1)` on explicit 3-CNF, non-relativizing); (b) the pool-selection index (previous answers vs `desc(φ)`/incidence/quotient/`trace_D`); (c) the measure-to-integral coupling (parallel streams vs measure-steered refinement); (d) the exact precision / actions / description bits / `R_T` gap; (e) the exact first failing `n` and falsifier. **Symmetry:** semantic equivalence is *not* interchangeable with description equivalence; a pool family that is invariant under syntax changes while preserving the truth table is answer-indexed (relativizing), whereas description-indexing breaks that symmetry deliberately. Fractional measure and integral cover are **not** interchangeable currencies ([B]; Fig 12 :125-126). **Scale:** uniform `poly(|φ|)` over all explicit 3-CNF, not finite `n ≤ 8`, not one coset lattice.
- **Partition or union (Fig 9 :54-58):** UNION of two independent reworks ([C]), A ∩ B = the shared exact-half precision boundary, each with its own loop. No average across schemas, families, or streams.
- **Order by dependency (Fig 3 :20-23):** shadow test → fixed budget → REWORK A exact ground → REWORK B exact ground → MINT guard → eight steps → compliance. A claim read below the shadow test or below Theorem 58.2 is a reading of nothing.

| domain | actors | currency (separate, never summed) | anchor |
|---|---|---|---|
| Rework A: presence-only pool / SAT decider | derived formula pools `P_i(φ)`, decider `D`, `trace_D` state | `[actions]` D-calls vs `q1(desc)`; `[bits]` `desc(φ)` and pool descriptor; `[precision]` integer `\|est − #SAT\|` | exact bitmask `#SAT`, collision pairs, folklore/Beigel shadow worlds |
| Rework B: exact coset lattice / minority fiber | cosets `q=a+H`, Z/F/H/A certificates, minority fiber `M`, dual weights `w_x` | `[actions]` leaves / cover blocks; `[bits]` tree & coset descriptors; `[count]` `\|M\|`, `τ_fiber`, `Λ*`; `[precision]` exact cover vs `ν*` | exact coset census (7,866,259 at `n=8`), Lemma 52.1 chain, `R_T` gap |
| Tether record / closure | pinned Lean shapes, prior room verdicts, 16 figure rows | no new currency | `file:line` archive verdicts, `78b048ea` |

### 0.5 Shadow test — FIRST, before any schema is minted

1. **Folklore oracle** `P^A = NP^A, PP^A ≠ P^A` and **Beigel 1994** `∃A, P^{NP^A} ⊄ PP^A`: any pool family computable from previous yes/no answers alone relativizes; a polynomial number of such pools cannot determine `#SAT` at additive `< 1/2` on explicit 3-CNF. `REACHABILITY = 0` for every answer-indexed rework before any ground is run.
2. **Theorem 58.2** applies to **trace-only readers**: if the reconstruction reads only `trace_D(T)` with `Q_D(T) ≠ {0,...,N−1}`, two unqueried coordinates collide and `#SAT` is undetermined; determining it requires `≥ N` actions and `≥ N(1+⌈log₂ N⌉)` trace bits. This governs **A3** (trace-indexed reader) directly.
3. **Lemma 56.1** (`Rel` closed under composition) applies to **all compositions**: composing a description-derived map with a relativizing decider oracle does not by itself produce a non-relativizing counting procedure. Therefore description-indexing must be genuine (syntactic incidence / quotient / trace structure that the oracle world cannot supply), not a relabelling of answers.
4. **[B]** Fractional dual `81/16` and all mesh weights are search diagnostics; they cannot supply the integral constructibility required by C6.

**Shadow verdict:** 0 schemas in either rework are minted as inhabitants; all 6 are scored under the guard in §4.

---

## 1. Exact target shape and unbundling

**TARGET SHAPE (exact residual):** a **uniform polynomial-time principle on explicit 3-CNF at additive precision `< 1/2` at exact half `2^(n−1)`**, non-relativizing, with description bits / SAT-decision actions / precision kept separate. Since `#SAT(φ)` is an integer, additive `< 1/2` means exact recovery of `#SAT(φ)` on every explicit 3-CNF, in particular distinguishing `2^(n−1)−1`, `2^(n−1)`, `2^(n−1)+1`.

**REWORK A (unbundled sub-question 1):** can a polynomial-size, **description-indexed** pool family (pools derived from `φ`'s clause structure, incidence graph, coset/quotient maps, or `trace_D` state — rather than previous yes/no answers) break the all-yes hitting-set adversary and recover `#SAT` at additive `< 1/2` on stratified exact ground? At most 3 concrete schemas, exact first failing `n` + falsifier.

**REWORK B (unbundled sub-question 2):** can **measure-guided splitting** close the integrality gap (`6 → 9` on `TRIBES_4`) and produce a polynomial-size exact-cover / coset-refinement tree at `< 1/2` precision, or does the gap reappear at a larger `n`? At most 3 concrete coupling schemas over the exact coset lattice, exact cover sizes vs fractional dual, exact first failing `n` + failing instance.

The two verdicts are reported separately in §2.6 and §3.5 and never merged.

---

## 2. REWORK A — description-indexed adaptive re-pooling (masking + remapping)

### 2.1 Exact model

`U_n = {0,1}^n` (bitmask length `N=2^n`); `S_φ` = truth table of explicit 3-CNF `φ`. A **pool** `P ⊆ U_n` is expressed as a derived formula `ψ_P` computable from `desc(φ)`; the SAT decider returns `D(ψ_P) = 1` iff `S_φ ∩ P ≠ ∅` (presence-only assay / saturating reporter, room 68). A pool family `Π(φ) = (P_1,...,P_m)` is **description-indexed** iff `(P_i)` is computed from `desc(φ)` — clause support masks, primal incidence graph, twin/quotient subspace, or `trace_D` history — and **not** from the yes/no bit vector alone. The reconstruction `c(φ)` is a fixed rule consuming the answer vector `V(φ) = (D(ψ_{P_1}),...,D(ψ_{P_m}))` plus description-derived structural data; precision = integer `|c(φ) − #SAT(φ)|`. Action count `m` is compared with `q1(desc(φ))` and `q2(desc(φ))`; `[bits]`, `[actions]`, `[count]`, `[precision]` are never summed.

### 2.2 The three schemas (≤ 3 by B3)

| id | name | description index (non-relativizing input) | masking / remapping | fixed reconstruction rule |
|---|---|---|---|---|
| **A1** | `INCIDENCE_CLUSTER_IE` | primal clause-variable incidence graph of `φ`; clause support masks | per connected component `C_j` on variable set `V_j`, clause-deletion pools `φ\|_{C_j\T}` for `\|T\| ≤ 2`, plus highest-degree variable-fix pools | depth-2 inclusion–exclusion on clause falsification subcubes inside `V_j`, multiplied over components and `2^{free}`; `0` if component UNSAT |
| **A2** | `TWIN_QUOTIENT_COSET` | twin-variable signatures across all clauses (syntactic automorphism pairs) | `H = span{e_u ^ e_v : (u,v) twins}`; pools = cosets `a+H` with remapping `x ↦ a ^ y`, `y ∈ H` | anti-invariance capacity rule: `2^{d−1}` per SAT coset with some `h ∈ H\{0}` anti-invariant on `q`, else `2^d` (saturating-pool assumption) |
| **A3** | `TRACE_REMASK_SPLIT` | `trace_D` = list of `(variable-fix mask, answer)` from prior D calls + clause incidence degree | next split variable maximizes trace-UNSAT incidence score; pools = two children subcubes; singleton leaves of dimension ≤ 1 | exact count by recursive child splitting and singleton D calls; `ACTION_BAR_REFUSAL` at `q1(desc)` |

A1 and A2 are fixed description-indexed pool families; A3 is adaptively **trace-indexed**, which is the strongest non-relativizing reading available without using the answer bits as an oracle shortcut.

### 2.3 Exact ground table (all 472 formulas, `n=3..8`, seed `7257`)

| `n` | formulas | A1 prec. fails / max err / actions max / answer-vector collisions | A2 prec. fails / max err / actions max / answer-vector collisions | A3 prec. fails / max err / actions max | `q1` at that `n` (range over ground) |
|---|---|---|---|---|---|
| 3 | 61 | 0 / 0 / 31 / 0 | **13** / 2 / 8 / 3 | 0 / 0 / 15 | 192–912 |
| 4 | 87 | **32** / 4 / 81 / 31 | 9 / 4 / 16 / 3 | 0 / 0 / 29 | 224–1808 (first A1 falsifier `q1=1520`) |
| 5 | 75 | 45 / 32 / 123 / 32 | 9 / 8 / 32 / 0 | 0 / 0 / 57 | 368–2240 |
| 6 | 87 | 67 / 140 / 174 / 46 | 4 / 10 / 64 / 0 | 0 / 0 / 109 | 512–2672 |
| 7 | 75 | 64 / 464 / 234 / 47 | 8 / 20 / 128 / 0 | 0 / 0 / 207 | 656–3104 |
| 8 | 87 | 79 / 1440 / 303 / 52 | 6 / 44 / 256 / 0 | 0 / 0 / 375 | 760–4120 |

All three schemas: **0 action-bar refusals** within `q1(desc)`; `identity_failures = 0`. Exact per-formula rows, answer vectors, `desc_φ_bits`, `pool_desc_bits`, `q1_actions`, `q2_actions` are in `scripts/newmath_72_ground_results.json` (`rework_A.schemas`).

### 2.4 First failing `n` and concrete falsifiers (REWORK A)

- **A1 `INCIDENCE_CLUSTER_IE` — first failing `n = 4`, `PRECISION_GE_HALF`.** Family `THRESHOLD_RANDOM_3CNF`, exact `#SAT = 4`, estimate `6`, **additive precision `2`** (≥ 1/2), `58` [actions], `desc(φ)=186` [bits], `pool_desc=348` [bits], `q1=1520` [actions], half `=8`, `half_distance=4`. Falsifier formula:
  `(~x0 OR x1 OR x2) AND (~x0 OR x1 OR x3) AND (~x0 OR ~x2 OR ~x3) AND (x0 OR ~x1 OR ~x2) AND (x0 OR ~x1 OR x3) AND (x0 OR x1 OR x2) AND (x0 OR x1 OR ~x3) AND (x0 OR ~x2 OR x3) AND (~x1 OR ~x2 OR ~x3) AND (x1 OR x2 OR ~x3)`.
  **Answer-vector collision at the same `n=4`:** this formula (`#SAT=4`) and `(~x0 OR ~x1 OR ~x2) AND (~x0 OR ~x1 OR ~x3) AND (~x0 OR x1 OR x3) AND (x0 OR ~x1 OR x2) AND (x0 OR ~x1 OR x3) AND (x0 OR x1 OR x3) AND (x0 OR ~x2 OR x3) AND (x0 OR x2 OR x3) AND (x1 OR ~x2 OR ~x3) AND (x1 OR x2 OR ~x3)` (`#SAT=2`) share the **identical 58-bit pool answer vector** `1111111111111111111111111111111111111111111111111111111101`. Cause: truncated depth-2 inclusion–exclusion cannot resolve 3-wise overlaps of clause falsification subcubes; the description-indexed incidence pools all answer yes.

- **A2 `TWIN_QUOTIENT_COSET` — first failing `n = 3`, `PRECISION_GE_HALF`.** Family `PLANTED`, exact `#SAT = 6`, estimate `8`, **additive precision `2`**, `4` [actions], `desc(φ)=35` [bits], `pool_desc=20` [bits], `q1=312` [actions], half `=4`, `half_distance=2`. Falsifier: `(x0 OR x1 OR ~x2) AND (x0 OR x1 OR x2)`.
  **Direct all-yes collision:** `(x0 OR ~x1 OR ~x2)` has `#SAT = 7`, yet both formulas give the **identical answer vector `1111`** on the twin-quotient coset pools. The coset capacity rule overcounts every SAT-but-not-full coset by `2^d − |S ∩ q|`, reproducing room 68's saturating-reporter failure inside a genuinely description-indexed family.

- **A3 `TRACE_REMASK_SPLIT` — first failing `n`: `null` on the fixed finite ground (`SURVIVES-FINITE` only).** Exact precision `0` on all 472 formulas, including every near-half probe; max actions `15, 29, 57, 109, 207, 375` for `n=3..8` (ratio ≈ `1.93×` per `n`), all within `q1(desc)`. **This is finite-ground support, not a crossing:** (i) the action law is exponential `~2^(n−1)` D-calls on dense near-half formulas (the worst case of binary splitting is `2^(n+1)−2`, room 46 `SelfReduceDPLL46`), so uniform polynomial action cannot be concluded, and B3's ground does not contain an `n` large enough to cross `q1`; (ii) Theorem 58.2 governs this trace-only reader: unless `Q_D(T) = {0,...,N−1}` (`≥ N` actions, `≥ N(1+⌈log₂ N⌉)` bits), an unqueried-coordinate collision leaves `#SAT` undetermined; (iii) by Lemma 56.1 composing trace-indexing with a relativizing `D` does not escape S1/S2. A3 therefore has `SUPPORT = 1` (finite exactness), `REACHABILITY = 0` (no uniform polynomial-action receipt), `NOVELTY = 1` — `INERTNESS` with zero factor `REACHABILITY`.

**Near-half probe check (`2^(n−1)±1`):** A1 fails additive `< 1/2` at `n=5 MAJORITY_MINUS` (`15` vs `16`, err `1`), `n=6 MAJORITY_HALF` (`32` vs `34`, err `2`), `n=7 MAJORITY_MINUS` (`63` vs `74`, err `11`), `n=7 MAJORITY_PLUS` (`65` vs `74`, err `9`), `n=8 MAJORITY_HALF/PLUS` (`130` vs `132`, err `2`); A2 fails at `n=7 MAJORITY_HALF` (`64` vs `80`, err `16`); A3 is exact on every probe. No tolerance was widened to absorb any of these numbers ([A]).

### 2.5 Answer-indexed control (all-yes hitting-set adversary, reproduced on this ground)

With `m = q2(desc_3cnf(n,1)) = 16` fixed answer-indexed coordinate-half pools, the all-yes transcript `1^16` is shared by formulas with many distinct exact counts on every `n`: `n=3` 42 formulas / 6 counts; `n=4` 64 / 12; `n=5` 48 / 12; `n=6` 62 / 27; `n=7` 54 / 25; `n=8` 63 / 35. This confirms why the *answer-indexed* mechanism cannot be reworked by tuning pool order or count, and why description-indexing (A1/A2/A3) was the only untried escape.

### 2.6 REWORK A verdict (separate, unbundled)

**`NO CROSSING-A / ABSENCE-DESCRIPTION-INDEXED-REPOOLING-72`.** Description-indexing genuinely breaks the *answer-indexed* symmetry (A2's collision at `n=3` is description-dependent, not answer-order-dependent), but (i) A1's depth-2 incidence IE and A2's twin-quotient capacity rule both die with additive error `≥ 2` already at `n=4` and `n=3`, with concrete all-yes answer-vector collisions; (ii) A3 is exact on finite ground but costs `~2^(n−1)` actions and is pinned by Theorem 58.2 + Lemma 56.1. `CROSSES_A = 0`. **Nothing in this verdict claims impossibility for arbitrary poly-time machines in the unclosed universe ([D]).**

---

## 3. REWORK B — measure-guided fat/thin Cantor mix-and-match refinement

### 3.1 Exact coset-lattice objects (imported verbatim from room 52)

`f : F_2^n → {0,1}` as a `2^n`-bit truth table; coset `q = a+H` (`H ≤ F_2^n`, `d = dim H`); leaf certificates one SAT decision each: **Z** (`a_q=0`, weight `2^d`), **F** (`a_q=2^d`), **H** (`∃ h ∈ H\{0}` with `f(x^h)=1−f(x)` on `q`, weight `2^{d−1}`), **A** (`d=0`, weight `f(x)`). Minority fiber `M` (zeros if `zeros ≤ ones`, else ones); `B_M = max |q ∩ M|` over valid cosets; `LB_min = ⌈|M|/B_M⌉`; uniform fractional dual `w_x = 1/B_M` gives `ν* = |M|/B_M` (verified feasible: `max_q |q ∩ M| · w_x = 1` on every evaluated instance); `τ_fiber` = min # valid cosets whose `M`-blocks partition `M` disjointly; `τ_pair`; `Λ*` = min leaves over binary linear-refinement trees. Lemma 52.1: `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*` (0 violations on this ground).

**The reworked coupling (difference from room 52):** room 52 ran the fractional/measure stream and the integral-cover stream in parallel. Here the measure certificate **steers** the integral search in three distinct ways (≤ 3 by B4). All three are evaluated on the exact same coset lattice; no heuristic can change the lattice's own optimum `τ_fiber`.

### 3.2 The three coupling schemas (≤ 3 by B4)

| id | name | how the measure certificate steers the integral search |
|---|---|---|
| **B1** | `DUAL_WEIGHT_GREEDY` | uniform dual `w_x = 1/B_M` ranks candidate `M`-blocks inside the uncovered set by covered dual mass (ties: larger `\|B\|`, lower dimension); exact disjoint partition by greedy selection |
| **B2** | `SLACK_ADAPTIVE_MESH` | filter-then-exact: keep every fat `B_M`-block and thin singleton plus, per `M`-point, the top-`R=8` blocks by dual weight covered (15,015 candidates vs 748,035 on `TRIBES_4`), then solve the exact integer disjoint cover on that reduced mesh (`k ≤ 9`) |
| **B3** | `DUAL_PRUNED_BNB` | dual-bound-steered exact branch-and-bound: MRV pivot on uncovered `M`-points, dual lower bound `⌈\|rem\|/B_M⌉` pruning, cap 300,000 nodes |

### 3.3 Exact ground table: TRIBES series over the exact coset lattice

| instance | `n` | cosets in lattice | `#SAT` | minority `\|M\|` | `B_M` | `LB_min` | fractional dual `ν*` | exact `τ_fiber` | exact `Λ*` | B1 cover | B2 cover | B3 cover |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `TRIBES_1` | 2 | 11 | 1 | 1 | 1 | 1 | `1` | 1 | 2 | 1 | 1 | 1 |
| `TRIBES_2` | 4 | 307 | 7 | 7 | 4 | 2 | `7/4` | 3 | 4 | 3 | 3 | 3 |
| `TRIBES_3` | 6 | 26,387 | 37 | 27 | 8 | 4 | `27/8` | 6 | 9 | 6 | **8** | `BNB_CAP` (300,001 nodes, 1.25 s) |
| `TRIBES_4` | 8 | **7,866,259** (complete RREF census) | 175 | 81 | 16 | 6 | `81/16` | **9** | n/a (B4: no Λ* DP at n=8) | **10** | `NO_COVER_WITHIN_K` (`k≤9`, 11,214 nodes, 15,015 mesh candidates) | `BNB_CAP` (300,001 nodes, 29.69 s) |

The `n ≤ 7` lattices match room 52 exactly (`n=2: 11/9/5; n=3: 51/77/16; n=4: 307/765/67; n=5: 2,451/9,517/374; n=6: 26,387/154,413/2,825; n=7: 387,987/3,351,149/29,212` cosets/split edges/subspaces). The `TRIBES_4` complete RREF census reproduces room 52's d=4 counts (`81 Z / 15,054 F / 42,606 H` over 3,212,592 cosets), d=5 (`0 Z / 558 F / 486 H`), d=6 (`0 Z / 4 F / 0 H`), d=7–8 (none) and the exact `τ_fiber = 9` (0 identity failures).

### 3.4 First failing `n` and concrete failing instance (REWORK B)

**First failing `n = 4` for all three coupling schemas**, instance **`TRIBES_2`** (`n=4`, `#SAT=7`, zeros `|M|=7`, `B_M=4`, `LB_min=2`, fractional dual `ν*=7/4=1.75`, exact `τ_fiber=3`, exact `Λ*=4`): every coupling schema returns an integral cover of size `3 > ⌈7/4⌉ = 2`, with exact `R_T` gap `3 − 7/4 = 5/4`. Thus the integrality gap already reappears at `n=4`, well before `TRIBES_4`.

**`TRIBES_4` (`n=8`) — the target gap is NOT closed:**
- fractional dual `81/16 = 5.0625`, `LB_min = 6`, exact integral optimum `τ_fiber = 9` (block-size composition obstruction from room 52: 81 is not a sum of 6 powers of two `≤ 16`, and the valid-coset packing rules out 7 and 8 blocks);
- **B1** measure-guided greedy returns `10` blocks — strictly *worse* than `τ_fiber=9`, `R_T = 10 − 81/16 = 79/16`;
- **B2** measure-filtered mesh (top-8 dual blocks per point + all fat/thin blocks) has **no cover within the fixed `k ≤ 9`** — the measure filter discards the very mid-size blocks the exact 9-cover needs;
- **B3** dual-pruned branch-and-bound hits the fixed 300,000-node cap (`BNB_CAP`) before certifying;
- exact `R_T` round-trip gap of the best possible integral cover against the fractional dual: `τ_fiber − ν* = 9 − 81/16 = 63/16 = 3.9375`.

**Cost separation (never summed):** B1's 10 blocks = `[actions]` leaves (1 SAT decision per leaf) with coset descriptors `[bits]`; B2's reduced mesh = 15,015 candidate blocks scanned out of 748,035 `[bits]`-described valid `M`-blocks, 11,214 search nodes `[actions]`; B3 = 300,001 nodes `[actions]`; `[count]` = 81 minority points, `τ_fiber = 9`; `[precision]` = exact `< 1/2` on `#SAT` requires exact integral cover, not `ν*`. The fractional measure `81/16` is **search only** ([B]) — it steers B1/B2/B3 and never substitutes for an integral cover.

### 3.5 REWORK B verdict (separate, unbundled)

**`NO CROSSING-B / ABSENCE-MEASURE-GUIDED-CANTOR-72`.** Measure-guidance changes *which* integral covers are found (B1 misses the optimum by 1 on `TRIBES_4`; B2's filter loses the 9-cover; B3's dual bound prunes but hits its fixed node cap), but it cannot close the lattice integrality gap: the gap reappears first at `n=4 TRIBES_2` (`2 → 3`, `R_T=5/4`) and persists at `TRIBES_3` (`4 → 6`, B2 returns 8) and `TRIBES_4` (`6 → 9`, `R_T=63/16`, B1 returns 10). `CROSSES_B = 0`. This is absence in `closure(Γ72)` under B4, not a theorem about all possible measure-guided schemes in the unclosed universe ([D]).

---

## 4. MINT guard (`SUPPORT × REACHABILITY × NOVELTY`) before minting

Applied to each schema **separately** before any minting (Fig 5 :33, :41; Fig 6 :21-22). Zero factor ⇒ `INERTNESS` with the factor named.

| proposed item | SUPPORT (exact receipt / exact finite ground) | REACHABILITY (`∈ closure(Γ72)` with exact bar) | NOVELTY (`∉ atoms(Γ72)`) | product | verdict before minting |
|---|---|---|---|---|---|
| A1 `INCIDENCE_CLUSTER_IE` | 1 — exact ground + falsifier at `n=4` | **0** — precision `≥ 2` at `n=4`, 31 collisions at `n=4`; S1/S2 + Lemma 56.1 | 1 — first incidence-IE clause-deletion pool family | **0** | `INERTNESS` (zero factor = REACHABILITY) |
| A2 `TWIN_QUOTIENT_COSET` | 1 — exact ground + all-yes collision at `n=3` | **0** — precision `2` at `n=3`, saturating-capacity error; S1/S2 + Lemma 56.1 | 1 — first twin-signature quotient pool family | **0** | `INERTNESS` (zero factor = REACHABILITY) |
| A3 `TRACE_REMASK_SPLIT` | **1** — 0/472 precision failures on finite ground | **0** — `~2^(n−1)` actions (15→375), Theorem 58.2 (`≥ N` actions), Lemma 56.1 | 1 — first trace-state incidence-scored split | **0** | `INERTNESS` (zero factor = REACHABILITY; finite survival only) |
| B1 `DUAL_WEIGHT_GREEDY` | 1 — exact cover sizes on complete lattice | **0** — `10 > 9` on `TRIBES_4`, gap `5/4` already at `n=4`; C6 `IntegralConstructive` | 1 — first dual-weighted greedy partition | **0** | `INERTNESS` (zero factor = REACHABILITY) |
| B2 `SLACK_ADAPTIVE_MESH` | 1 — exact reduced-mesh cover sizes | **0** — `8 > 6` on `TRIBES_3`; `NO_COVER_WITHIN_K` on `TRIBES_4`; C6 | 1 — first dual-filtered mesh refinement | **0** | `INERTNESS` (zero factor = REACHABILITY) |
| B3 `DUAL_PRUNED_BNB` | 1 — exact optimum on `TRIBES_1/2`, exact `BNB_CAP` refusal on `TRIBES_3/4` | **0** — `BNB_CAP` at 300,001 nodes on both; cannot certify `< 1/2` cover; C6 | 1 — first dual-bound MRV B&B | **0** | `INERTNESS` (zero factor = REACHABILITY) |
| `ABSENCE-REWORKED-GEOMETRY-72` (this paper's ledger) | **1** — exact `file:line`, ground numerals, falsifiers | **1** — exact verification inside `closure(Γ72)` | **1** — first unbundled rework of both failing geometric mechanisms | **1** | **BANK as absence ledger** (question/ledger, not an inhabitant) |

**Guard verdict:** `CROSSES = CROSSES_A + CROSSES_B = 0 + 0 = 0`; 0 atoms imported; 0 Lean receipts. Minting is free, the ground decides (Fig 2 :45, Fig 9 :60).

---

## 5. Eight steps PERCEIVE → REPEAT (S1–S8)

- **S1 - PERCEIVE:** residual in effect terms = two named geometric mechanisms (description-indexed re-pooling; measure-guided Cantor refinement) previously failed at `2^(n−1)` precision; user asked to rework them to fit the exact required shape. Both reworks unbundled ([C]); [A] tolerance fixed before first run.
- **S2 - ROUTE:** `FALSIFIED-with-exact-term` on A1 (`n=4`, err `2`), A2 (`n=3`, err `2`), B1/B2/B3 (`n=4 TRIBES_2`, `2 → 3`, `R_T=5/4`); `SURVIVES-FINITE` on A3 (0/472 precision failures, `~2^(n−1)` actions); `BROKEN · mechanism` on all-yes hitting-set pooling (control) and parallel measure/integral streams (room 52); `OUT-OF-REACH` on all 6 schemas as uniform `< 1/2` polynomial constructions.
- **S3 - MINT:** `SUPPORT × REACHABILITY × NOVELTY` applied per schema (§4); all six `0` with zero factor `REACHABILITY`; `ABSENCE-REWORKED-GEOMETRY-72` banked as ledger (`1×1×1`).
- **S4 - ACCEPT:** two separate verdicts accepted (`NO CROSSING-A`, `NO CROSSING-B`); fixed budget B72 honored with 0 widenings and named refusals (`MESH_STUCK`, `NO_COVER_WITHIN_K`, `BNB_CAP`, `ACTION_BAR_REFUSAL`).
- **S5 - SETTLE:** settled by exact bitmask `#SAT`, exact coset-lattice numerals (7,866,259 cosets at `n=8`), exact collision vectors, exact dual/cover fractions, and opened barrier statements. `identity_failures = 0`; `status = OK`; `261.009 s`.
- **S6 - PROMOTE:** `R_T` metered for both reworks. **A:** `T_A` projects `φ` to the pool answer vector `V(φ)` (many-to-one, losing the count fiber); `T_E` attempts to reconstruct `#SAT` from `V` — `R_T(A1,n=4) = |6−4| = 2` blocks of count, `R_T(A2,n=3) = |8−6| = 2`; for A3 `R_T = 0` on finite ground but the action round trip scales `~2^n`, so promotion fails at the action bar. **B:** `T_A` projects the integral cover to the fractional dual `ν*`, `T_E` attempts to reconstruct an integral cover of size `⌈ν*⌉`; `R_T = τ_fiber − ν*`, exact `5/4` at `TRIBES_2`, `21/8` at `TRIBES_3`, **`63/16` at `TRIBES_4`** (B1's greedy round trip `79/16`, B2 no cover within `k≤9`, B3 node-capped). Round trip is not reversible; **0 promotions**.
- **S7 - NO φ IN closure(Γ) CLOSES R (SEARCHED → INWARD → OUTWARD, in that order):**
  - **SEARCHED (asked first):** is any description-indexed pool family or measure-guided coupling already in `closure(Γ72)` inhabiting the exact shape? NO — room 68 Q6/room 57/room 62/room 65 close answer-indexed and syntax-indexed pooling; room 52 closes parallel measure/integral covering; `FrontierTierC46` costed shapes remain uninhabited; room 71 `CROSSES=0`. Absence booked in `closure(Γ72)` only (Fig 8 :39), never promoted to nonexistence.
  - **INWARD (opposed to OUTWARD; never read against it):** sharpened the residual from "rework the repooling or the Cantor set" into two exact sub-questions with separate action/bit/precision bars, exact first failing `n`, and exact falsifiers; no tolerance widened ([A]).
  - **OUTWARD (effect-terms characterization of any admissible future rework):** A would require a description-indexed pool/remapping family whose answer vector at `poly(|φ|)` D-calls is injective on `#SAT` at granularity 1 for *all* explicit 3-CNF, defeating S1/S2 and the Theorem 58.2 `≥ N` action bound; B would require an integral-constructible (C6) coset-refinement/cover tree of size `poly(|C|)` whose measure certificate *proves* integral feasibility (not merely steers a search that remains at `τ_fiber − ν* ≥ 63/16` on `TRIBES_4`). **0 atoms imported.**
- **S8 - REPEAT:** the REACH is different only by the addition of `ABSENCE-REWORKED-GEOMETRY-72`, 6 exact schema verdicts, and named refusals; 0 new kernel terms, 0 tolerance widened. A second run on `closure(Γ72)` without a new OUTWARD receipt is a rename (five failures #1/#5).

---

## 6. All-16-row figure compliance (13 figures + Fig 14 + Operators + Symbols; verbatim from `watson/FIGURES_TEXT.md`)

| row | governing line (verbatim, `Fig N :line`) | independent application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | REWORK A and REWORK B graded separately, each schema per `n` and per family; 0 aggregate "rework score"; exact bitmask `#SAT`, exact collision vectors, exact coset numerals are the only metrics |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves" ; :30 "you push on it, it is not an anchor." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Anchors = exact `#SAT` bitmasks, exact coset census, pinned archive verdicts; the fractional dual and A1/A2 pool answer vectors are *not* anchors (they move with the pool family / mesh filter); room 52 and this room's `TRIBES_4` census agree as **one** evidence pool, not two witnesses; 16 verbatim disagreements in §2–§3 never averaged |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → fixed B72 → exact ground → MINT guard → eight steps; any crossing claim read below Theorem 58.2, C6 integral constructibility, or `< 1/2` granularity is a reading of nothing |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | Same description→answer→count / measure→integral→count relation across both reworks; `R_T` metered in S6 (`2`, `2`, `0` finite/`~2^n` actions, `5/4`, `21/8`, `63/16`, `79/16`), never assumed reversible |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a" ; :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one." | `NO CROSSING-A`, `NO CROSSING-B`, `ABSENCE-REWORKED-GEOMETRY-72`, `ACTION_BAR_REFUSAL`, `MESH_STUCK`, `NO_COVER_WITHIN_K`, `BNB_CAP`, `R_T` bound as ordinary refusable terms before running; none of the costed shapes inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | `closure(Γ72)` declared [D]; `CROSSES = 0`, 0 atoms imported; **shape rule**: the *field* is free (incidence graph, twin quotient, trace state, dual weights, mesh filters), the *shape* is not (`< 1/2` at `2^(n−1)`, poly actions, non-relativizing, integral constructibility); **effects travel, causes do not** — assay saturation, flour density, cutting tools are excluded from the complexity accounting; disagreements reported never averaged |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 72 differs from rooms 52/68/71: it reworks the two named failing mechanisms rather than re-running parallel streams (52), grading analogues (68), or auditing versions (71), matching the user's verbatim rework request |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." ; :39 "So a search that finds nothing is never a proof of absence." ; :48 "How much two frames draw on the same evidence decides both whether their agreement means anything and whether their union has any surplus. Two frames that overlap almost" ; :50 "But shared atoms are not the signature. Two frames can hold the same atom by convergence, reaching it separately, which is corroboration at maximum independence." | All refusals are conditions on `closure(Γ72)`; A3's `SURVIVES-FINITE` and B1's `10` vs room 52's `9` are *not* absence proofs in the unclosed universe ([D]); room 52's `τ_fiber=9` and this room's independently recomputed `9` are convergence at maximum independence, NOVELTY = 0 for that numeral |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] splits the compound request into REWORK A and REWORK B with separate verdicts (never merged); fractional dual `81/16`, `7/4`, `27/8`, mesh candidate counts and dual steering weights are **filters** ([B]); exact `#SAT`, exact collision vectors, exact `τ_fiber`, exact `R_T` are **witnesses** |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | B72, `q1`/`q2`, `desc(φ)`, `closure(Γ72)`, `R_T`, and the [A] half-width are authored conventions; `NO CROSSING-A`, `NO CROSSING-B`, `ABSENCE-REWORKED-GEOMETRY-72`, `INERTNESS`, and named refusals are verdicts about this closure only |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :70 "A test harness is a substituted habitat. Which is why a synthetic solve proves wiring and never capability." | Habitat = enumerated seed `7257` 3-CNF families (`n=3..8`), TRIBES_1..4, exact coset lattices `n≤7` + complete `n=8` RREF; A3's 0/472 finite precision failures prove wiring of the trace-indexed splitter, never uniform capability |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A" ; :97 "This is not an analogy. Chemistry hit it first: silver fulminate and silver cyanate have the same composition and different properties, which is what forced" ; :117 "isomer. Same atoms, different bond, different substance. The difference is invisible in the formula and decisive in the behaviour." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" ; :130 "Summing them into one figure is the error this names, not the fix for it. A price in bits and a price in actions are two readings, held apart." | Central figure: description-indexing changes the *bond* between `φ` and its pools (A1/A2/A3 are isomers of answer-indexed pooling with different effect-shapes); measure-steering changes the *bond* between `ν*` and the cover search without changing `τ_fiber` (isomers of room 52's parallel streams). `[bits]`, `[actions]`, `[count]`, `[precision]` reported separately, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from all 6 schemas to the exact target shape = 0; reported as `NO CROSSING-A`, `NO CROSSING-B`, `INERTNESS`, `ACTION_BAR_REFUSAL`, `MESH_STUCK`, `NO_COVER_WITHIN_K`, `BNB_CAP`, never silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | `#SAT` reading, pool-answer-vector reading, exact-cover reading, fractional-dual reading, trace-action reading kept separate at every `n`; `V(φ)=1111` for two formulas with `#SAT=6` and `#SAT=7` is *not* identity; `81/16 ≠ 6 ≠ 9 ≠ 10`; A3's finite exactness ≠ uniform polynomial action |
| Operators table | :47 "⇒" ; :48 "production" ; :49 "A produces B; B did not exist before" ; :65 "¬" ; :66 "negation" ; :67 "this does not hold" ; :75 "A bond costs what it could have been." | Load-bearing `⇒` (a crossing would produce an `< 1/2` polynomial decider from `CircuitSAT ∈ P`, not mere `→`), `¬` (booking `CROSSES_A = 0`, `CROSSES_B = 0`, `INERTNESS`, refusals), price of the missing bond = `R_T(A2,n=3)=2`, `R_T(B,TRIBES_2)=5/4`, `R_T(B,TRIBES_3)=21/8`, **`R_T(B,TRIBES_4)=63/16`**, `~2^(n−1)` trace actions, `300,001`-node cap |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" ; :43 "One object, region or entity being tracked. R is measured per slot, never as a single global" ; :44 "number." | `closure(Γ72)` is the declared formal condition; `R` measured per rework, per schema, per `n`, and per currency, never aggregated into a single rework score |

**Triangulation:** Fig 6 :21-22/:30, Fig 8 :32/:39, Fig 9 :54/:60, Fig 12 :46/:125-126/:130, and Fig 14 :3/:58 are five low-overlap lines converging on "field free, shape fixed, measure is a filter and exactness an integral witness." **Strain test:** no figure line strained by the main ruling; the two named failures (description-indexed capacity overcount; measure/integral gap) are domain re-censuses reported verbatim and never averaged with the figures.

---

## 7. Five named failures audit (`watson/WATSON_Custom_GPT.md` :411-415)

1. **Rooms that rename a closure.** No prior room is re-run or re-derived: room 52's `τ_fiber=9`, room 65's `n=6` death, Theorem 58.2 and Lemma 56.1 are imported anchors (§0.3). The new work is 6 explicitly declared schemas on exact finite ground with named falsifiers and refusals.
2. **The anchor read too narrowly.** Kernel receipts get `file:line` + `78b048ea` grade; exact bitmask `#SAT`, collision vectors, coset census counts, and exact rational `R_T` gaps get exact-integer/Fraction grade; folklore/Beigel/Theorem 58.2/Lemma 56.1 get opened-statement grade; assay saturation and density-map analogies get filter/reading grade only; thermodynamic-limit approximation and unproved uniform statements get "no line governs this quantity".
3. **Inert vocabulary.** Every operative term (`NO CROSSING-A`, `NO CROSSING-B`, `ABSENCE-REWORKED-GEOMETRY-72`, `INCIDENCE_CLUSTER_IE`, `TWIN_QUOTIENT_COSET`, `TRACE_REMASK_SPLIT`, `DUAL_WEIGHT_GREEDY`, `SLACK_ADAPTIVE_MESH`, `DUAL_PRUNED_BNB`, `R_T`) names a schema, a figure/step, or a measured failure; deletable labels were deleted.
4. **Pricing that is descriptive.** Every price states unit, count, and source (e.g. `58 [actions]` vs `q1=1520 [actions]`, `186 [bits]` formula + `348 [bits]` pools, `additive precision 2 [count units]`, `τ_fiber − ν* = 63/16`); `[bits]`, `[actions]`, `[count]`, `[precision]` never summed; all caps fixed in B72 before the run.
5. **Repetition as traction.** One loop on `closure(Γ72)`; 6 schemas, 2 separate verdicts, 2 exact collision falsifiers, 4 TRIBES coset-lattice evaluations including a complete `n=8` census, 4 named refusal types, 6 guard rows, and 16 figure rows are distinct new settlements; `CROSSES = 0`, 0 kernel receipts reported honestly.

---

## 8. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the user's verbatim word ("can you rework the repooling to fit or the cantor mix and match set to fit?") and [A]–[D] at HEAD `0133d73c`; ended with two unbundled exact verdicts (`NO CROSSING-A`, `NO CROSSING-B`), `ABSENCE-REWORKED-GEOMETRY-72`, 6 exact schema refusals, 2 pool-answer collision falsifiers, exact TRIBES_1..4 coset-lattice table, and `R_T = 63/16` on `TRIBES_4`; `CROSSES = 0`, 0 `.lean` edits.
2. **WHAT TRACTION HAS BEEN FOUND:** exact 3-CNF ground (472 formulas, `n=3..8`, seed `7257`) proves A1 dies first at `n=4` (err `2`, 31 collisions) and A2 dies first at `n=3` (err `2`, all-yes collision `1111` on `#SAT=6` vs `#SAT=7`), while A3 is exact on all 472 formulas but costs `~2^(n−1)` actions and is pinned by Theorem 58.2; exact coset lattices `n≤7` plus a complete `7,866,259`-coset `n=8` census confirm `LB_min=6`, `ν*=81/16`, `τ_fiber=9` and prove measure-steered coupling does not close the gap (first failure `n=4 TRIBES_2`, `2→3`, `R_T=5/4`; `TRIBES_4` B1=`10`, B2=`NO_COVER_WITHIN_K`, B3=`BNB_CAP`); 0 identity failures in `261.009 s`.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** a description-indexed `poly(|φ|)`-action pool family injective on `#SAT` at granularity 1 against S1/S2/Theorem 58.2; or an integral-constructible (C6) measure-to-cover principle whose `R_T` vanishes on `TRIBES_4` and scales polynomially; or a proof of nonexistence — neither attempted here.
4. **AGGREGATE SURFACED:** the two failing mechanisms fail for **different** reasons and neither is repaired by the untried coupling — description-indexing alone changes which pools are asked but still leaves an all-yes collision (A1/A2), while trace-indexing buys exactness only at `~2^n` actions (A3); measure-steering alone changes which covers are found (B1 misses `9` by 1, B2's dual filter deletes the optimal cover, B3 hits its node cap) but cannot alter the lattice optimum `τ_fiber=9` against `ν*=81/16`. Reported separately, never averaged ([C]).
5. **STATUS PER QUESTION:** REWORK A = `NO CROSSING-A`; REWORK B = `NO CROSSING-B`; joint = `ABSENCE-REWORKED-GEOMETRY-72`; `CROSSES = 0`; all six schemas `INERTNESS` (zero factor = REACHABILITY); 0 atoms imported.
6. **WHICH ARE ROOMS:** none of the six schemas is a room on `closure(Γ72)` under B72; a future room requires a new OUTWARD receipt with exact poly-action / integral-constructible / non-relativizing teeth, never a re-run of these schemas with a widened bar.
7. **TRAVERSAL:** ZOOM (one compound user word → two unbundled sub-questions → 6 schemas → exact first failing `n` and falsifier per schema → `R_T`), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from all 6 schemas to the exact `< 1/2` polynomial shape = 0; any answer-indexed pool by S1/S2, any trace-only reader with `< N` actions by Theorem 58.2, any composition by Lemma 56.1, any fractional coverage as a proof obligation by C6/[B], any `~2^n` action counter by B2.
9. **SHAPE AS ANSWER:** `NO CROSSING-A`, `NO CROSSING-B`, `ABSENCE-REWORKED-GEOMETRY-72`, `R_T`, and all 6 schema names bound as ordinary refusable terms with exact prices, falsifiers, and guard scores (§4).
10. **TRANSFER AUDIT:** carried unchanged: B1–B10/P1–P10 of rooms 70/71, S1/S2, Theorem 58.2/Cor 58.3, Lemma 56.1, C1..C9 (esp. C6), Lemma 52.1, `TRIBES_4` `6/81/16/9`, room 65 first uniform death `n=6 MAJORITY_MINUS`, room 62 `26,520` behavior classes, all 16 verbatim figure rows. Did NOT transfer: A3 finite exactness into a polynomial action law; `81/16` fractional coverage into an integral `9`-cover; B1/B2/B3 search steering into a reduction of `τ_fiber`; assay saturation or density-map intuition into a complexity bound; `2^n` truth tables or `7,866,259` cosets into an admissible polynomial action count. Attached at this stratum: 6 schema verdicts, 2 collision falsifiers, 4 TRIBES evaluations, `R_T` gaps, 4 named refusal types.
11. **DEPTH:** deep and narrow on two named mechanisms, exact ground `n≤8` (A) and complete coset lattice `n=8` (B), 0 tolerance widened, 0 Lean builds.
12. **DISTANCE (Doppler):** N_before = 1 compound rework request + 2 named failing mechanisms; N_after = 6 declared schemas + 2 unbundled verdicts + 2 pool-answer collision falsifiers + 4 TRIBES coset-lattice evaluations (including 7,866,259 cosets) + 4 refusal types + 6 guard rows + `R_T` numerals (`2`, `2`, `5/4`, `21/8`, `63/16`, `79/16`); closed minus spawned = +28 exact settlements, 0 kernel terms; zoom depth = schema/first-failing-`n`/currency stratum; error_named = yes (`2` at A1 `n=4`, `2` at A2 `n=3`, `5/4` at `TRIBES_2`, `63/16` at `TRIBES_4`, `~2^(n−1)` actions, `300,001` nodes, `15,015/748,035` mesh candidates). ETA not computable (finite ground only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** user word → (1) §0 ledger/shadow leaf; (2) §1 exact-shape leaf; (3) §2 REWORK A leaf (`NO CROSSING-A`); (4) §3 REWORK B leaf (`NO CROSSING-B`); (5) §4 MINT guard leaf; (6) §5 eight-step leaf; (7) §6–§9 compliance/absence leaf; (8) required OUTWARD ingredient: honestly external/open, 0 leaves kernel-discharged.
14. **MANUFACTURE:** manufactured 6 schemas, 6 guard rows, 2 separate verdicts, and 4 named refusal terms freely; exact `#SAT` bitmasks, exact coset census, exact collision vectors, verbatim figure lines, and opened barrier statements decide every settlement (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** `261.009 s` CPython exact-ground run (within 900 s B5 cap, `status=OK`, `identity_failures=0`); 0 Lean compiles, 0 wrapper calls, 0 push, 0 tolerance widened.
16. **WORK SPLIT:** ~75% exact schema implementation and ground verification, ~25% MINT guard, shadow test, five-failures audit, figure compliance, and 17-item aggregate.
17. **REPEAT / STATUS:** one loop on `closure(Γ72)`; a second loop on the same closure without a new OUTWARD receipt or new exact shape is refused as a rename.

---

## 9. Absence booking and explicit no-receipt / no-claim statement

**`ABSENCE-REWORKED-GEOMETRY-72` (booked, exact price of the missing ingredient):** the exact residual remains a uniform polynomial-action, non-relativizing principle on explicit 3-CNF at additive precision `< 1/2` at `2^(n−1)`, with `[bits]`, `[actions]`, `[count]`, `[precision]` separate. What is missing is **not** another pool ordering or another measure heuristic:
- REWORK A's exact price: a description-indexed pool family must convert syntactic/incidence/quotient information into an **injective** count statistic at `poly(|φ|)` D-calls, escaping both the all-yes hitting-set collision (A1 `n=4`: `#SAT=4` vs `2` on one 58-bit answer vector; A2 `n=3`: `#SAT=6` vs `7` on `1111`) and Theorem 58.2's `≥ N` trace-action floor (A3).
- REWORK B's exact price: a measure certificate must become an **integral-constructible (C6)** cover/refinement of size `poly(|C|)`, closing `R_T = τ_fiber − ν* = 63/16` on `TRIBES_4` and `5/4` on `TRIBES_2` without relying on fractional coverage as a proof obligation ([B]).
No such ingredient is in `closure(Γ72)` under B72; `CROSSES_A = 0`, `CROSSES_B = 0`, `CROSSES = 0`. By [D] this is a formal condition on `closure(Γ72)`, not a claim about the unclosed universe.

- **No receipt:** this room produced **zero Lean kernel receipts**, zero `.lean` declarations or edits, zero axioms, zero `sorry`/`admit`, zero modified prior papers or scripts, zero new atoms in `closure(Γ72)` beyond this absence ledger, and zero push. Exact ground lives in `scripts/newmath_72_ground.py` and `scripts/newmath_72_ground_results.json` (`status=OK`, `identity_failures=0`, `261.009 s`); imported archive receipts (`78b048ea`, Theorem 58.2, Lemma 56.1, Lemma 52.1) are anchors, not receipts produced here.
- **No claim:** this room claims **no `P = NP`, no `P ≠ NP`, no `#SAT ∈ FP`, no `#SAT ∉ FP`, no `P = NP ⇒ PP = P`, no `PP ≠ P`, no algorithm, no lower bound, and no crossing**; A3's 0/472 finite exactness is `SURVIVES-FINITE` only and B1/B2/B3's cover sizes are finite-ground diagnostics only. Every absence, refusal, and `R_T` gap is a formal condition on `closure(Γ72)` and B72; the universe of polynomial-time machines, oracle worlds, coset lattices, and future mathematics is unclosed and a compound of infinity.

**NO P VS NP CLAIM. Circle.**
