# WATSON ROOM 63 — PYTHON COMBINATORIAL PROGRAM SYNTHESIS: HARD-INSTANCE GENERATOR `H(M)` FOR `#3SAT` COUNTERS

MODE: grounded. Records-only A-side answer-function synthesis room: 0 `.lean` edits, 0 Lean builds, 0 kernel receipts, 0 existing paper or script modified, `scripts/pysearch_62.py` and room 62's paper untouched, LOCAL COMMIT ONLY (no push; main session pushes sequentially). Deliverables: `PvNP-Lean/scripts/pysearch_63.py`, `PvNP-Lean/scripts/pysearch_63_results.json`, `PvNP-Lean/papers/pysearch_hard_instance_generator_63.md`. No P=NP and no P≠NP claim; no `sorry`, `admit`, or `axiom` smuggled.

```
DECIDES:     if bottom-up DSL synthesis over the declared M-population yields an H with 100% held-out kill -> we book "candidate generator SURVIVING the tested M-population" with its exact structural exploit and unbundled prices; if any M survives all H -> we book the exact scoped negative "no generator of cost <= c in DSL X kills any M in the tested population" (outcome here: 0/936 kill M8: comp_decomp; max held-out 13/14).
HOURS:       one frozen-budget run: 1,053 M ASTs -> 48 selected M's, 936 generator ASTs x 48 M's = 44,928 evaluations, 4 workers, measured 3.33 s wall against a declared 240.0 s cap; 0 kernel receipts.  Hours buys a census-completion/falsification table, NEVER a lower bound.
PRIOR CASE:  watson_candidate_47.md C2 `CountDelayedDiagonal` (REFUTED: t=4, k=15 unrealizable over 43,146 union masks; 39/42 defeated with exact count) and C1 `OracleDPLLMultiplicityGap` (SURVIVES-FINITE / OUT-OF-REACH); watson_exact_count_certificates_60.md (`half`/`plus`/`minus` counts 2^(n-1)-1 / 2^(n-1) / 2^(n-1)+1); room 62's bottom-up enumerative DSL + behavior-vector deduplication paradigm.
ANALOGUE:    a locksmith's test-key rack cut by a gear-cutting grammar rather than by hand: keys (generators) are milled from primitive tooth profiles (DSL terminals) in increasing tooth-count (cost), identical keys are melted down to the shortest blank (behavior-vector dedup), and a fresh lock (held-out M) decides whether the rack is a master key or merely a fitted set.  Currency = kills [count], formula size [bits], key description [bits], train/held-out gap [rate], kept separate.
LIMIT:       at 10^6 generated keys and one year of runtime, the rack remains finite against the infinite class of polynomial-time counters; an exact-on-its-universe M (M8: comp_decomp here, 328 valid formulas / 0 kills) defeats every key in the rack.  Finding a correct H on ALL polynomial-time M is `#P not subset FP` itself; no finite census can cross that limit.
```

---

## 1. VERBATIM BETWEEN-ROOM QUESTIONS (MUST SHAPE THIS ROOM)

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

**SHORT METHODOLOGY ADDENDUM (accepted corrections from external critique; no budget change, no widening, no proof claim):**
1. STRATIFY THE GROUND: include stratified formula families in both M-population evaluation and H generalization test — random 3-CNFs near the satisfiability threshold, TRIBES-like, planted-solution, read-twice, strict-majority `half`/`plus`/`minus` — and report per-formula (not only aggregate) kill rates. Equidistant/uniform sampling misses exponentially small adversarial fibers (ELCS/C1), so document that limitation.
2. Representative convention: keep ONE representative per observational-equivalence class (shortest by description bits), recording the choice and class size.
3. Exactness axis: per-formula binary exactness (`M(φ) == #SAT(φ)`), with count of exact formulas and max additive error reported separately.
4. Wording: any surviving H is "candidate generator SURVIVING the tested M-population", never "verified"; a negative result is scoped to "no generator of cost ≤ c in DSL X kills any M in the tested population", with no implication for `#P ⊄ FP`.
5. Frame the driver honestly: it is a census-completion + falsification tool; finding a correct H on all polynomial-time M is the lower-bound statement itself and cannot be established by finite search; failing to find one carries no information about `#P ⊄ FP`.
6. Add the equidistant-sampling / infinite-descent question to the barrier discussion if relevant: a halving/refinement descent over the formula space is already the Lambda-bond/coset-refinement family with exact walls (`LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*`, TRIBES_4 6<9, ELCS Ω(2^n/n) whp), and literal infinite descent has no foothold against a universally correct M.

---

## 2. FIXED BUDGET DECLARED BEFORE THE FIRST RUN ([A], HONORED)

Single source of truth: `BUDGET` at the top of `PvNP-Lean/scripts/pysearch_63.py`; mirrored in `pysearch_63_results.json["budget"]`.

| Parameter | Frozen value |
|---|---|
| Exact tolerance | **0** (binary exactness `M(φ) == #SAT(φ)` only; no re-widening) |
| Exhaustive ground | all non-tautological distinct-variable 3-CNF formulas on `n=3` (8-clause pool, all `2^8 = 256` formulas) and `n=4` (32-clause pool, all formulas with ≤ 6 clauses = `1,148,017` formulas) |
| Stratified bank cap | `n ≤ 8` variables, `≤ 24` clauses, 6 named families |
| M-population | `≤ 48` programs, polynomial-time counter DSL, max AST cost 3, `≤ 3,000` generated ASTs |
| M equivalence probe | 32 stratified formulas |
| Generator DSL | max AST cost 3, 8 primitive families, `≤ 1,200` generated ASTs |
| Probe set available to H | 12 formulas (`PROBE(0..11)`) |
| Wall-time cap | `240.0 s`, 4 workers (multiprocessing over independent generator batches) |
| Train / held-out | family-stratified deterministic split, target train fraction 0.6 |
| Refusal booking | any constructed `φ` with `n > 8` or `> 24` clauses, any child refusal, any `DIAG` target unrealizable in the declared `n=4, ≤6`-clause ground, or any `NEG` index error is booked as `REFUSAL`; **never** repaired by widening tolerance or caps |

**Closure condition ([D], declared per room):** the finite universe of this room is `U_63 = {(n, C) : n ≤ 8, |C| ≤ 24}` with non-tautological distinct-variable 3-clauses, plus the exhaustive sub-universe `n ≤ 4, |C| ≤ 6`. Every `#SAT` numeral in this paper is exact on `U_63` by big-int bitmask counting; no statement is made outside `U_63`. In particular, `M8: comp_decomp` is exact on all of `U_63`, not on arbitrary 3-CNFs (see §8, [D]).

**Refusal accounting (booked, tolerance unchanged):** of `936 × 48 = 44,928` (generator, M) evaluations, `30,251` were refused — `22,656` `formula_cap`, `7,542` `unrealizable_target_or_child`, `53` `construction_error` — leaving `14,677` exact evaluated pairs. No tolerance widening occurred.

**Pre-consumption code corrections (documented, not budget changes):** five implementation defects were found and fixed before any number in this paper was consumed: (i) `excl_masks` used the `2^n`-bit assignment mask as the free-variable mask, causing a `2^29`-step loop at `n=5` (fixed to `((1<<n)-1) & ~used`); (ii) `m_cost`/`m_ast_bits` indexed the operator field as a child; (iii) `select_m_population` used identity-based split membership; (iv) `marker_gadget` treated a clause tuple as a key bitmask; (v) `comp_decomp_count` omitted the factor `2^{#free variables}` for variables absent from all clauses (fixed, so `comp_decomp` is genuinely exact on `U_63`). An initial run hit the machine ceiling under defect (i) and was killed; no results from it were consumed. Final run: `3.33 s` of `240.0 s`, `wall_cap_fired = False`.

---

## 3. SINGLE QUESTION AND HONEST FRAME

**Typed problem.** Synthesize a Python-computable function `H(M)` — `M` = source/code of a candidate polynomial-time algorithm claiming to compute `#SAT` on 3-CNF formulas — outputting a 3-CNF `φ = H(M)` with `M(φ) ≠ #SAT(φ)`. This is the witness-function shape of `∀ M ∃ φ` (`#3SAT ∉ FP`, equivalently `#P ⊄ FP`).

**Frame (addendum 5).** This driver is a **census-completion + falsification tool**. Finding a correct `H` on all polynomial-time `M` *is* the lower-bound statement itself and cannot be established by finite search; failing to find one carries **no** information about `#P ⊄ FP`. Monty-Hall fractional coverage [B] is used as *search signal* (which generator kills which fraction of the tested M-population), never as a proof obligation. The four unbundled axes [C] (witness-finding success, formula-construction cost, generator description size, generalization gap) are reported separately and never summed.

---

## 4. DSLs, SYNTHESIS DRIVER, AND MEASURED RUNTIME

### 4.1 Exact bitmask ground engine
A canonical 3-clause over `n` variables is `((v1,s1),(v2,s2),(v3,s3))`, `v` distinct, `s=0` for `x_v`, `s=1` for `¬x_v`. Assignment `a ∈ {0,…,2^n−1}` falsifies the clause iff `((a>>v) & 1) == s` for all three literals. `excl[c]` is the `2^n`-bit mask of assignments falsifying clause `c` (`2^{n−3}` bits set); for formula `C`, `sat(C) = FULL_n & ~(∨_{c∈C} excl[c])` and `#SAT(C) = sat(C).bit_count()`. The exhaustive ground is cached once in compact arrays (`uint32` key, `uint8` count, `uint8` clause count) and workers load a single serialized state.

### 4.2 Counter DSL for `M` (compositional polynomial time)
Feature leaves (13 primitives, each a polynomial-time routine with declared caps): `two_pow_n`, `m`, `lits`, `vars`, `max_cover`, `ie1` (first-order inclusion–exclusion `2^n − Σ|e_c|`), `ie2` (second-order), `indep` (`round((7/8)^m 2^n)`), `exact_small` (exact for `n ≤ 4`, else `ie1`: a fixed finite-table program), `comp_decomp` (exact component factorization, component cap 8 vars), `dpll_cap` (exact DPLL branching, node cap 64, partial count on truncation), `lookup_nm` (small `(n,m)` lookup table built from the `n ≤ 4` ground), `hash_mod` (deterministic hash mod `2^n+1`). Arithmetic combinators: `ADD`, `SUB`, `MUL`, `MAX`, `MIN`, `CLAMP`, `HALF`. AST cost = node count; description bits = `4·#leaves + 3·#ops`. Bottom-up enumeration by increasing cost with observational-equivalence dedup on 32 probe formulas.

### 4.3 Generator DSL for `H` (formula-construction primitives)
Terminals (cost 1): `SEED(family)` for 6 stratified families; `PROBE(i)`, `i ∈ 0..11` (outputs the `i`-th probe formula; H may also read `M(PROBE(i))`). Cost-2 terminals: `DIAG(i, δ)` (constructs a 3-CNF with exactly `M(P_i)+δ` models from the declared `n=4, ≤6`-clause ground — the `CountDelayedDiagonal` shape; refusal when unrealizable); `CARDMARK(t)` (3-variable cardinality marker with `t ∈ {0,1,2,4,7,8}` models). Combinators: `CLSEL` (clause selection by index mod), `NEG` (polarity flip at a variable), `HASHLIFT` (deterministic variable permutation), `PAD` (free-variable or count-preserving zero pad), `SELF_PRODUCT`, `DISJOINT_UNION`, `CARD_GATE` (conjoin cardinality marker on fresh vars). Cost = AST node count; description bits = `4 + 3 + child bits` (+ operator arg bits). Bottom-up enumeration by increasing cost up to cost 3 and 1,200 ASTs; dedup by **train kill bitmask**, representative = shortest description bits (tie: lexicographic AST), class size recorded.

### 4.4 Driver pseudocode
```
BUDGET <- frozen (tolerance=0, n<=4 exhaustive, n<=8/24 clauses, |M|<=48,
                  cost<=3, <=1200 H ASTs, 240s, 4 workers)   # [A]
GROUND <- cache_exact_sat_bitmask(all n=3, n=4 <=6-clause formulas)
BANK   <- stratified_families(threshold, TRIBES-like, planted, read-twice,
                              half/plus/minus, exhaustive)   # addendum 1
M_ASTs <- bottom_up(counter_DSL, cost<=3)
M_REPS <- dedup_by_behavior(M_ASTs, probe32, keep=shortest_desc_bits)  # addendum 2
M_POP  <- family_stratified_select(M_REPS, cap=48)
TRAIN, HELDOUT <- whole_family_hash_split(M_POP)     # no per-M fitting
H_ASTs <- bottom_up(generator_DSL, cost<=3, cap=1200)
for batch in parallel_over_workers(H_ASTs):          # mp.Pool(4), wall cap
    for H_ast, M in batch:
        phi <- apply_generator(H_ast, M.probe_answers)
        if phi violates caps or target unrealizable: REFUSE (no widening)
        exact <- bitmask_sat(phi)
        kill  <- (M.eval(phi) != exact)               # tolerance = 0
        record per-formula binary exactness, additive error, formula bits
H_REPS <- dedup_by_train_kill_bitmask(H_ASTs, keep=shortest_desc_bits)
PARETO <- nondominated(H_REPS; train_kill_rate UP, formula_bits DOWN, H_bits DOWN)
for H_rep in PARETO:
    heldout_kill_rate; memorization := train_kill>0 and heldout_kill==0
    report exact surviving M and phi for every held-out failure
```

### 4.5 Measured runtime (final run)
`ground = 1.33 s` (cached once), `M synthesis + population = 0.01 s`, `generator evaluation (4 workers) = 1.40 s`, **total `3.33 s`** against `240.0 s` cap, `wall_cap_fired = False`. `1,053` M ASTs → `442` equivalence classes → `48` selected; `936` generator ASTs → `91` train-behavior classes; `159` distinct constructed formulas.

---

## 5. EXACT GROUND TABLES

### 5.1 Exhaustive `#SAT` ground (cached once)
`n=3`, 8-clause pool, 256 formulas: `{0:1, 1:8, 2:28, 3:56, 4:70, 5:56, 6:28, 7:8, 8:1}`.

`n=4`, 32-clause pool, all `1,148,017` formulas with `≤6` clauses: `{4:11648, 5:100608, 6:302304, 7:387104, 8:241968, 9:81568, 10:19248, 11:3664, 12:776, 13:96, 14:32, 16:1}`. Every 3-clause over 4 variables excludes exactly 2 of 16 assignments, so excluded sets are unions of even-size sets; counts `0,1,2,3,15` are absent, reproducing room 47 C2's `k=15` unrealizability (`F4`) inside our own ground.

### 5.2 Stratified formula bank (93 formulas; addendum 1)
| Family | # formulas | Exact `#SAT` range / values |
|---|---|---|
| `exhaustive_small` (n=3,4) | 45 | 0,1,2,3,4,5,6,7,8,16 |
| `random_threshold` (n=5,6,7; `m≈4.267n`) | 15 | 0,1,2,3,4 |
| `tribes_like` (1–2 blocks of 3) | 2 | 4, 16 |
| `planted_solution` (n=5,6,7) | 15 | 1,2,3,4,5,6 |
| `read_twice` (n=6,8; variable degree ≤2) | 10 | 34,36,38,39,125,131,135,136 |
| `strict_majority_hpm` (`minus`/`half`/`plus`, n=4,5) | 6 | 7,8,9,15,16,17 |

### 5.3 M-population and representative convention (addendum 2)
Convention: **one representative per observational-equivalence class, shortest by description bits** (tie: lexicographic AST); class size recorded. M equivalence = 32-probe output vector; `1,053` ASTs → `442` classes (largest class size 36, e.g. `M22: two_pow_n`). Selected `48` M's: `34` train, `14` held-out. Whole held-out primary families (never fitted): `union_bound` (5 M's), `trunc_table` (5), `component_split` (4). Train families: `incl_excl2`, `syntax`, `small_lookup`, `dpll_branch`, `incl_excl1`, `indep_product`, `hash_table` (5 M's each).

H equivalence = 34-bit train kill vector; `936` ASTs → `91` classes; representative = shortest H description bits; **largest class = 473** (the degenerate all-refusal zero-kill class, whose shortest representative is `NEG(CARDMARK(8),0,0)` at 14 bits).

### 5.4 Exactness axis (addendum 3; tolerance 0)
Across `14,677` exact (generator, M, formula) pairs: **`1,352` exact** (`9.2117%`), **`13,325` non-exact**, **max additive error `1396`**. On the 33-formula stratified eval bank, per-M exact-formula counts: `M8: comp_decomp = 33/33`; `M1: ie2 = 19/33`; `M3: lookup_nm = 11/33`; `M5: exact_small = 11/33`; `M7: indep = 10/33`; `M44: ADD(dpll_cap,exact_small) = 9/33`; `M6: ie1 = 8/33`; `M4: dpll_cap = 6/33`; 19 of 48 M's are exact on 0 of 33 formulas. Binary exactness and additive error are reported separately, never averaged.

### 5.5 Per-formula kill rates (addendum 1; constant-H view over all 48 M's)
Per-formula kill = number of M's with `M(φ) ≠ #SAT(φ)` at tolerance 0, out of 48. Full 33-row table in `pysearch_63_results.json["per_formula_eval_bank_kill_rates"]`; selected rows:

| fid | family | n | m | exact `#SAT` | kills / 48 | kill rate | max abs error |
|---|---|---|---|---|---|---|---|
| 0 | exhaustive_small | 3 | 0 | 8 | 36 | 0.7500 | 8 |
| 44 | exhaustive_small | 4 | 6 | 4 | 43 | 0.8958 | 26 |
| 45 | random_threshold | 5 | 21 | 1 | 46 | 0.9583 | 105 |
| 46–50 | random_threshold | 5,6 | 21,26 | 0 | 39 | 0.8125 | 104–344 |
| 60 | tribes_like | 3 | 4 | 4 | 41 | 0.8542 | 13 |
| 61 | tribes_like | 6 | 8 | 16 | 45 | 0.9375 | 104 |
| 62 | planted_solution | 5 | 21 | 3 | **47** | **0.9792** | 107 |
| 66 | planted_solution | 5 | 21 | 3 | **47** | **0.9792** | 107 |
| 67 | planted_solution | 6 | 26 | 3 | **47** | **0.9792** | 403 |
| 77–82 | read_twice | 6,8 | 4 | 34–136 | 44–47 | 0.9167–0.9792 | 82–344 |
| 87–89 | strict_majority_hpm | 4 | 4–6 | 7,8,9 | 41–42 | 0.8542–0.8750 | 21–25 |
| 90–92 | strict_majority_hpm | 5 | 5–8 | 15,16,17 | 45–46 | 0.9375–0.9583 | 43–45 |

Across the `159` distinct constructed formulas (`constructed_formula_kill_table` in the JSON), per-formula kill rates over actual (generator, M) hits reach `1.0` on `10+` small `n=4` formulas with `1–3` clauses (e.g. exact count 13 at clauses `[0,8]`, 29/29 kills; exact count 14 at clause `[4]`, 6/6 kills); those small formulas never kill `M8`.

### 5.6 Train / held-out kill rates, Pareto front, and unbundled [C]
Formula description bits convention (declared): `3 + m·(2 + 3·(1 + ⌈log2 n⌉))` bits (3 bits for `n`, 2-bit clause tag, 3 literals × (1 sign + `⌈log2 n⌉` var bits)). Construction actions = generator AST node cost (1–3). Generalization gap = train kill rate − held-out kill rate.

| Generator `H` (representative) | H bits | actions | formula `(n,m)` | formula bits | train kills /34 | held-out kills /14 | held-out rate | gap | refusals | behavior class size |
|---|---|---|---|---|---|---|---|---|---|---|
| `PROBE(6)` | 7 | 1 | (5,21) | 297 | **34** | **13** | **0.9286** | +0.0714 | 0 | 78 |
| `PROBE(8)` | 7 | 1 | (6,4) | 59 | 33 | 13 | 0.9286 | +0.0420 | 0 | 35 |
| `PROBE(1)` | 7 | 1 | (4,6) | 69 | 31 | 12 | 0.8571 | +0.0546 | 0 | 29 |
| `SELFPROD(CARDMARK(7),)` | 11 | 3 | (6,2) | 31 | 31 | **13** | **0.9286** | **−0.0168** | 0 | 1 |
| `CARDMARK(7)` | 7 | 2 | (3,1) | 14 | 29 | 10 | 0.7143 | +0.1387 | 0 | 8 |
| `SELFPROD(CARDMARK(8),)` | 11 | 3 | (6,0) | 3 | 26 | 11 | 0.7857 | −0.0210 | 0 | 10 |
| `PROBE(0)` | 7 | 1 | (3,0) | 3 | 25 | 11 | 0.7857 | −0.0504 | 0 | 6 |
| `NEG(CARDMARK(8),0,0)` | 14 | 3 | — (all refused) | n/a | 0 | 0 | 0.0000 | 0.0000 | 48 | 473 |

**Unbundled [C] four-axis report.** (a) *Witness-finding success*: best train 34/34 (`1.0000`), best held-out 13/14 (`0.9286`), **universal kill over the 48 M's = 0**; (b) *formula-construction cost*: 1–3 construction actions, `n ∈ {3,4,5,6}`, `m ∈ {0,…,21}`, `3–297` formula bits; (c) *generator description size*: `7–14` bits on the Pareto front (`7–18` bits among top held-out generators); (d) *generalization gap*: train−held-out `∈ [−0.1218, +0.1387]` over all 91 behavior classes; **memorized generators (train kills > 0, held-out kills = 0) = 0**. `DIAG(i, ±1)` (room-47 diagonal shape): 24 ASTs, `838` refusals, `273` total kills, `69` held-out kills, best `DIAG(4,-1)` with `6` held-out kills / `28` refusals — no `DIAG` AST reaches the Pareto front.

### 5.7 Exact held-out failing witnesses (every failure of the top 8 Pareto generators)
For each Pareto generator, the complete list of held-out M's that **survived** (exact additive error 0 in every listed case):

| Generator | train | held-out | exact surviving held-out M (mid, source, additive error) |
|---|---|---|---|
| `PROBE(6)` | 34/34 | 13/14 | `M8: comp_decomp` (error 0); formula `n=5`, 21 clauses `[2,5,14,17,18,20,21,40,42,45,46,50,51,52,54,62,67,70,72,77,78]`, exact 3, `M8` output 3 |
| `PROBE(8)` | 33/34 | 13/14 | `M8: comp_decomp` (0) |
| `PROBE(1)` | 31/34 | 12/14 | `M5: exact_small` (0), `M8: comp_decomp` (0) |
| `SELFPROD(CARDMARK(7),)` | 31/34 | 13/14 | `M8: comp_decomp` (0) |
| `CARDMARK(7)` | 29/34 | 10/14 | `M0: max_cover` (0), `M5: exact_small` (0), `M8: comp_decomp` (0), `M45: ADD(exact_small,hash_mod)` (0) |
| `SELFPROD(CARDMARK(8),)` | 26/34 | 11/14 | `M0: max_cover` (0), `M5: exact_small` (0), `M8: comp_decomp` (0) |
| `PROBE(0)` | 25/34 | 11/14 | `M0: max_cover` (0), `M5: exact_small` (0), `M8: comp_decomp` (0) |
| `NEG(CARDMARK(8),0,0)` | 0/34 | 0/14 | all 14 held-out M's (all 48 refused; see F5) |

**Structural attribution.** `family_kill_attribution`: every one of the 10 M primary families has `killed_by_at_least_one_gen / n_M = 1.0` **except** that no generator kills `M8: comp_decomp` (the single strongest M in `component_split`, exact on all 33 eval-bank formulas and on all 328 valid formulas produced by the 936 generators). All 48 M's are killed by *some* generator in the population, but **no single generator kills all 48**.

---

## 6. STRUCTURAL PROPERTY EXPLOITED — PLAIN-MATH STATEMENT

**Candidate generator SURVIVING the tested M-population (never "verified"):** `PROBE(6)`, `PROBE(8)`, `SELFPROD(CARDMARK(7),)` each kill 34/34 train and 13/14 held-out M's, with `M8: comp_decomp` the sole universal survivor. These are generators exploiting **finite-truncation / feature-blindness** of the tested counters:

> **Plain-math statement (finite-universe, scoped).** Let `U_63` be the 3-CNF universe `n ≤ 8`, `|C| ≤ 24`. Let `M` be a polynomial-time counting program whose output depends only on a feature tuple `f(φ)` that is not a complete invariant of `#SAT` on `U_63` — e.g. a truncation at `n ≤ 4`, a bounded inclusion–exclusion order, an independent-clause product, a bounded DPLL node budget, a `(n,m)` lookup table, or a syntax-only bound. Then there exists `φ ∈ U_63` with `M(φ) ≠ #SAT(φ)`, and a constant generator `H(M) = φ` finds it without reading `M` at all. Conversely, the *exact-component-factorization* counter `M8(φ) = ∏_i #SAT(φ|_{V_i}) · 2^{|V \setminus ∪ V_i|}` (where `V_i` are the connected components of the variable-incidence graph of `φ`, each of size ≤ 8 in `U_63`) satisfies `M8(φ) = #SAT(φ)` for every `φ ∈ U_63`, hence **no** generator producing only formulas in `U_63` can kill it.

**Named syntactic-feature caveat.** Every surviving generator exploits a syntactic or resource-bound feature of the *tested* M's (bounded table, bounded DPLL, feature projection), a feature that **any correct counter can avoid** by computing exact component-wise counts (as `M8` does on `U_63`). Therefore **no structural property in this room is promoted to an obstruction for arbitrary polynomial-time `M`**. `PROBE(6)` is a *constant* H: it does not even inspect `M`; its 34/34 + 13/14 kill rate measures the weakness of the 47 non-exact tested M's, not hardness of `#3SAT`.

**Named absence (BOOKED, scoped to this budget).** `NoUniversalKillerInDSL63Cost3`: no generator of cost ≤ 3 in generator DSL `X_63` (8 primitive families, 1,200 ASTs) kills any M in the tested 48-M population; specifically `M8: comp_decomp` survives all 936 ASTs with `0` kills over `328` valid formulas and `608` booked refusals. This has **no implication for `#P ⊄ FP`** (addendum 4–5).

---

## 7. BARRIER AUDIT ([D] + ADDENDUM 6)

1. **Relativization.** BGS 1975 / PSPACE-oracle collapse (`#P^A ⊆ FP^A`, counting queries simulable in `P^A`): any `H` proof that relativizes cannot establish `#3SAT ∉ FP`. Our synthesis is a finite census over *explicit* small counters, so it says nothing about oracle-relative worlds; `M8`'s finite-universe exactness is the finite shadow of that limitation.
2. **Natural proofs (Razborov–Rudich).** A constructive large useful property against `P/poly` is blocked under subexponentially strong PRFs/one-way functions; the "kill fraction" of a generator over our 48 M's is a *finite empirical large-useful property* restricted to a 442-class DSL population, and is neither large in `2^{|M|}` nor useful against `P/poly`. Room 47 C3's `F6`/`F7` already refuted the finite `minDNF` survival at scale.
3. **Algebrization (Aaronson–Wigderson).** Inclusion–exclusion and independence-product primitives (`ie1`, `ie2`, `indep`) are low-degree algebraic approximations; they fail here at finite `n` and any algebraic extension that both relativizes and algebraizes cannot separate.
4. **Prior refutation `CountDelayedDiagonal` (room 47 C2).** Reproduced exactly: on `t=4`, 32-clause pool, `1,149,017` union masks with `≤6` clauses enumerated, `k=15` is **unrealizable** (count histogram omits 15; room 47's full 43,146 union masks gave the same `k=15` failure and `39/42` defeated with exact count). In our run, `DIAG(i, +1)` targets landing on 15 are refused, and all 24 `DIAG` ASTs suffer `838` refusals with best held-out `6/14`, below the Pareto front. The diagonal move requiring the exact count it is meant to refute (room 47 `F5`) survives unchanged as a barrier to `H`.
5. **Unclosed-universe / compound-of-∞ ([D]).** The room's universe `U_63` is closed by fiat (`n ≤ 8`, `≤24` clauses) and `M8` is exact on that closed universe. Removing closure immediately breaks `M8` (component cap 8, finite table `exact_small` cap `n ≤ 4`, DPLL node cap 64): `M8` is only a polynomial-time algorithm for bounded-`n` inputs, not a candidate for all polynomial-time `M` on unbounded 3-CNFs. Consequently no conclusion about `∀ M` follows.
6. **Equidistant-sampling / infinite-descent (addendum 6).** Uniform/equidistant sampling over `U_63` (and over M ASTs) misses exponentially small adversarial fibers (ELCS/C1): our 93-formula bank cannot see a fiber of density `2^{-Ω(n)}`, so the reported kill rates are lower bounds on *coverage of the sampled families*, not on the whole formula space. A halving/refinement descent over the formula space is already the **Lambda-bond / coset-refinement family** with exact walls `LB_min ≤ τ_fiber ≤ τ_pair ≤ Λ*` (TRIBUTES_4 `6 < 9`, ELCS `Ω(2^n/n)` whp); it is a *search* geometry, not a proof of `#P ⊄ FP`. Literal infinite descent has no foothold against a universally correct `M`: if `M` is exact on every formula, no refinement step can produce a differing count, so descent cannot manufacture a witness.

---

## 8. FIVE-FAILURES AUDIT

| # | Named failure | Exact receipt in this room | Disposition |
|---|---|---|---|
| F1 | **Finite-universe exact M defeats the whole rack** | `M8: comp_decomp`, held-out `component_split`, 4 bits, equivalence class size 28; exact on `33/33` eval-bank formulas; `0` kills over `328` valid formulas and `608` refusals across all `936` generators; max held-out kill `13/14` | BOOKED `NoUniversalKillerInDSL63Cost3` (scoped negative; no implication for `#P ⊄ FP`) |
| F2 | **Diagonal target unrealizable (room 47 C2 echo)** | `n=4` ground histogram omits count `15`; `DIAG` shape: `24` ASTs, `838` refusals, best `DIAG(4,-1)` `6` held-out kills / `28` refusals; `0` DIAG ASTs on Pareto front | REFUTED as universal witness method at cost ≤ 3; refusal booked, tolerance 0 held |
| F3 | **Formula-cap and child-refusal explosion** | `22,656` `formula_cap` + `7,542` `unrealizable_target_or_child` refusals of `44,928` evaluations (`67.33%` refused) | Budget honored [A]; no widening; reported as construction-cost failure |
| F4 | **Syntactic-only / hash-lift invariance leakage** | `M9: hash_mod` exact on `2/33`, `M0: max_cover` exact on `1/33`, killed by `CARDMARK(7)` and `PROBE(0)`; `HASHLIFT` generators appear nowhere on the Pareto front (variable permutation changes nothing for these syntax-only M's) | Named syntactic exploit, NOT promoted to an obstruction |
| F5 | **Degenerate empty-clause `NEG` class** | `NEG(CARDMARK(8),0,0)`: `48/48` refusals (`construction_error` on 0-clause index), 0 kills, largest H behavior class (`473` of `936` ASTs) | Representative convention [addendum 2] keeps this single 14-bit rep; recorded as an all-refusal class, not a kill |

---

## 9. FULL BETWEEN-LOOP AGGREGATE

| Quantity | Exact value |
|---|---|
| Exhaustive ground formulas (`n=3` / `n=4, ≤6` clauses) | `256` / `1,148,017` |
| Stratified bank formulas / families / probe set | `93` / `6` / `12` |
| M DSL ASTs generated → equivalence classes → selected | `1,053` → `442` → `48` (`34` train, `14` held-out) |
| M description bits range (selected reps) | `4–11` bits; class sizes `1–36` |
| Eval-bank size for per-formula exactness | `33` formulas |
| Generator DSL ASTs generated → behavior classes | `936` → `91` (largest class `473`) |
| Generator description bits range (Pareto) | `7–14` bits (`7–18` among top held-out) |
| Construction actions (Pareto) | `1–3` AST nodes; `n ∈ {3,4,5,6}`, `m ∈ {0,…,21}`, `3–297` formula bits |
| (generator, M) evaluations: valid / refused | `14,677` / `30,251` of `44,928` |
| Exact generator–M formula pairs | `1,352 / 14,677 = 0.092117`; max abs error `1396` |
| Best train kill rate | `34/34 = 1.0000` (`PROBE(6)`) |
| Best held-out kill rate | `13/14 = 0.9286` (`PROBE(6)`, `PROBE(8)`, `PROBE(2)`, `SELFPROD(CARDMARK(7),)`, …) |
| Memorized generators (train > 0, held-out = 0) | `0` |
| Universal killers over the 48 tested M's | `0` (`M8: comp_decomp` survives all `936`) |
| Pareto front size | `8` (including 1 all-refusal class) |
| Distinct constructed formulas | `159` |
| Wall time / cap / workers | `3.33 s` / `240.0 s` / `4` (`wall_cap_fired = False`) |
| `.lean` edits / Lean builds / kernel receipts | `0 / 0 / 0` |

---

## 10. NO-RECEIPT / NO-CLAIM STATEMENT

NO kernel receipt, NO Lean certificate, NO P=NP claim, NO P≠NP claim, NO `#P ⊄ FP` claim is produced by this room. This room banks only exact finite tables over `U_63` and the scoped negative `NoUniversalKillerInDSL63Cost3`: no generator of cost ≤ 3 in DSL `X_63` kills any M in the tested 48-M population (`M8: comp_decomp` survives all 936 ASTs, 0/328 valid kills). A generator surviving the tested M-population is a *candidate generator SURVIVING the tested M-population*, never "verified". The driver is a census-completion + falsification tool; finding a correct `H` on all polynomial-time `M` is the lower-bound statement itself and cannot be established by finite search, and failing to find one carries no information about `#P ⊄ FP`. Circle.
