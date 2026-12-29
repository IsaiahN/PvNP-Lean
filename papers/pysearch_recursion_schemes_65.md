# WATSON / PYTHON GENERATIVE ROOM 65: RECURSION SCHEMES, NOT FLAT FUNCTIONS (records-only)

MODE: grounded. Records-only room: **0 `.lean` edits**, no Lean build launched, no kernel receipt produced, no existing paper or script modified. Disjoint deliverables: this file, `scripts/pysearch_65.py`, and `scripts/pysearch_65_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim, no P ≠ NP claim, no `sorry`, no axiom smuggling. User's hint applied literally: *"everything is recursive on every level. that might help with this generative task"* — the synthesized object is a **recursion scheme** `S = (Decompose, Merge, Base)` with an input-representation shift, not a flat `F(φ, D)`.

```
DECIDES:     if a generative composition over the recursion-scheme DSL yields
             schemes whose structural unfolding computes exact #SAT on the
             stratified ground n <= 8, state the three schemes SURVIVING
             n <= 8 in plain math, their four separate prices, and their
             shadow-test class; if every surviving scheme is relativizing
             (or exponential in truth-table/branch actions) and every
             non-surviving train-exact scheme has an exact first failing n
             and a concrete falsifying formula, book NAMED ABSENCE of a
             polynomial-unfolding, non-relativizing recursion scheme in
             closure(Gamma_65). Verdict: 3 schemes SURVIVING n <= 8
             (1536/1536 exact ground + 402/402 stratified hold-out each),
             ALL relativizing or OUT-OF-REACH in action price; 29 train-exact
             representatives REFUTED with exact failing terms; CROSSES = 0.
             On the user's input-shift hypothesis: shifting inputs collapses
             the unfolding on individual stratified families (SH_THRESH_K
             11574 -> 5815 nodes at 6277 D-actions; quotient+orbit DAG
             TRIBES_LIKE constant 368 nodes across n=6,7,8) but NO shift in
             the DSL collapses all families uniformly; first uniform death
             n=6 on MAJORITY_MINUS (exact 31, value 32, additive error 1).
HOURS:       one records-only derivation + one exact Python synthesis pass
             (96.424 s wall clock under a fixed 300 s cap; 600 composed
             schemes, 142 behavior-vector classes, 32 train-exact
             representatives, 1938 ground formulas x 3 survivors, 0 identity
             failures on 10 decompose primitives x 100 random formulas at
             n in {3,4,5,6}, 4/4 Theorem 58.2 iff cells reproducing the
             banked 8,569 and 611,180,252 D_FIRST diff-count pairs, 5 exact
             half/plus trace-collision rows). 0 Lean compiles, 0 receipts.
PRIOR CASE:  HEAD 5ba21eb6 (room 61, NO-MATCH-OpenGoatAlgorithmFamilies61);
             room 46 B3 self-reducibility 2^(n+1)-2 SAT calls, room 47 C1
             minimax depth 8 = 2^3 at n=3; rooms 48-52 Lambda-bond
             coset refinement (involution pi_h(x)=x+h, LB1, four-stage chain
             LB_min <= tau_fiber <= tau_pair <= Lambda*, TRIBES_m 2^(m+1)-1,
             TRIBES_4 6 < 9); Rec_LinearSyntax / Rec_JuntaBounded /
             Rec_Tribes; papers/watson_tier3_recursive.md (flat scalar
             collapse, null round trip, inert product-breaking, sqrt(s) cap,
             "recursion carries a per-level object"); P = NP => PH = P vs
             CH not known to collapse (missing step P = NP => PP = P);
             room 57 Q1-Q8 collision laws, room 58 Lemma 58.1 / Theorem 58.2,
             room 62 pysearch_62 (flat functional F(phi,D)), room 63
             pysearch_63 (hard instance generator H(M)), room 64 symmetry
             mapping; folklore oracle P^A = NP^A, PP^A != P^A; Beigel 1994
             P^{NP} not subset PP; kernel Lemma 17.7 PP = P <=> #P = FP.
ANALOGUE:    a cook who does not weigh the whole pot but has a fixed recipe
             for splitting it, a rule for combining the parts, and a small
             set of pots whose weight is known by heart (actors: Decompose /
             Merge / Base / InputShift / decision-only D / exact #SAT ground;
             currency: unfolding nodes [actions], scheme description [bits],
             additive error [count], minimal sufficient state statistic
             [bits] — four separate currencies, never summed; anchor: exact
             integer #SAT by brute-force big-int bitmask over 2^n
             assignments, which never updates on what any scheme predicts).
             Shifting what is handed to the cook (a partial recipe card, a
             threshold, a timer reading, a taste-trace) can make one pot
             cheaper without making every pot cheap; a pure re-labelling of
             the ingredients cannot add information the pantry did not have.
LIMIT:       closure(Gamma_65) is declared as a formal condition per room
             ([D]): the least set containing the declared DSL primitives,
             closed under composition under the fixed caps, evaluated on the
             fixed ground with a decision-only SAT oracle and exact
             brute-force #SAT validation. Outside it the universe is
             unclosed and a compound of infinity: no claim. SURVIVING
             n <= 8 is a finite-ground search outcome, never verification;
             at 10^6 instances / one year of runtime, the 3 survivors do not
             stay flat in description size or action price, and the shadow
             test excludes every relativizing scheme as a route to
             P = NP => PP = P. No P=NP and no P!=NP claim of any kind.
```

---

## 0. Before-room declarations: verbatim [A]–[D], anchor currency, closure

Between-room questions from the user, **quoted verbatim** and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

**Anchor currency.** Exact finite ground (`#SAT` by brute-force big-int bitmask over `2^n` assignments) plus opened theorem statements (folklore oracle, Beigel 1994, Theorem 58.2, Lemma 17.7). **Never a filter as a verdict**: `q1 = 8n+32`, `q2 = 2n+8`, stratified sampling, and behavior-vector dedup are search/budget instruments only (Fig 9 :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict."; Fig 2 :29-30 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks.").

**Closure as a formal condition ([D]).** `closure(Gamma_65)` = least set containing the 10 `Decompose`, 6 `Merge`, 6 `Base`, 11 `InputShift` primitives and `TREE`/`DAG` memoization, closed under composition under `B3_scheme_caps`, evaluated on `B1_exact_ground ∪ B2_stratified_holdout` with a decision-only SAT oracle `D` and exact brute-force validation. No statement is made about arbitrary polynomial-size circuits, arbitrary decider codes, or any unclosed universe.

**Unbundling per [C].** The compound residue "why no scheme crosses" is **two independent named errors**, not one: (i) **UNFOLDING-PRICE**: every exact general scheme synthesized in the DSL has an unfolding that is exponential in the worst case (truth-table enumeration, or branch-and-bound over satisfying partial assignments), priced as `NODE_CAP` / `q2` violations; (ii) **RELATIVIZATION**: every scheme in the DSL is a relativizing computation from `φ` and `D`-answers (pure syntax re-encoding, threshold pruning, or witness/trace under `P^A = NP^A`), REFUTED by S1+S2 as a route to `P = NP ⇒ PP = P`. Clearing (i) by changing the action bar would leave (ii) standing, and clearing (ii) by importing a non-relativizing atom would leave (i) standing. The two moves are handled separately below (§6 and §7); no tolerance is re-widened.

### [A] Fixed budget, declared BEFORE the first run (never widened)

`BUDGET` is hard-coded at the head of `scripts/pysearch_65.py` and emitted verbatim into `scripts/pysearch_65_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 exact ground | `n ∈ {3,4,5,6,7,8}`; lex-first 8 3-clauses + suffix-monotone universe; `2^8 = 256` subsets per n; exhaustive over the declared window | **1536** formulas, exact brute-force `#SAT` |
| B2 stratified hold-out | `n ∈ {3,...,8}`; 7 families (`RAND_THRESHOLD`, `TRIBES_LIKE`, `PLANTED`, `READ_TWICE`, `MAJORITY_HALF/PLUS/MINUS`); 16 per random family per n, 2 per structured family per n; SplitMix64 seed `65020261229` | **402** formulas, exact brute-force `#SAT`; **1938** total |
| B3 scheme caps | pipeline length ≤ 3; `max_candidates_composed = 600`; train node cap **32**/formula; hold-out node cap **128**/formula; depth ≤ 24; `max_behavior_classes = 400` | 600 composed, **142** behavior classes, **32** train-exact representatives |
| B4 action bars | `q1 = 8n+32`, `q2 = 2n+8` [actions] | diagnostics only; first `q2` violation at `n=5` (`24 > 18`) for the D-pruning survivor |
| B5 wall-time cap | **300 s**, hard abort `BUDGET_ABORTED` | **96.424 s**, `status = OK`, `budget_aborted = false` |
| B6 exactness tolerance | **0** additive error allowed; per-formula integer equality `S(φ) = #SAT(φ)` | held; 0 tolerance widening, 0 acceptance-by-filter |
| B7 four separate prices | (a) unfolding nodes / decision actions [actions], (b) description [bits], (c) additive error [count], (d) state statistic [bits] | all four reported separately in `all_rows`, `pareto_front`, `input_shifts`, `tree_vs_dag` |
| B8 refusals booked before run | R1–R9 (no finite-ground promotion; relativizing REFUTED; Theorem 58.2 bound; `BASE_FULL_TT`/`SH_TT` = room 57 Q8 / room 58 D_FULL rename; `q1/q2` not a polynomial law; four currencies; no widening; no P vs NP claim; sampling = search only) | all enforced |

**Code-defect disclosures at identical budget ([A]).** Before the first results JSON was emitted, four script defects were corrected at **identical budget, ground, caps, bars, and tolerance**: (1) literal polarity in clause rewriting under fixed assignments (`s=1` is satisfied at `x=0`, `s=0` at `x=1`); (2) normalized state extended from 4-tuple `(mask,z,o,card)` to 5-tuple `(mask,z,o,dead,card)` so variables eliminated by quotient/identification carry no spurious factor of `2`; (3) empty (unsatisfiable) clause detection with an explicit `unsat_state` sentinel (`z = o = 2^n−1`), so `BASE_EMPTY` cannot return `1` on contradiction; (4) clause universe widened within the fixed n to include width-4 clauses needed by `GF2_TRANSVEC` (no `n`, cap, bar, or tolerance changed). A soundness unit test over all 10 `Decompose` primitives × 100 random 3-CNFs at each `n ∈ {3,4,5,6}` returned **0 identity failures** (sum/difference/product of child counts equals parent count in every non-`none` cell).

### [B] Monty-Hall fractional coverage

The 256-formula exact windows, the 402 stratified hold-out formulas, the 142 behavior-vector classes, and the 600-candidate deterministic stratified sample are search instruments that locate discriminating instances; they are **not** proof obligations and never hand a verdict (Fig 9 :60). All verdicts below are discharged by exact integer arithmetic on every formula in the fixed ground, exact failing-term witnesses, or verbatim published theorem statements.

---

## 1. Domain census (before any figure line)

**Residual R, in effect terms.** Room 62 synthesized flat `F(φ, D)`; its residual was that no flat functional of `φ` and `poly(n)` decision answers computes exact `#SAT` inside the declared closure. The user's hint changes the *object*, not the anchor: synthesize `S = (Decompose, Merge, Base)` whose fixed point computes `#SAT(φ) = Merge(φ, {#SAT(ψ) : ψ ∈ Decompose(φ)})` with `≤ poly(n)` decision queries per level and a total unfolding of `≤ poly(n)` nodes. Effect: the per-level object (Fig 12 :107-109, room `watson_tier3_recursive.md`) must now carry enough state for the recursion to close.

- **R by arity · symmetry · scale (Fig 9 :22, :27-28):** arity = 3 (`Decompose`, `Merge`, `Base`) + 1 shift axis; symmetry = variable-permutation and GF(2) coset symmetry; scale = level / unfolding / family.
- **One line per domain (actors / currency / anchor):**
  1. *Recursion algebra:* actors = `Decompose`/`Merge`/`Base`/`InputShift`; currency = unfolding nodes [actions] + description [bits] + state statistic [bits]; anchor = exact `#SAT` ground.
  2. *Decision-query / barrier domain:* actors = `P^A, NP^A, PP^A, P^{NP^A}`; currency = oracle queries + trace actions; anchor = folklore oracle + Beigel 1994 + Theorem 58.2.
  3. *Input-representation domain:* actors = `(φ, σ)` states; currency = statistic bits + shared-state hits; anchor = exact `#SAT` invariance under pure re-encoding.
  4. *The agent's record:* actors = driver, budget, JSON ledger; currency = composed schemes / behavior classes; anchor = fixed `BUDGET` emitted verbatim.
- **Partition or union (Fig 9 :54-58):** the shift axis is a **union** with the base recursion, not a partition — pure re-encoding shifts and information-bearing shifts overlap and are unbundled in §6–§7 per [C].
- **Dependency order (Fig 3 :20-21):** ground construction → DSL primitives → generic interpreter → generative enumeration → behavior dedup → exact/hold-out tables → Pareto / tree-vs-DAG / shifts → shadow test → verdict. A reading taken below a broken interpreter is a reading of nothing (Fig 3 :22-23).

### Tether search (primary, verbatim) — triangulated, no strained line

| Fig :line | verbatim quote | what it decides here |
|---|---|---|
| Fig 4 :20 | "it or a thousand. Only the actors, the currency and the anchor change." | same loop at ground/scheme/class scale; only actors/currency/anchor change (not the `#SAT` anchor) |
| Fig 5 :33 | "The three guards are a product, not a checklist." | SUPPORT × REACHABILITY × NOVELTY applied BEFORE minting each candidate class (§5) |
| Fig 5 :66 | "Committing a prediction before a run is this, already working." | `BUDGET` fixed at file head before first run ([A]) |
| Fig 6 :21 | "MINT composes inside the closure and can never add an atom." | DSL composition cannot add a non-relativizing atom; S1/S2 refutation stands |
| Fig 8 :48-49 | "How much two frames draw on the same evidence decides both whether their agreement means anything an… completely are one frame wearing two names." | baseline receipts (rooms 46–52) and this pass share the same exact `#SAT` arithmetic; agreement is one evidence pool |
| Fig 9 :5 | "are not one hard question but several well-formed ones. Split it rather than search." | unbundle unfolding-price vs relativization ([C]) |
| Fig 9 :60 | "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | `q1/q2` and sampling never decide exactness ([B]) |
| Fig 10 :47 | "a convention that decides an outcome has stopped being one" | never re-widen tolerance or bar ([A]) |
| Fig 12 :125-126 | "A composition costs in two currencies, and they do not add. / Bits price the description. Actions price finding out whether it holds." | four separate prices (nodes/actions, bits, additive error, statistic bits), never summed |
| Fig 12 :117 | "isomer. Same atoms, different bond, different substance." | same primitives, different `Decompose`/`Merge`/`Shift` bonds yield different unfolding classes (142 behavior classes from 600 compositions) |

**Triangulation:** Fig 5 :33, Fig 6 :21 and Fig 12 :125-126 are three low-overlap lines converging on "composition explores the closure and prices it in separate currencies, never adding a crossing atom". World corroboration below never overrules the figures.

---

## 2. DSL of recursion schemes + input-representation shifting

A scheme is `S = (Decompose, Merge, Base, InputShift, Memo)`.

**Normalized state (the per-level object).** `st = (mask, z, o, dead, card)` over the canonical clause universe `U_n` (all clauses of width 1..4 + suffix-monotone clauses; `|U_8| = 1704`). `z`/`o` are fixed-0/fixed-1 variable masks; `dead` are variables eliminated by quotient/identification substitution (pinned to 0 so they contribute no factor `2`); `card = (S, lo, hi)` is an optional cardinality side constraint on free roots; `mask` uses only literals on free variables `F = ¬(z|o|dead)`. `#SAT(st)` is the number of assignments to `F` satisfying `mask` and `card`. Literal `2v+0 = x_v`, `2v+1 = ¬x_v`.

**Decompose primitives (10).** `FIX_FIRST`, `FIX_LAST`, `FIX_SAT_VAR` (syntax degree / trace-guided), `BLOCK_FIX2` (4-way block split), `IDENTIFY_QUOTIENT` (involution `π_h(x)=x⊕h`, `h = e_v⊕e_w`: cosets `x_v⊕x_w = 0` and `= 1`, eliminating one variable per level — the Lambda-bond coset refinement of rooms 48–52), `GF2_TRANSVEC` (bijective `x_w := x_w⊕x_v` normalization), `CLAUSE_IE` (`#SAT(φ) = #SAT(φ∖C) − #SAT(φ∖C ∧ ¬C)`), `CLAUSE_PARTITION` (disjoint union over `2^|C|−1` assignments satisfying `C`), `COMPONENT_PRODUCT` (connected-component factorization, merge = product), `MAJORITY_FIBER` (bisect cardinality interval `[lo,hi]` on `S`).

**Merge primitives (6).** `ADD_ALL`, `IE_DIFF`, `PROD_COMP`, `HYBRID` (signed sum for additive splits, product for component splits), `WEIGHTED_2` (differential recombination `v_0 − v_1`), `SCALE_2` (`2·Σ`).

**Base primitives (6).** `BASE_EMPTY` (`2^|F|` when `mask = 0`), `BASE_AFFINE` (same after parity absorption), `BASE_UNIT_AFFINE` (`2^(|F|−u)` for `u` independent unit clauses, `0` on contradiction), `BASE_CARD_CLOSED` (`(Σ_{t=lo}^{hi} C(|S|,t))·2^(|F|−|S|)` when `mask = 0`), `BASE_DECIDE_01` (`1` if `D` says SAT else `0`), `BASE_FULL_TT` (exact truth-table Hamming weight over `2^|F|` assignments — `2^|F|` actions, booked R4 OUT-OF-REACH).

**Input-representation shifts (11, first-class axis).** `SH_BASE`, `SH_PARTIAL` `(φ, ρ)` partial assignment/coset label, `SH_COSET_LABEL` (explicit coset label in cache key), `SH_THRESH_K` `(φ, k)` threshold + `D`-pruning of empty fibers, `SH_EQ_K` `(φ, k)` exact-equality query state, `SH_ORBIT` (degree-sorted canonical orbit representative), `SH_TRACE` (first satisfying assignment / evaluation trace of `D_FIRST`), `SH_CERT` (proof/certificate object), `SH_QUOT` (explicit identification map), `SH_GF2_LIFT` (weighted GF(2) lift), `SH_TT` (truth-table state). All 11 are measured on one fixed backbone (`FIX_SAT_VAR+COMPONENT_PRODUCT+CLAUSE_IE | HYBRID | BASE_EMPTY | DAG`) in §6 to isolate the shift axis.

**Decision-only oracle.** `D(st)` returns `bool(state_sat_mask(n, st))` on a per-run memo; each distinct state costs **1 action**. `#SAT` ground truth is computed by brute force for validation and is **never** handed to any scheme.

### General synthesis driver (pseudocode)

```
BUDGET <- fixed constants (B1..B11) declared before first run            [A]
U_n    <- canonical clause universe; falsify masks (big-int over 2^n assignments)
GROUND <- exhaustive declared windows (1536) + stratified hold-out (402)
          each with exact #SAT = bit_count(eval_mask(n, mask))

function Normalize(n, mask, z, o, dead, eq_pairs, card):
    union-find with parity on F = ~(z|o|dead)       # coset/quotient absorption
    canonical root = min var in component; non-roots -> dead
    rewrite clauses under root substitution; empty clause -> UNSAT sentinel
    return (mask', z', o', dead', card')

function Decompose(n, st, prim, shift) -> (kind, [(sign, child, note)]):
    # 10 primitives; each preserves sum / signed sum / product of child counts
    # (unit-tested: 0 identity failures on 400 random formulas x 10 primitives)

function Unfold(n, st, S = (pipe, merge, base, shift, memo), node_cap):
    st <- shift_preprocess(st, shift)               # e.g. ORBIT relabel
    if base(st) fires: return closed form           # 0 D-actions
    if memo = DAG and (state_key(st,shift), idx) in cache: return cached
    (kind, children) <- Decompose(n, st, pipe[idx], shift)
    if kind = none: advance pipeline idx+1
    if kind = transform: recurse on child at same idx
    if kind = split: recurse on each child at idx=0, D-prune if shift in THRESH/EQ
    return Merge(kind, signs, child_values)
    count nodes, distinct D-actions, shared hits, max statistic bits

CANDIDATES <- deterministic stratified composition over
              (pipelines len 1..3) x MERGES x BASES x SHIFTS x {TREE,DAG},
              capped at 600
CLASSES    <- dedup by (value_vector, sum_nodes, max_error) over train n<=5,
              keep shortest description_bits representative  -> 142 classes
TRAIN_EXACT<- representatives exact on all 768 train formulas -> 32
MEASURE    <- each train-exact representative on 1536 exact ground + 402 hold-out
              four prices separately, Pareto front, first failing n + witness
SHADOW     <- S1/S2 relativization classification + Theorem 58.2 trace quotient
emit BUDGET + all measurements verbatim to pysearch_65_results.json
```

**Measured runtime:** `96.424 s` (wall clock, under fixed 300 s cap), 600 composed, 142 behavior classes, 32 train-exact representatives, 3 SURVIVING n ≤ 8, 29 REFUTED with exact failing terms. `status = OK`.

---

## 3. Exact ground and stratified hold-out tables

Let `S_TT = FIX_LAST|IE_DIFF|BASE_FULL_TT|SH_PARTIAL|TREE`, `S_SYN = FIX_SAT_VAR|PROD_COMP|BASE_CARD_CLOSED|SH_BASE|TREE`, `S_DP = FIX_SAT_VAR+FIX_FIRST+FIX_LAST|ADD_ALL|BASE_AFFINE|SH_THRESH_K|DAG`.

### 3.1 Exact ground (exhaustive over the declared window, 256 formulas per n)

| n | formulas | `S_TT` exact / nodes | `S_SYN` exact / nodes | `S_DP` exact / nodes |
|---|---|---|---|---|
| 3 | 256 | 256/256 · 256 | 256/256 · 3262 | 256/256 · 1950 |
| 4 | 256 | 256/256 · 256 | 256/256 · 2492 | 256/256 · 1387 |
| 5 | 256 | 256/256 · 256 | 256/256 · 2388 | 256/256 · 1371 |
| 6 | 256 | 256/256 · 256 | 256/256 · 2058 | 256/256 · 1317 |
| 7 | 256 | 256/256 · 256 | 256/256 · 2058 | 256/256 · 1317 |
| 8 | 256 | 256/256 · 256 | 256/256 · 2058 | 256/256 · 1317 |
| **total** | **1536** | **1536/1536 · 1536** | **1536/1536 · 14316** | **1536/1536 · 8659** |

Decision actions: `S_TT = 0` (truth-table base), `S_SYN = 0` (syntax-only), `S_DP = 9074` (D-pruning). Max additive error `0` in all three.

### 3.2 Stratified hold-out (402 formulas, n ∈ {3,...,8}, aggregated by family)

| family | formulas | `S_TT` | `S_SYN` | `S_DP` |
|---|---|---|---|---|
| `RAND_THRESHOLD` (density 4.2n) | 96 | 96/96 | 96/96 | 96/96 |
| `TRIBES_LIKE` (disjoint 3-blocks) | 96 | 96/96 | 96/96 | 96/96 |
| `PLANTED` (planted satisfying assignment) | 96 | 96/96 | 96/96 | 96/96 |
| `READ_TWICE` (variable degree ≤ 2) | 96 | 96/96 | 96/96 | 96/96 |
| `MAJORITY_HALF` (`2^(n−1)`) | 6 | 6/6 | 6/6 | 6/6 |
| `MAJORITY_PLUS` (`2^(n−1)+1`) | 6 | 6/6 | 6/6 | 6/6 |
| `MAJORITY_MINUS` (`2^(n−1)−1`) | 6 | 6/6 | 6/6 | 6/6 |
| **total** | **402** | **402/402** | **402/402** | **402/402** |

Hold-out node maxima: `S_TT = 1`, `S_SYN = 107` (at `n=8 PLANTED`), `S_DP = 75` with 75 D-actions (at `n=8 READ_TWICE`). Exact arithmetic: 0 identity failures, 0 tolerance widening.

---

## 4. Pareto front over four separate prices

Non-dominated train-exact representatives, prices **kept separate** (Fig 12 :125-130): `(a) ground_sum_nodes [actions]`, `(b) description_bits`, `(c) holdout_max_error [count]`, `(d) statistic_bits`.

| scheme | (a) nodes | (b) bits | (c) error | (d) stat bits | ground exact | hold-out exact |
|---|---|---|---|---|---|---|
| `FIX_LAST\|IE_DIFF\|BASE_FULL_TT\|SH_PARTIAL\|TREE` | 1536 | 39 | 0 | 65 | 1536/1536 | 402/402 |
| `BLOCK_FIX2\|IE_DIFF\|BASE_UNIT_AFFINE\|SH_PARTIAL\|DAG` | 7656 | 38 | 144 | 1692 | 1536/1536 | 385/402 |
| `CLAUSE_PARTITION\|ADD_ALL\|BASE_UNIT_AFFINE\|SH_COSET_LABEL\|DAG` | 12246 | 38 | 140 | 1693 | 1536/1536 | 399/402 |
| `CLAUSE_PARTITION\|PROD_COMP\|BASE_AFFINE\|SH_BASE\|TREE` | 13620 | 37 | 140 | 1695 | 1536/1536 | 394/402 |
| `FIX_SAT_VAR\|PROD_COMP\|BASE_CARD_CLOSED\|SH_BASE\|TREE` | 14316 | 38 | 0 | 1695 | 1536/1536 | 402/402 |
| `FIX_FIRST\|ADD_ALL\|BASE_EMPTY\|SH_BASE\|TREE` | 18756 | 34 | 146 | 1695 | 1536/1536 | 359/402 |

The third survivor `S_DP` is not on this front: its ground_sum_nodes = 8659 is dominated by `S_TT` (1536) at higher description bits (61 vs 39) and higher statistic bits (1698 vs 65) — all four prices stay visible. No price is ever summed with another.

### 4.1 Action-bar audit (filters, never exactness widening)

| surviving scheme | max D-actions at n = 3,4,5,6,7,8 | `q2 = 2n+8` | first `q2` violation |
|---|---|---|---|
| `S_TT` | 0,0,0,0,0,0 | 14,16,18,20,22,24 | none (pays `2^|F|` truth-table actions inside `BASE_FULL_TT`, not D-actions) |
| `S_SYN` | 0,0,0,0,0,0 | same | none (pays branch-and-bound unfolding nodes, up to 107 on hold-out) |
| `S_DP` | 11,15,24,36,45,75 | 14,16,18,20,22,24 | **`n = 5`, `PLANTED`, mask `392320355130777230622065278108930990199459798645957722112`, `#SAT = 7`, 24 actions > 18** |

`S_DP` stays under the carried bar `q1 = 8n+32` (96 at n=8), confirming R5: bar passage at n ≤ 8 is **not** a polynomial action law.

---

## 5. Guard `SUPPORT × REACHABILITY × NOVELTY` before minting

| candidate class | SUPPORT | REACHABILITY | NOVELTY | product | booking |
|---|---|---|---|---|---|
| Pure re-encoding shifts (`SH_PARTIAL`, `SH_COSET_LABEL`, `SH_QUOT`, `SH_GF2_LIFT`) | 0 | 1 | 0 | **0** | `INERTNESS-PureReencoding65` — behavior vector identical to `SH_BASE` (11574 nodes, 0 actions, 402/402) |
| `SH_THRESH_K` / `SH_EQ_K` threshold-pruning | 1 | 1 | 0 | **0** | `INERTNESS-BlackBoxPruning65` — D-pruning is a relativizing query strategy (S1+S2) |
| `SH_TRACE` / `SH_CERT` witness-guided split | 1 | 1 | 0 | **0** | `INERTNESS-WitnessTrace65` — under `P^A = NP^A`, witness search relativizes; Theorem 58.2 bounds trace-only readers |
| `BASE_FULL_TT` / `SH_TT` truth-table | 1 | 1 | 0 | **0** | `INERTNESS-TruthTableRename65` — room 57 Q8 / room 58 D_FULL rename (R4) |
| Compositional schemes `S_TT`, `S_SYN`, `S_DP` | 1 | 1 | 1 | **1** | minted, measured on exact ground (§3), all three SURVIVING n ≤ 8 but relativizing/OUT-OF-REACH (§7) |
| Non-relativizing crossing scheme `S*` | 1 | 0 | 1 | **0** | `ABSENCE-CrossingRecursionScheme65` — no atom in `closure(Gamma_65)` supplies non-relativizing information beyond `D` and `φ` |

---

## 6. Tree-vs-DAG and the input-shift axis (ground verdict on the user's hypothesis)

**Tree-vs-DAG (hold-out, 402 formulas).** Most schemes are trees with **0 shared states** (e.g. `FIX_FIRST|ADD_ALL|BASE_EMPTY|SH_BASE|TREE`: tree = DAG = 20626 nodes). DAG sharing appears only when a quotient/orbit canonicalization merges distinct split histories: `IDENTIFY_QUOTIENT|IE_DIFF|BASE_UNIT_AFFINE|SH_ORBIT|TREE` drops **17470 → 14660 nodes** (2314 shared-state hits, −16.1%), with `dag_statistic_bits = 1684` < `tree_statistic_bits` of other representatives (1692–1722). Minimal sufficient statistic ranges over 65..1722 bits across the front — the state is never free.

**Input-shift comparison on one fixed backbone** (`FIX_SAT_VAR+COMPONENT_PRODUCT+CLAUSE_IE | HYBRID | BASE_EMPTY | DAG`, 402 hold-out formulas):

| shift | exact | max err | sum nodes | D-actions | stat bits | desc bits | relativizing / shadow |
|---|---|---|---|---|---|---|---|
| `SH_BASE` | 402/402 | 0 | 11574 | 0 | 1713 | 60 | yes · S1+S2 |
| `SH_PARTIAL` | 402/402 | 0 | 11574 | 0 | 1713 | 61 | yes · S1+S2 |
| `SH_COSET_LABEL` | 402/402 | 0 | 11574 | 0 | 1713 | 62 | yes · S1+S2 |
| `SH_THRESH_K` | 402/402 | 0 | **5815** | **6277** | 1714 | 62 | yes · S1+S2 |
| `SH_EQ_K` | 402/402 | 0 | **5815** | **6277** | 1714 | 63 | yes · S1+S2 |
| `SH_ORBIT` | 399/402 | 1 | 11532 | 0 | **1700** | 63 | yes · S1+S2 |
| `SH_TRACE` | 386/402 | 144 | 16762 | 0 | 1722 | 63 | yes · S1+S2 + Thm 58.2 |
| `SH_CERT` | 386/402 | 144 | 16762 | 0 | 1722 | 63 | yes · S1+S2 + Thm 58.2 |
| `SH_QUOT` | 402/402 | 0 | 11574 | 0 | 1713 | 64 | yes · S1+S2 |
| `SH_GF2_LIFT` | 402/402 | 0 | 11574 | 0 | 1713 | 64 | yes · S1+S2 |
| `SH_TT` | 402/402 | 0 | 11574 | 0 | 1713 | 64 | yes · R4 (2^n actions) |

**Ground verdict on the addendum's hypothesis.** *Does any input shift collapse the unfolding on stratified families?* **YES, locally; NO, uniformly.** The strongest collapsing scheme in the DSL is `IDENTIFY_QUOTIENT+IE_DIFF+BASE_UNIT_AFFINE | IE_DIFF | BASE_UNIT_AFFINE | SH_ORBIT | DAG`:

| family | n=6 exact / nodes | n=7 exact / nodes | n=8 exact / nodes / max err |
|---|---|---|---|
| `TRIBES_LIKE` | 16/16 · **368** | 16/16 · **368** | 16/16 · **368** · 0 |
| `MAJORITY_HALF` | 1/1 · **1** | 1/1 · **1** | 1/1 · **1** · 0 |
| `MAJORITY_PLUS` | 1/1 · 19 | 1/1 · 23 | 1/1 · 27 · 0 |
| `READ_TWICE` | 16/16 · 406 | 16/16 · 756 | 16/16 · 1464 · 0 |
| `RAND_THRESHOLD` | 16/16 · 780 | 16/16 · 1360 | **1/16 · 2046 · 8** |
| `PLANTED` | 16/16 · 826 | 16/16 · 1406 | **1/16 · 2048 · 19** |
| `MAJORITY_MINUS` | **0/1 · 3 · err 1** | 0/1 · 3 · err 1 | 0/1 · 3 · err 1 |

**Exact first failing n and exact failing term:** `n = 6`, `MAJORITY_MINUS`, clauses `[(¬x_0), (x_1 ∨ x_2 ∨ x_3 ∨ x_4 ∨ x_5)]` (canonical literal tuple `[(1,), (2,4,6,8,10)]`, mask `474284397516047136454946754595585670566999301708334485321033678090131087296561152`), exact `#SAT = 31`, scheme value `32`, **additive error 1**, 3 nodes. On `RAND_THRESHOLD`/`PLANTED` it dies at `n = 8` by `NODE_CAP` (129 > 128) with max additive error 8 / 19 on the earlier formulas. `SH_THRESH_K`'s 49.8% node collapse is pure `D`-pruning (6277 black-box actions) and is REFUTED by S1+S2. No shift hands the recursion information an oracle cannot supply; under `P^A = NP^A`, even witness/trace shifts are relativizing, and Theorem 58.2 still binds trace-only readers (§7).

---

## 7. Shadow test and exact failing terms

**S1 (folklore oracle):** `∃ A, P^A = NP^A` and `PP^A ≠ P^A`. **S2 (Beigel 1994):** `∃ A, P^{NP^A} ⊄ PP^A`. Therefore every scheme in `closure(Gamma_65)` whose `Decompose`/`Merge`/`Base`/`Shift` is a relativizing function of `φ` and `D`-answers is **REFUTED** as a route to `P = NP ⇒ PP = P`, regardless of its finite-ground exactness. This includes all 3 survivors and all 11 shifts. **S3 (Theorem 58.2, verified exactly here):** on `Ω_N = {0,1}^N` (`n ∈ {3,4}`, `N = 8,16`, all `2^N` truth tables × `D_FIRST`/`D_FULL`), trace classes refine `#SAT` fibers **iff** `Q_D(T) = [N]` on every `T`, at price `≥ N` actions and `≥ N(1+⌈log₂ N⌉)` trace bits. 4/4 cells, **0 iff violations**; `D_FIRST` yields exact `diff_count_pairs = 8,569` at `n=3` and **`611,180,252`** at `n=4`, independently reproducing room 58's banked numerals. Concrete circuit-encoding collision: `MAJORITY_HALF` (8) vs `MAJORITY_PLUS` (9) at `n=4` share first-coordinate trace `0` and differ by 1; likewise `(16,17)` at `n=5`, `(32,33)` at `n=6`, `(64,65)` at `n=7`, `(128,129)` at `n=8`. **S4 (kernel Lemma 17.7, imported):** `PP = P ⇔ #P = FP`; no implication is derived here.

**Exact failing terms (29 of 32 train-exact representatives REFUTED).** Selected exact first failures, verbatim from `synthesis.first_failing_n`:

| scheme | first failing n | family | exact | value / reason |
|---|---|---|---|---|
| `IDENTIFY_QUOTIENT\|IE_DIFF\|BASE_UNIT_AFFINE\|SH_ORBIT\|TREE` | **6** | `MAJORITY_MINUS` | 31 | 32 (additive error 1) |
| `IDENTIFY_QUOTIENT+BLOCK_FIX2\|HYBRID\|BASE_EMPTY\|SH_ORBIT\|DAG` | **6** | `MAJORITY_MINUS` | 31 | 32 |
| `BLOCK_FIX2+FIX_FIRST+FIX_SAT_VAR\|IE_DIFF\|BASE_EMPTY\|SH_ORBIT\|DAG` | **7** | `MAJORITY_MINUS` | 63 | 64 |
| `FIX_FIRST\|ADD_ALL\|BASE_EMPTY\|SH_BASE\|TREE` (room 46 B3 baseline) | **7** | `PLANTED` | 9 | `NODE_CAP` at 129 > 128 |
| `FIX_SAT_VAR\|ADD_ALL\|BASE_EMPTY\|SH_CERT\|TREE` | **7** | `READ_TWICE` | 66 | `NODE_CAP` at 129 |
| `BLOCK_FIX2\|IE_DIFF\|BASE_UNIT_AFFINE\|SH_PARTIAL\|DAG` | **8** | `RAND_THRESHOLD` | 0 | `NODE_CAP` at 129 |
| `FIX_FIRST\|PROD_COMP\|BASE_UNIT_AFFINE\|SH_EQ_K\|TREE` | **8** | `READ_TWICE` | 144 | `NODE_CAP` at 129 |
| `CLAUSE_PARTITION\|IE_DIFF\|BASE_CARD_CLOSED\|SH_EQ_K\|DAG` | **8** | `READ_TWICE` | 140 | `NODE_CAP` at 129 |

Each of the 29 rows in `pysearch_65_results.json` carries the concrete `mask` (big-int over `U_n`), `family`, `exact_count`, `scheme_value`, `fail_reason`, and `nodes`. No failure was repaired by re-widening `node_cap = 128` or tolerance `0` ([A]).

---

## 8. Plain-math statement of the surviving recursion schemes

All three are **schemes SURVIVING n ≤ 8** on the fixed ground — never "verified schemes". Written in ordinary mathematics, with `F` the set of currently free variables and `f = |F|`:

1. **`S_TT` (truth-table base recursion).** `Decompose`: fix the last free variable `x_v = 0` and `x_v = 1` (never actually needed on this ground); `Base`: return the number of assignments in `{0,1}^F` satisfying all clauses, by exhaustive table enumeration; `Merge`: sum. In symbols, `#SAT(φ) = #SAT(φ|_{x_v=0}) + #SAT(φ|_{x_v=1})`, closed by the full truth table `2^f` at the leaves. Exact on 1938/1938 formulas; price `2^f` truth-table evaluations (up to 256 at `n=8`), 39 description bits, 65 statistic bits. Relativizing and OUT-OF-REACH under circuit encoding (R4).

2. **`S_SYN` (syntax branch-and-bound with component product).** `Decompose`: choose the most-frequent free variable `v`, split on `x_v = 0` vs `x_v = 1`; at each child factorize the clause-variable incidence graph into connected components `C_1,...,C_r` on disjoint variable sets; `Base`: when no unsatisfied clause remains, return `2^f`; `Merge`: sum over the two branches, product over components. In symbols,
   `#SAT(φ) = #SAT(φ|_{x_v=0}) + #SAT(φ|_{x_v=1})`, and if `φ = φ_1 ∧ ... ∧ φ_r` with disjoint variable sets, `#SAT(φ) = ∏_i #SAT(φ_i)`, with `#SAT(⊤_F) = 2^f`.
   Exact on 1938/1938 formulas with **0 `D`-calls** and at most 107 unfolding nodes on hold-out (15 on exact ground); 38 description bits, 1695 statistic bits. Relativizing (pure syntax + closed forms), and exponential in the worst case: the unfolding descends to a leaf for every surviving partial assignment, so on dense satisfiable families it grows as `2^Ω(n)` (reflected in the `NODE_CAP` deaths of its close relatives in §7).

3. **`S_DP` (threshold-shifted decision-pruned self-reducibility).** `Decompose`: same self-reducibility split, with variable order `[most-frequent, first, last]` and `SH_THRESH_K` state `(φ, k)`; before recursing on a child, query `D(child)` and prune it to `0` when UNSAT; `Base`: return `2^f` when no clause remains; `Merge`: signed sum, DAG memoization of `(state, pipeline-index)` keys. In symbols,
   `#SAT(φ) = Σ_{b∈{0,1}} [D(φ|_{x_v=b})] · #SAT(φ|_{x_v=b})`, with `#SAT(⊤_F) = 2^f`.
   Exact on 1938/1938 formulas; 61 description bits, 1698 statistic bits, **9074 D-actions** on exact ground, max 75 at `n=8` — violating the fixed tight bar `q2` at `n=5` (`24 > 18`). A black-box decision-query strategy, hence REFUTED by S1+S2.

**Named absence.** `ABSENCE-PolyUnfoldingNonRelativizingRecursionScheme65`: **no** scheme in `closure(Gamma_65)` combines (i) `≤ poly(n)` unfolding nodes across the stratified ground, (ii) exact `#SAT` on all 1938 formulas, and (iii) non-relativizing power sufficient to cross S1/S2. All three survivors fail (iii); all non-surviving train-exact schemes fail (i) with exact failing terms (§7).

---

## 9. Eight steps, Step 7, all-figures compliance, five failures

**Eight steps (per room, domain-agnostic Tether template).**
1. **Perceive:** residual in effect terms — need a recursion scheme `S = (Decompose, Merge, Base)`, not a flat function (§1).
2. **Route:** NOVEL (object change) + BROKEN-MECHANISM (input information, per user hint); NOT a re-derivation of room 62.
3. **Mint:** 10 × 6 × 6 × 11 × 2 DSL product under `SUPPORT × REACHABILITY × NOVELTY` (§5); 3 survivors minted, 2 zero-factor inertness classes booked.
4. **Accept:** stamped with origin `pysearch_65.py` + `pysearch_65_results.json` + this file.
5. **Settle:** exact finite ground + opened theorem statements (§3, §7); no filter promoted to verdict.
6. **Promote:** only the *method* (generic scheme interpreter + behavior-vector dedup) crosses up; no finite-ground success crosses up as a theorem.
7. **No term closes the gap → three questions:**
   - **SEARCHED:** 600 compositions / 142 behavior classes / 32 train-exact representatives searched inside `closure(Gamma_65)`; 29 refuted with exact terms, 3 survivors all relativizing/OUT-OF-REACH. Absence booked with exact denominators, never promoted to in-principle impossibility.
   - **INWARD (instrument extension, in our own terms):** input-representation shifting as a first-class DSL axis + DAG memoization + minimal sufficient statistic measurement (§6). Returns a molecule over held parts: `(φ, σ)` state shifting + orbit canonicalization + threshold pruning; exact collapse measured locally (5815 vs 11574 nodes; 368-node constant TRIBES_LIKE) and exact death term `MAJORITY_MINUS(6)` (31 vs 32).
   - **OUTWARD (import, opposed and different content):** a named external frame whose closure differs — **non-relativizing code/trace-to-count information transfer** as in room 58's `TraceToCountBond` / room 57's `InjectiveCountQueryFamily`, with shadow test S1/S2/S3. Effect-terms characterisation of the required `R`: a `poly(n)`-node recursion scheme whose per-level state carries information about `D`'s code or a non-black-box `#SAT` invariant that no `P^A = NP^A` oracle can supply, while respecting Theorem 58.2's full-coordinate necessity on truth-table domains. **0 atoms imported into `closure(Gamma_65)` by this room.** INWARD and OUTWARD return different content (state-shifting molecule vs external non-relativizing frame), never the same room name.
8. **Repeat:** next room is not a re-run of this closure; it needs a new atom from OUTWARD or a new object level.

### All-figures compliance table

| Fig | line(s) quoted | compliance in this room |
|---|---|---|
| Fig 1 | :19, :22, :27 | residual indexed by object slot (unfolding-price vs relativization kept separate, not averaged); coverage/compression are frame-internal, never a verdict |
| Fig 2 | :29-30, :31, :40, :43 | exact brute-force `#SAT` + opened theorem statements are the pinned anchor; room 62/46–52 agreement is one evidence pool; no convention decides an outcome ([A]) |
| Fig 3 | :20-23 | dependency order ground → primitives → interpreter → enumeration → shadow; interpreter soundness unit-tested before any verdict |
| Fig 4 | :20, :22 | same loop at formula/scheme/class scale; only actors/currency/anchor change; only the method (interpreter + dedup) crosses up |
| Fig 5 | :33, :43, :66 | SUPPORT × REACHABILITY × NOVELTY product before minting (§5); MDL-stated scheme description in bits; budget committed before run |
| Fig 6 | :21-23, :29-30 | composition inside `closure(Gamma_65)` cannot add an atom; INWARD (state shifting) and OUTWARD (non-relativizing import) run as opposed tracks |
| Fig 7 | :35-36 | selection between rooms by exact failing terms, not by agreement among rooms sharing the `#SAT` ground |
| Fig 8 | :48-49, :53 | rooms 46–52 / 57 / 58 / 62 share the ground arithmetic (one witness); residual described before frame; underivable-in-principle vs unreachable-at-budget kept apart |
| Fig 9 | :5, :22, :27-28, :54, :60 | compound residue unbundled per [C]; R described by arity/symmetry/scale before search; union (shift × recursion) unbundled; filters for budget, witnesses for verdict ([B]) |
| Fig 10 | :47, :52 | no tolerance/bar re-widening; characterised residual handed to the shadow test, never the source |
| Fig 11 | :70 | finite-ground synthesis proves wiring of the DSL interpreter, never capability of a polynomial scheme |
| Fig 12 | :107-109, :117, :125-130 | recursion carries the per-level state `(mask,z,o,dead,card)` + shift; isomer = same atoms different bond → 142 behavior classes; four separate currencies, never summed |
| Fig 13 | :4, :27 | six terms in lockstep; no step promoted without ground settlement |

### Five named failures audit

1. **Rooms that rename a closure.** Named closure `closure(Gamma_65)` and atom hoped for (`NonRelativizingPolyUnfoldingScheme65`). This room changed the *object* (flat functional → recursion scheme + input shift) relative to room 62, and added a new measured axis (state statistic bits, tree-vs-DAG shared hits, family-level shift collapse), so it is not a rename. Future repetition on this closure is refused (`ABSENCE-...65`).
2. **Anchor read too narrowly.** Exact `#SAT` over 2^n assignments for 1938 formulas + verbatim published theorem statements (folklore oracle, Beigel 1994, Theorem 58.2, Lemma 17.7); 10/10 decompose primitives identity-tested; no citation promoted to a kernel receipt.
3. **Inert vocabulary.** Every term decides a step: `Decompose`/`Merge`/`Base`/`InputShift` define the grammar; `dead` prevents spurious `2^k` factors; `statistic_bits` prices the per-level object; `behavior_classes` drives dedup; `S1/S2/S3/S4` refuse relativizing/exponential schemes. No descriptive label is load-bearing.
4. **Pricing that is descriptive.** All four prices have units, counts and sources: nodes [actions] from `node_counter`, description [bits] from self-delimiting syntax, error [count] from integer subtraction against brute-force `#SAT`, statistic [bits] from `mask`/`z`/`o`/`dead`/`card`/shift payload lengths. Never summed.
5. **Repetition as traction.** Baseline receipts (room 46 B3, rooms 48–52 coset refinement) are consumed as calibration, not re-derived; room 62's flat `F(φ,D)` is a different object; the `BASE_FULL_TT` / `SH_TT` success is booked `INERTNESS-TruthTableRename65` (R4), not counted as reach.

---

## 10. Full between-loop aggregate (six questions)

1. **WHERE DID YOU START / WHAT TRACTION:** started from the flat-functional residual of room 62 plus the user's hint ("everything is recursive on every level") and addendum ("less new math — just shifting inputs"); ended with a generative 600-scheme / 142-class synthesis, 3 schemes SURVIVING n ≤ 8 with plain-math statements and four separate prices, 29 exact first-failure terms, an 11-shift ablation, a tree-vs-DAG measurement, a 4/4 Theorem 58.2 check reproducing 8,569 and 611,180,252, and a named absence (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 10/10 decompose primitives exact on 400 random formulas; 1938/1938 exactness for 3 schemes; `SH_THRESH_K` node collapse 11574 → 5815 at 6277 D-actions; quotient+orbit DAG 17470 → 14660 with 2314 shared hits and TRIBES_LIKE constant 368 nodes n=6,7,8; exact shift death `MAJORITY_MINUS(6)` 31 vs 32; exact q2 violation `n=5 PLANTED` 24 > 18; Theorem 58.2 iff 0/4 violations; `D_FIRST` trace collisions `(2^(n−1), 2^(n−1)+1)` at n=4..8.
3. **WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT:** the crossing atom `NonRelativizingPolyUnfoldingScheme65`. To close: a polynomial-unfolding recursion scheme whose per-level state carries non-relativizing information about `D`'s code or a non-black-box `#SAT` invariant, escaping S1/S2 while satisfying Theorem 58.2's structural condition — equivalently (by S4) an FP exact counter for `#SAT`. No such atom is supplied or claimed here.
4. **WHAT DID THE AGGREGATE SURFACE (unbundled, one per line, never merged):**
   - Q65-1: can a compositional `(Decompose, Merge, Base)` recursion scheme compute exact `#SAT` on n ≤ 8? **YES** — 3 schemes SURVIVING n ≤ 8, all relativizing/OUT-OF-REACH.
   - Q65-2: does any synthesized scheme keep unfolding nodes ≤ poly(n) on all stratified families? **NO** — 29 exact `NODE_CAP` / value failures; 3 survivors rely on truth-table or branch-and-bound exponential work hidden in the base/unfolding.
   - Q65-3: does input-representation shifting collapse the unfolding? **LOCALLY YES, UNIFORMLY NO** — exact family table §6; first uniform death n=6 `MAJORITY_MINUS` (31 vs 32).
   - Q65-4: do any shifts escape the shadow test? **NO** — pure re-encodings, threshold pruning, and witness/trace under `P^A=NP^A` all relativize (S1+S2); trace-only readers obey Theorem 58.2.
   - Q65-5: does DAG memoization create shared subproblems? **YES, on quotient+orbit symmetric states only** (2314 shared hits, 17470 → 14660); 0 shared hits on ordinary branch-and-bound.
   - Q65-6: is the unfolding-price failure the same as the relativization failure? **NO** — two independent errors, unbundled per [C].
   - Q65-7: does this produce a Lean receipt or a P vs NP result? **NO** — records-only, 0 `.lean` edits, no claim.
5. **STATUS PER QUESTION:** Q65-1 must-true on finite ground (exact arithmetic); Q65-2 excluded inside `closure(Gamma_65)` at the fixed budget (NOT FOUND = never ABSENT in principle); Q65-3 must-true locally / excluded uniformly; Q65-4 must-true (published theorems + 4/4 iff check); Q65-5 must-true on measured families; Q65-6 must-true; Q65-7 must-true.
6. **WHICH OF THEM IS A ROOM?** Q65-3's non-uniform shift collapse and Q65-5's quotient+orbit DAG sharing are measured, not closed; the only live room is the **OUTWARD** crossing-atom hunt (Q65-2/3/4 joint), which requires a new frame whose closure differs. Forced and excluded questions are done; no new room is opened on `closure(Gamma_65)` itself.

---

## 11. Explicit no-receipt / no-claim statement and artifacts

**NO RECEIPT. NO CLAIM.** This room produces **0 Lean kernel receipts**, **0 `.lean` edits**, **no P = NP claim**, **no P ≠ NP claim**, **no `P = NP ⇒ PP = P` claim**, and **no `#P ⊄ FP` implication**. All three "schemes SURVIVING n ≤ 8" are finite-ground search outcomes under `closure(Gamma_65)` and the fixed `BUDGET`, never verification, never an asymptotic law, and never an import. All 29 refutations are scoped to the declared DSL and caps (NOT FOUND, not ABSENT). Fractional coverage, sampling, and action bars are filters only ([B], [A]); closure is declared as a formal condition per room ([D]); the compound residue was unbundled into two named errors ([C]).

**Run artifacts:** `PvNP-Lean/scripts/pysearch_65.py` (general synthesis driver, `BUDGET` at head), `PvNP-Lean/scripts/pysearch_65_results.json` (verbatim budget, runtime `96.424 s`, all rows, Pareto front, action-bar audit, tree-vs-DAG, 11 shifts, family collapse table, shadow test, 29 exact failing terms), this file. LOCAL COMMIT ONLY; main session stamps the record and pushes sequentially. Circle.
