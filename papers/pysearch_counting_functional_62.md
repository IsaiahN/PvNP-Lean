# WATSON ROOM 62: Python-programming search room — general DSL synthesis of an exact `#SAT(φ)` counting functional (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified, no sibling touched. Deliverables: this file, `scripts/pysearch_62.py`, and its exact output `scripts/pysearch_62_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim. Every result is stated as a **candidate schema SURVIVING n ≤ 8** on the tested ground, never as a "verified schema".

```
DECIDES:     if a general bottom-up enumerative synthesis driver over a fixed
             polynomial-time DSL can manufacture a Python-computable functional
             F(phi, D) with exact #SAT(phi) and poly(n) D-calls; if not, the
             exact census of what the DSL closure produces at fixed cost, the
             best candidate schemas SURVIVING n <= 8, their exact first failing
             n with concrete falsifying formula pairs, and the verdict on the
             input-representation-shift hypothesis. VERDICT at fixed budget:
             from 114,030 composed programs, 87,510 semantic deduplications
             and 26,520 distinct behavior classes, EXACTLY ONE class is exact
             on the n <= 5 exhaustive train ground (TRUTH_SUM, 194 syntactic
             programs collapsed, 12 bits, 2^n actions) — a RENAME of room 57
             Q8 / room 58 D_FULL, not traction; it is refused at n = 8 by the
             fixed 128-action cap (256 > 128) with 0 additive error on all
             6,479 formulas within budget. ZERO poly-bar exact schemas; ZERO
             candidate schemas SURVIVING n <= 8 with polynomial D-calls.
             SCOPE: no program of cost <= 128 actions, <= 5 nodes, <= 16-bit
             slices in DSL62 agrees with #SAT on the tested ground with poly
             actions; NO implication for #P vs FP.
HOURS:       one records-only derivation + one deterministic general synthesis
             run (137.160578 s wall clock inside the 300 s hard cap; 2,304
             exhaustive train formulas at n in {3,4,5}; 6,144 exhaustive
             held-out window formulas at n in {6,7,8}; 402 stratified
             per-formula hold-out tests over 7 families x n in {3,...,8};
             36 DSL atoms across formula / query / code-trace layers;
             114,030 compositions, 87,510 semantic deduplications, 26,520
             distinct behavior classes, 603,192 exact decider-cache entries;
             33-object multi-objective Pareto front; 7-representation shift
             census). 0 Lean compiles, 0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  HEAD 5ba21eb6: room 61 OpenGoat scan (NO-MATCH); room 60
             (`papers/watson_exact_count_certificates_60.md`, EQ is C_=P-
             complete, invalid B-6 skip); room 59 (PP fixed-k bootstrap);
             room 58 (`papers/watson_trace_to_count_58.md`, Theorem 58.2:
             trace reader exists iff all N=2^n coordinates queried; D_FULL
             exact at 2^n actions); room 57 (`papers/watson_query_design_57.md`,
             Q1-Q8, Q8 exact at 2^n, others collide); room 56 (C1..C9
             necessary conjunction, composition-closure law); room 53
             (`papers/watson_algorithmic_method_53.md`, code-inspection
             collision groups); room 46 (`papers/watson_candidate_46.md`,
             2^(n+1)-2 DPLL calls, nnz=2^(n-1)-1 ANF, hash pigeonhole,
             standing falsifier q > 2^(n-1)); Arora-Barak Lemma 17.7
             PP = P <=> #P = FP kernel-checked at 50d8329c / e6417d03;
             folklore oracle P^A = NP^A, PP^A != P^A; Beigel 1994
             P^{NP} ⊄ PP. All imported, never re-derived.
ANALOGUE:    a locksmith's entire catalogue of key-cutting machines, gauges
             and instruction sheets fed into one automatic bench that tries
             every assembly up to five parts and weighs each by exact integer
             answers, not by cleverness (actors: DSL62 atoms / composed
             programs / exhaustive + stratified 3-CNF ground / SAT oracle D;
             currency: D-calls [actions], program description [bits],
             exact-formula count [formulas], additive error [count] — all
             separate, never summed; anchor: exact bit-sliced integer #SAT
             by brute-force 2^n-assignment bitmask popcount). Shifting which
             object you hand the bench (CNF, threshold pair, equality pair,
             quotient, coset, weighted lift, decider code/trace) changes what
             the bench can see, not what a relativizing oracle knows.
             Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Gamma62) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every settlement below is a formal condition on this declared
             closure, DSL62, and the fixed budget BUDGET, never an
             impossibility proof for arbitrary 3-CNF formulas or arbitrary
             non-DSL functionals. No crossing atom is supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

Addenda incorporated **before the first completed run** (no budget widening): (i) general synthesis driver rather than hand-listed candidates; (ii) query layer with bounded control flow; (iii) stratified per-formula hold-out families; (iv) one representative per observational-equivalence class, shortest by description bits, with class size recorded; (v) exactness as per-formula binary exactness with exact count and max additive error reported separately; (vi) **INPUT-REPRESENTATION SHIFT** as an explicit search axis; (vii) honest "candidate schemas SURVIVING n ≤ 8" wording and census-completion + falsification framing.

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/pysearch_62.py` and emitted verbatim into `scripts/pysearch_62_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 exhaustive train ground | `n ∈ {3,4,5}`; ALL `2^10` formulas over the lex-first 10 canonical 3-clauses (`2^8 = 256` at `n = 3`, where 8 is the full 3-clause universe); exact brute-force `#SAT` over `2^n` assignments | `G = 2304` formulas; 27 distinct exact counts (`0..32` with gaps); 0 ground-truth failures |
| B2 exhaustive held-out windows | `n ∈ {6,7,8}`; window A lex-first 10 and window B lex-10..19 3-clauses, all `2^10` subsets each | `6144` formulas |
| B3 stratified per-formula hold-out | `n ∈ {3,...,8}`; 7 families (`RAND_THRESHOLD`, `TRIBES_LIKE`, `PLANTED`, `READ_TWICE`, `MAJORITY_HALF`, `MAJORITY_PLUS`, `MAJORITY_MINUS`); 16 formulas per random family per n; deterministic SplitMix64 seed `6202601`; strict-majority boundary probes from exhaustive lex-first-10 subsets | `402` per-formula hold-out tests |
| B4 synthesis caps | `max_program_size_nodes = 5`; `max_actions_per_formula = 128`; `max_beam_per_size = 500`; `max_candidates_composed = 120000`; `max_depth = 5`; `bit_slice_width = 16`; `max_pareto_classes = 300` | `114,030` compositions, `87,510` deduped, `26,520` distinct behavior classes |
| B5 trace cap | `max_trace_steps = 4096`; 4 explicit decider codes `D_FIRST`, `D_LAST`, `D_MID`, `D_DPLL` | 0 trace-cap refusals on `n ≤ 8` |
| B6 exactness | additive tolerance **0**; exactness axis = per-formula binary `M(φ) == #SAT(φ)`; `exact_formulas_count` and `max_abs_additive_error` reported separately; no randomness in verdict | exact integer bit-sliced equality |
| B7 wall-clock cap | `300 s`, hard abort → `BUDGET_ABORTED` | `137.160578 s`, `status = OK`, `budget_aborted = false` |
| B8 fixed action bars | `q1(n) = 8n + 32` (carried), `q2(n) = 2n + 8` (tight) | filters/diagnostics only; never re-widened |
| B9 fixed DSL | 36 atoms over formula / query / code-trace layers + 3 binary arithmetic operators; 7 input-representation tags | `DSL_EXTENSIONS = []` (no post-hoc family additions) |
| B10 representative convention | ONE representative per observational-equivalence class, shortest by description bits (tie-break actions, size, depth, syntax); class size recorded | e.g. `TRUTH_SUM` has `class_size = 194` |
| B11 refusals booked before run | R1 finite ground ≠ asymptotic theorem; R2 pure query layer relativizes (S1/S2); R3 Theorem 58.2 bounds trace-only; R4 `TRUTH_SUM` exactness at `2^n` is a rename; R5 bar passage at `n ≤ 8` ≠ poly law; R6 separate currencies; R7 no widening; R8 no P=NP / P≠NP / `#P ⊄ FP` claim | all enforced; `n = 8` `TRUTH_SUM` evaluation REFUSED (`256 > 128`) |
| B12 shadow tests | S1 folklore oracle, S2 Beigel 1994, S3 Theorem 58.2, S4 Lemma 17.7 imported | decisive ceiling on relativizing layer |
| B13 verdict definition | "candidate schema SURVIVING n ≤ 8"; first failing n = least n with a per-formula failure or fixed-cap refusal; falsifying pair `(φ, ψ)` with `M(φ) = M(ψ)`, `#SAT(φ) ≠ #SAT(ψ)` plus error witness; negative scope = "no program of cost ≤ c in DSL X agrees with #SAT on the tested ground" | held |
| B14 input-representation axis | 7 representations; pure re-encoding relativizing, only code/trace non-oracle, Theorem 58.2 applies | exact ground verdict in §S5.7 |

**Code-defect disclosures at identical budget ([A]).** All defects were corrected before the final results JSON was emitted, at **identical `BUDGET`, ground, families, caps, bars, and zero tolerance**; an intermediate results JSON from the defective pre-correction run was overwritten, not used: (1) `all_clauses` default argument `nv_out=n+2` referenced a non-module variable → `nv_out=None` resolved inside; (2) literal polarity in `fix_formula` was inverted (`tl`/`fl` swapped), corrupting all fixing queries; corrected to `fl = 2i+b`, `tl = 2i+(1−b)` for literal `(i,s) = 2i+s` with `s=0` positive; (3) the empty clause `()` (contradiction) was dropped as if tautological when a clause shortened to width 0, making `TRUTH_SUM` return `2^n` on every formula; added `()` as CID 0 with all-ones falsify mask; (4) `mask_bits` reset to `mask` instead of `m`; (5) `INTERP_ALT` produced negative integers, requiring two's-complement L=16 bit-sliced ADD/SUB/MUL; (6) `bs_decode` was used in the beam-pruning sort key, causing >300 s runtime; replaced by an O(1) description-key beam; (7) `by_behavior[h][0][1]` indexed the expression instead of the behavior vector in exactness accounting; (8) cap-exceeded cells were initially evaluated rather than refused, violating [A]; added explicit `budget_refused` skipping at `actions > 128`. No `n`, population, atom family, cap, bar, seed, or tolerance was widened or re-dialed.

- **[B] Monty-Hall fractional coverage.** The beam search (top 500 by description cost per program size), the 16-formula deterministic stratified samples, and the representative selection are fixed **search/selection diagnostics** used to locate discriminating programs and instances, not proof obligations and not receipts. All settlements below are discharged by exact bit-sliced integer behavior-vector equality, exact per-formula mismatch counts, exact collision witnesses `(φ, ψ)`, exact cap comparisons, or verbatim published theorem statements.
- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "`P = NP ⇒ PP = P` via synthesizing a counting functional from a SAT decider" splits into two named errors with different statuses, separated before minting:
  1. **M1 (open, non-relativizing upper-bound bond):** `#P ⊆ FP^NP` in constructive form: a syntax-indexed, `poly(n)`-D-call functional `F(φ, D)` with `F(φ, D) = #SAT(φ)` for all 3-CNF `φ`. This room manufactures finite-ground candidate schemas inside DSL62 only; none survives as a polynomial-action schema.
  2. **M2 (settled, relativizing hub):** `#P ⊆ FP ⇔ PP = P` (Arora–Barak Lemma 17.7; kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). **IMPORTED**, never re-derived, never counted as traction on M1.
  3. **Second unbundling inside M1 — four separate prices, never summed:** **(a)** `D`-calls [actions], **(b)** program description [bits], **(c)** exact formulas [formulas] and additive error [count], **(d)** scaling / first failing n [n]. Unbundle-vs-import supplies no crossing bond; IMPORT-OR-ABSENCE imports M2 and books the absence of a poly-bar exact schema in `closure(Gamma62)`.
  4. **Third unbundling — query layer vs code/trace layer:** any pure `Query_D` / formula-transformation / re-encoding program relativizes and is REFUTED by S1/S2; only a program using decider code or evaluation trace supplies non-oracle information, and Theorem 58.2 bounds trace-only readers.
- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma62)` = `closure(Gamma60)` (`2aa8abd5`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, rooms 46/48/50/51/52/53/54/55/56/57/58/59/60/61 papers and ground scripts, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf) + this room's `scripts/pysearch_62.py`, `scripts/pysearch_62_results.json`, `papers/pysearch_counting_functional_62.md`, and the published statements cited in §0. Outside `closure(Gamma62)` the universe is **unclosed and a compound of infinity**: all polynomial-size 3-CNF families, all DSLs, all decider programs, and the evolving literature are not closed by this declaration. Every REFUTED / RENAME / OUT-OF-REACH verdict is a formal condition on this declared closure and fixed budget, never an impossibility proof outside it.
- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact venue/page/URL; finite-ground settlements anchor to exact bit-sliced integer vectors, per-formula mismatch counts, and exact collision witnesses in `scripts/pysearch_62_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle; attribution disagreement in `papers/circuit_angle_relativization.md` §6.1/6.2 reported, never averaged) | **REFUTES the entire pure query layer** and every pure input-reencoding shift: relativizing `#P^A ⊆ FP^{NP^A}` would give `PP^A ⊆ P^{NP^A} = P^A`, contradicting `PP^A != P^A`. Hence the only way off the relativizing floor is code/trace inspection or a non-black-box invariant. Published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count, including bounded branch / loop / binary-search query programs. Published theorem statement. |
| **S3 Theorem 58.2** | A trace reader exists iff all `N = 2^n` coordinates are queried (`papers/watson_trace_to_count_58.md`) | **BOUNDS** the code/trace layer: `D_FIRST`/`D_LAST`/`D_MID` stop early and collide on counts; only a full truth-table read (`2^n` coordinate queries, `TRUTH_SUM` / `D_FULL`) determines `#SAT`. Confirmed on the exact ground: best poly-bar trace-augmented schema gets 18/402 stratified formulas exact. |
| **S4 M2 kernel hub** | `PP = P ⇔ #P = FP` (Lemma 17.7; `50d8329c`, `e6417d03`) | **IMPORTED.** Any general `F(φ,D)` in `FP` with polynomial-time `D` puts `#SAT ∈ FP`, hence `PP = P`; no such atom exists in `closure(Gamma62)`. |

**Shadow consequence.** Every pure query/re-encoding program synthesized by DSL62 is tagged `relativizing = true` and is killed by S1/S2 as an asymptotic route; only 5 of the 33 Pareto programs use code/trace inspection (`relativizing = false`), and all of them die on stratified ground by `n = 3` with additive error up to 257. No candidate schema escapes S1/S2 as a polynomial-action counting functional.

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) a uniform n-parametric DSL62 program `F(φ, D)`, (b) its behavior vector over exact `#SAT` ground, (c) the four separate prices (D-calls [actions], description [bits], exact-formula count / additive error [count], scaling [n]), (d) the typed bond `∀φ : F(φ,D) = #SAT(φ)`. Symmetry: a formula transformation, a query program, an input representation, and a trace statistic are NOT interchangeable (Fig 9 :60); scale: uniform `poly(n)` over arbitrary 3-CNF, not a fixed clause window.
- **Ground domain:** actors = exact 3-CNF bitmasks over `universe(n) = {()` (empty clause) + width 1..3 clauses}; currency = `count` [count]; anchor = exact brute-force `2^n` truth-table popcount.
- **Program domain:** actors = 36 DSL atoms + binary arithmetic compositions; currency = `D`-calls [actions], `desc` [bits], `exact_formulas` [formulas], `max_abs_additive_error` [count]; anchor = bit-sliced big-int behavior-vector equality.
- **Representation domain:** actors = 7 named representations (`REPR_PLAIN_CNF`, `REPR_THRESHOLD_PAIR`, `REPR_EQUALITY_PAIR`, `REPR_QUOTIENT`, `REPR_COSET_ORBIT`, `REPR_WEIGHTED_LIFT`, `REPR_CODE_TRACE`); currency = actions/bits/exactness; anchor = stratified per-formula hold-out.
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C]; dependency order (Fig 3 :20-23): shadow test → fixed budget → exact ground → bottom-up synthesis → Pareto front → hold-out falsification → shape specification. An asymptotic counting claim read below the `n ≤ 8` finite-ground break is a reading of nothing.

## S1 - PERCEIVE (step 1): the single question in effect terms

Synthesize `F(φ, D)` over a fixed polynomial-time DSL such that `F(φ, D) = #SAT(φ)` exactly with `poly(n)` D-calls, searching compositions (not one hand-picked method), unbundling exactness, D-call count, program description size, and scaling. Verdict at fixed budget: **1 exact-on-train behavior class (`TRUTH_SUM`, 194 syntactic programs), exponential `2^n` actions, renamed from rooms 57/58; 0 poly-bar exact schemas; 0 candidate schemas SURVIVING n ≤ 8 with polynomial D-calls.**

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| route | mechanism | support / novelty / shadow |
|---|---|---|
| R-A | formula-level indexed query sums (`FIX`, `IDENT`, `ADDCL`, `CARD`, `GF2`, `PROD`, `INTERP`, `MOBIUS`, `TRUTH`) | SUPPORT = 1, NOVELTY = 1 as finite-ground objects, NOVELTY = 0 as asymptotic routes (S1/S2) |
| R-B | query layer (`Query_D`, branch, bounded loop, binary search) | SUPPORT = 1, NOVELTY = 0 as asymptotic route (S1/S2 REFUTES) |
| R-C | code/trace inspection (4 decider codes, trace-augmented branch) | SUPPORT = 1, NOVELTY = 1 as finite-ground objects; S3 (Theorem 58.2) bounds |
| R-D | input-representation shift (7 representations) | SUPPORT = 1; pure re-encoding NOVELTY = 0 (S1/S2); only `REPR_CODE_TRACE` non-relativizing |

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

No Lean candidate is minted. The 36 DSL atoms and 33 Pareto-front programs are **finite-ground candidate schemas** only. `CROSSES = 0`: no in-closure program supplies a polynomial-action exact counting functional. The relativizing synthesis route is booked `INERTNESS-RelativizingQueryDesign62` (NOVELTY = 0 by S1/S2); the code/trace-only route is scoped by Theorem 58.2 (R3).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

### DSL definition, cost model, and representation axis

**Clause and formula representation.** Literal `(v,s)` is encoded as `2v+s` with `s=0` for positive `x_v`, `s=1` for negative `¬x_v`. `universe(nv)` contains the empty clause `()` (CID 0 = contradiction) plus all width-1..3 clauses over `nv` variables in lex order. A formula is a Python `int` bitmask over CIDs; `falsify[cid]` is the `2^nv`-bit mask of assignments falsifying that clause, so `decider(nv, mask)` computes exact `#SAT = 2^nv − OR_{cid∈mask} falsify[cid].bit_count()` in C-level big-int operations.

**Layer 0 — formula transformations (poly-time):** `ID`; `FIX(i,b)` (substitution + simplification); `IDENT(i,j)` (existential quotient `x_j := x_i`); `ADDCL(c)`; `CARD_GE(S,k)` (exact cardinality marker with fresh aux `y ↔ ≥k of S`, `C(|S|,k)+C(|S|,|S|−k+1)` clauses); `GF2(A)` (invertible transvection `x_v := y_v ⊕ y_w` encoded with aux `z ↔ y_v ⊕ y_w`, 4 clauses); `UNION/PROD` (disjoint variable copy); `prefix_exact(k,t)` (`exactly t of first k vars`, `k ≤ 3`).

**Layer 1 — query layer (poly-time, n-uniform):** `Query_D(ψ) : bit` (1 action) plus bounded control flow: `Q_BRANCH_FIRST` (`IF Query_D(FIX(0,0)) THEN 2^(n−1) ELSE 0`), `Q_BRANCH_NESTED` (2 actions), `Q_BOUNDED_LOOP` (`Σ_{t=0}^{min(n,3)} Query_D(φ ∧ exactly t of first 3 vars)`), `Q_BINARY_SEARCH` (binary search over the truth-table range `[0,2^n)` using monotone prefix-satisfiability predicates, `n+1` actions).

**Layer 2 — code/trace inspection (poly-time in trace length, cap 4096 steps):** `D_FIRST`, `D_LAST`, `D_MID` (first/last/middle-out satisfying assignment index and query count) and `D_DPLL` (unit-propagation + split-branch counts); `Q_TRACE_BRANCH` combines a trace statistic with a query branch.

**Layer 3 — arithmetic aggregation:** `ADD`, `SUB`, `MUL` over exact integers (L=16 two's-complement bit-sliced vectors), `SUM_ALL`, `LINQ_ALT`, `INTERP` (degree 1/2 Lagrange extrapolation), `MOBIUS_HADAMARD` (2D zeta/Möbius over GF(2)²), plus 6 syntax constants (`0, 1, 2^n, 2^(n−1), |φ|, n`).

**Cost model (four currencies, never summed):** (a) `D`-calls [actions] = number of oracle invocations of the program at arity n; (b) `desc` [bits] = sum of opcode + family/parameter field bits (indexed families are n-uniform, so `desc` is n-independent); (c) `exact_formulas` [formulas] and `max_abs_additive_error` [count] = per-formula binary exactness and worst absolute integer error; (d) `first_failing_n` [n] and fixed action bars `q1 = 8n+32`, `q2 = 2n+8` [actions]. Query-layer actions are reported in the same [actions] column, never mixed with [bits].

**Input-representation shift axis (7 tags):** `REPR_PLAIN_CNF` (φ), `REPR_THRESHOLD_PAIR` (`Q_BINARY_SEARCH`, `TRUTH_SUM`), `REPR_EQUALITY_PAIR` (`prefix_exact`/`INTERP`/`ADDCL`), `REPR_QUOTIENT` (`IDENT`), `REPR_COSET_ORBIT` (`GF2`), `REPR_WEIGHTED_LIFT` (`CARD_GE`/`PROD`/`MOBIUS`), `REPR_CODE_TRACE` (decider code/trace). Shadow ceiling: every representation except `REPR_CODE_TRACE` is a pure re-encoding of φ, hence relativizing and killed by S1/S2; Theorem 58.2 bounds `REPR_CODE_TRACE` when trace-only.

### Synthesis algorithm (pseudocode + measured runtime)

```
BUDGET <- fixed before first run (B1..B14, above)
G_train <- exact brute-force #SAT on exhaustive window cells n in {3,4,5}
ground_bs <- bit-sliced encoding of G_train (L = 16 planes)
for each DSL atom a in ATOM_SPECS (36 atoms):
    v[a] <- bit-sliced vector of a(phi_g) over all g in G_train
    insert(a, v[a]) with semantic dedup keyed by hash(v) + exact vector equality
    keep ONE representative per behavior class: shortest by desc_bits
layers[1] <- deduplicated size-1 atoms
for size = 2 .. 5:                      # increasing program size/cost
    pool <- deduplicated layers[1..size-1]
    for (e1,v1), (e2,v2) in pool, op in {ADD,SUB,MUL}:
        if size(e) <= size and depth(e) <= 5 and actions(e) <= 128:
            vec <- bit-sliced op(v1,v2)  # C-level big-int bitwise arithmetic
            insert((op,e1,e2), vec)      # hash + exact equality, class_size++
    beam-prune to 500 by O(1) description cost
Pareto front <- non-dominated on (exact_formulas ↑, max_error ↓,
                                  actions ↓, desc_bits ↓, size ↓)
for each front member:
    refuse any n where actions > 128 ([A])
    evaluate per-formula on exhaustive windows n in {6,7,8}
    and 402 stratified per-formula hold-out tests; record first failing n
    and concrete collision pair (phi, psi) + error witness
```

CPython performance device: each behavior vector is a tuple of 16 Python big ints of `G` bits (`G = 2304` train, `6479` held-out-within-budget, `402` stratified), so `ADD`/`SUB`/`MUL` are ripple-carry bitwise operations on ~300-byte integers; `vec == ground_bs` is 16 integer comparisons; exact decider results are cached by `(nv, formula_mask)` (`603,192` entries). Measured wall time: **137.160578 s** (300 s cap), of which atom-vector precomputation ~2.5 s and synthesis/hold-out ~134.7 s. The search is fully deterministic; `splitmix64(6202601)` only generates stratified hold-out instances.

**Exact ground results.** Train ground `G = 2304` has 27 distinct exact counts (`0..32`): histogram `0:1, 1:8, 2:28, 3:56, 4:70, 5:56, 6:28, 7:8, 8:278, 9:296, 10:242, 11:120, 12:62, 13:16, 14:10, 16:260, 17:56, 18:232, 19:32, 20:238, 21:32, 22:72, 24:68, 25:8, 26:16, 28:10, 32:1`. From `114,030` composed programs, `87,510` were exact semantic duplicates (0 hash collisions), leaving `26,520` distinct behavior classes; **1 class is exact on all 2,304 train formulas** (`TRUTH_SUM`, `class_size = 194`). Best non-exact classes: `(ADDUNIT_FIRST_1 ADD (C_HALF ADD ADDUNIT_FIRST_1))` exact on 1,039/2,304 (max error 14); `(Q_TRACE_BRANCH ADD (C_HALF SUB TRACE_LAST_Q))` exact on 960/2,304 (max error 15); `C_HALF` exact on 606/2,304 (max error 16).

**Stratified coverage disclosure.** Strict-majority boundary probes (`2^(n−1)−1`, `2^(n−1)`, `2^(n−1)+1`) are exactly reached at `n = 3..6` for `HALF` and `PLUS`, but `MINUS` misses by 1 at `n = 4,5,6` (`8` vs `7`, `16` vs `15`, `32` vs `31`), and all three probes miss badly at `n = 7,8` (`96` vs `63/64/65`; `192` vs `127/128/129`) because the lex-first-10 clause window cannot realize those counts. This is a **declared coverage limit of the finite ground**, not a claim about 3-CNF generally; uniform/equidistant samples alone are blind to exponentially small adversarial fibers (ELCS/C1 law), so stratified near-threshold, TRIBES-like, planted, read-twice, and majority-boundary tests are mandatory.

### Best discovered schema (readable Python + plain-math translation)

The **only** exact-on-train class discovered is `TRUTH_SUM` (`desc = 12` bits, `size = 1`, `class_size = 194` syntactically distinct programs collapsed by semantic dedup, relativizing):

```python
def F_TRUTH_SUM(phi, D):
    # phi: 3-CNF over n variables (big-int clause bitmask)
    # D(psi): SAT-decision oracle on CNF psi (1 action per call)
    total = 0
    for a in range(1 << n):                 # 2^n truth-table assignments
        psi = fix_all(phi, a)               # substitute x_i := bit_i(a)
        total += 1 if D(psi) else 0         # point query
    return total
```

**Plain math:** `#SAT(φ) = Σ_{a ∈ {0,1}^n} 1[ SAT(φ|_{x := a}) ]`. Exact on every tested formula at `n ≤ 7` (`6,479 / 6,479` within the fixed cap), but `2^n` actions (`8, 16, 32, 64, 128, 256` at `n = 3..8`) — a **RENAME** of room 57 `Q8` and room 58 `D_FULL`, booked as **not traction**. It is refused at `n = 8` by the fixed cap (`256 > 128`, [A]) with **no falsifying formula pair** (0 additive error on all in-budget tests).

**Best polynomial-action schema discovered (NOT exact):** `(ADDUNIT_FIRST_1 ADD (C_HALF ADD ADDUNIT_FIRST_1))`, i.e. `M(φ) = 2^(n−1) + 2·D(φ ∧ x_0)`, `2` D-calls, `48` bits, `class_size = 10`, exact on `1,039 / 2,304` train formulas and `956 / 6,479 + 402` held-out formulas, max additive error `129`, first failing `n = 3` (stratified `RAND_THRESHOLD`, index 0, `M = 4` vs `#SAT = 0`). Plain math: "if `x_0` can be true, add two to the exact half". Its concrete falsifying formula pair is in §S5.5.

**Best code/trace-augmented Pareto schema (NOT exact):** `(Q_TRACE_BRANCH ADD (C_HALF SUB TRACE_LAST_Q))` (`1` D-call, `56` bits, `class_size = 2`, exact on `960 / 2,304` train, `809` held-out, max error `129`, first failing `n = 3` with `M = −5` vs `#SAT = 0` on `RAND_THRESHOLD` index 0). `relativizing = false`, yet Theorem 58.2's partial-read collision is visible on the exact ground.

### [C] Unbundling of the four axes (never summed)

| axis | TRUTH_SUM | best poly-bar schema | best trace-augmented schema |
|---|---|---|---|
| (i) exactness [formulas], train / held-out | 2304/2304 ; 6479/6479 (n ≤ 7) | 1039/2304 ; 956/6881 | 960/2304 ; 809/6881 |
| (i) max additive error [count] | 0 (in budget) | 14 train / 129 held-out | 15 train / 129 held-out |
| (ii) D-calls [actions], `n = 5` | 32 (`2^n`) | 2 | 1 (plus 1 trace read) |
| (iii) description [bits] | 12 | 48 | 56 |
| (iv) scaling / first failing n | `n = 8` cap refusal (`256 > 128`) | `n = 3` exactness failure | `n = 3` exactness failure |
| relativizing (S1/S2) | yes (RENAME) | yes (REFUTED asymptotically) | no, but S3 (Theorem 58.2) |

### S5.5 Scaling / falsification table with exact failing terms and concrete falsifying formula pairs

Literal encoding in witness clauses: integer `2v` = positive `x_v`, `2v+1` = negative `¬x_v`. A **falsifying formula pair** `(φ, ψ)` has `M(φ) = M(ψ)` while `#SAT(φ) ≠ #SAT(ψ)`.

| schema (Pareto rank) | D-calls n=5 | bits | first failing n | exact first failing term | concrete falsifying pair (clause lists) |
|---|---|---|---|---|---|
| 1. `TRUTH_SUM` | 32 | 12 | **8** (cap refusal, `256 > 128`) | `n=8`: all 402 stratified + 2048 window cells refused; `0` additive error on `6479` in-budget formulas | **none** — exact on all tested in-budget formulas; refusal by [A], not by collision |
| 2. `(ADDUNIT_FIRST_1 ADD (C_HALF ADD ADDUNIT_FIRST_1))` | 2 | 48 | **3** | `RAND_THRESHOLD` idx 0: `M=4`, `#SAT=0` (error `+4`) | `n=4`, `lex_10_to_19`: `M=10`; φ=`[[0,5,6],[0,5,7],[1,2,4],[1,2,5],[1,3,4],[1,3,5]]` (`#SAT=4`); ψ=`[[0,5,6],[0,5,7],[1,2,4],[1,2,6],[1,3,4],[1,3,5]]` (`#SAT=5`) |
| 3. `(Q_TRACE_BRANCH ADD (C_HALF SUB TRACE_LAST_Q))` | 1 | 56 | **3** | `RAND_THRESHOLD` idx 0: `M=−5`, `#SAT=0` (error `−5`) | `n=4`: `M=9`; φ=`[[0,5,6],[0,5,7],[1,2,4],[1,2,5],[1,3,4],[1,3,6]]` (`#SAT=5`); ψ=`[[0,5,6],[0,5,7],[1,2,4],[1,2,5],[1,3,4]]` (`#SAT=6`) |
| 4. `(ADDUNIT_FIRST_1 ADD (C_HALF SUB TRACE_LAST_Q))` | 1 | 50 | **3** | same as rank 3 (`M=−5` vs `0`) | same pair as rank 3 |
| 5. `(C_HALF ADD ADDUNIT_FIRST_1)` | 1 | 28 | **3** | `RAND_THRESHOLD` idx 0: `M=4`, `#SAT=0` | same pair as rank 2 (`M=9`) |
| 6. `(C_N SUB (C_CLAUSES SUB TRACE_MID_Q))` | 0 | 46 | **3** | `RAND_THRESHOLD` idx 0: `M=4`, `#SAT=0` | `n=4`: `M=11`; φ=`[[0,5,6],[0,5,7],[1,2,4],[1,2,5],[1,3,6],[1,3,7]]` (`#SAT=4`); ψ=`[[0,5,6],[0,5,7],[1,2,6],[1,2,7],[1,3,5],[1,3,6]]` (`#SAT=5`) |
| 7. `(TRACE_MID_Q ADD INTERP_DEG2)` | 3 | 38 | **3** | `RAND_THRESHOLD` idx 0: `M=9`, `#SAT=0` | witness in results JSON `pareto_front[6].witnesses` |
| 8. `(IDENT_SUM SUB INTERP_DEG1)` | 22 | 36 | **3** | `TRIBES_LIKE` idx 16: `M=2`, `#SAT=5` (error `−3`) | witness in results JSON `pareto_front[7].witnesses` |
| 9. `(C_HALF ADD (C_N MUL ADDUNIT_FIRST_1))` | 1 | 44 | **3** | `RAND_THRESHOLD` idx 0: `M=4`, `#SAT=0` | witness in results JSON `pareto_front[8].witnesses` |
| 10. `C_HALF` | 0 | 8 | **3** | `RAND_THRESHOLD` idx 0: `M=4`, `#SAT=0` | same pair as rank 2 (`M=9`) |

All 33 Pareto schemas are in `scripts/pysearch_62_results.json` under `pareto_front`, each with `first_failing_n`, `wrong_by_n`, `max_abs_additive_error`, `first_wrong`, `witnesses` (including full clause lists), and the 402-row `stratified_per_formula` table. **No candidate schema SURVIVES n ≤ 8 with polynomial D-calls.**

### S5.7 Exact ground verdict on the INPUT-REPRESENTATION SHIFT hypothesis

Hypothesis (addendum): the missing ingredient may be "less new math — just shifting inputs" — varying what the queried/consumed object is. **Ground verdict: REFUTED as a pure re-encoding.** Under the poly-bar restriction (`actions(n=5) ≤ q1 = 72`, excluding `TRUTH_SUM`), the best program of each representation on the 402 stratified per-formula tests is:

| representation | best poly-bar program | D-calls n=5 | bits | stratified exact / total | max error | first failing term | relativizing (S1/S2) |
|---|---|---|---|---|---|---|---|
| `REPR_PLAIN_CNF` | `(C_N SUB (C_POW SUB FIX2_SUM))` | 40 | 44 | 34 / 402 | 332 | `n=3 RAND_THRESHOLD idx 0`: `M=−5`, `#SAT=0` | yes — REFUTED |
| `REPR_THRESHOLD_PAIR` | `(Q_BINARY_SEARCH SUB (C_ONE SUB C_HALF))` | 6 | 50 | 10 / 402 | 383 | `n=3 RAND_THRESHOLD idx 0`: `M=11`, `#SAT=0` | yes — REFUTED |
| `REPR_EQUALITY_PAIR` | `(ADDUNIT_FIRST_1 ADD (C_HALF ADD ADDUNIT_FIRST_1))` | 2 | 48 | 18 / 402 | 129 | `n=3 RAND_THRESHOLD idx 0`: `M=4`, `#SAT=0` | yes — REFUTED |
| `REPR_QUOTIENT` | `(ADDUNIT_FIRST_1 ADD (C_HALF MUL IDENT_FIRST))` | 2 | 48 | 77 / 402 | 128 | `n=3 TRIBES_LIKE idx 18`: `M=5`, `#SAT=6` | yes — REFUTED |
| `REPR_COSET_ORBIT` | `(FIX2_SUM SUB (C_POW SUB GF2_SUM))` | 44 | 48 | 10 / 402 | 336 | `n=3 RAND_THRESHOLD idx 0`: `M=−8`, `#SAT=0` | yes — REFUTED |
| `REPR_WEIGHTED_LIFT` | `(ADDUNIT_FIRST_1 ADD (C_HALF MUL PROD_SELF))` | 2 | 48 | 56 / 402 | 128 | `n=3 TRIBES_LIKE idx 18`: `M=5`, `#SAT=6` | yes — REFUTED |
| `REPR_CODE_TRACE` | `(Q_TRACE_BRANCH ADD (C_HALF ADD ADDUNIT_FIRST_1))` | 2 | 54 | 18 / 402 | 129 | `n=3 RAND_THRESHOLD idx 0`: `M=4`, `#SAT=0` | **no** — non-oracle information, but bounded by S3 |

Without the poly-bar exclusion, every representation's best class is a `TRUTH_SUM`-based variant (e.g. `REPR_CODE_TRACE`: `(Q_TRACE_BRANCH MUL TRUTH_SUM)`, 219/402 stratified exact, failing `n=3 PLANTED idx 34`, `M=0` vs `#SAT=1`; `REPR_EQUALITY_PAIR`: `(ADDUNIT_FIRST_0 MUL TRUTH_SUM)`, 231/402, max error 3, failing `n=3 PLANTED idx 37`, `M=0` vs `#SAT=1`), i.e. exactness comes only from the `2^n`-action truth-table read, never from the representation shift itself. **Exact verdict:** no pure input re-encoding changes exactness into a polynomial-action exact functional; shifting to decider code/trace supplies the only non-relativizing information, and Theorem 58.2 still forces `2^n` queried coordinates for a trace reader to determine `#SAT`. Failing terms above are the concrete ground witnesses.

### DSL extension log and coverage ceiling

`DSL_EXTENSIONS = []` in `scripts/pysearch_62_results.json`. No new primitive family was added after the first run: the failure analysis (all poly-bar classes die at `n = 3` on stratified near-threshold formulas; only `TRUTH_SUM` is exact) is explained by S1/S2/S3 and by the finite action/size caps, not by a missing DSL primitive within the declared closure. **Coverage ceiling (explicit):** the synthesizer can only compose the 36 supplied polynomial-time atoms with `ADD/SUB/MUL` up to 5 nodes and 128 actions; any mathematical invariant outside DSL62 (e.g. a non-relativizing syntax-indexed counting identity, a new circuit-level counting algorithm, or a decider code beyond the 4-bank trace alphabet) is unreachable by construction and remains outside `closure(Gamma62)`. A zero result here is exactly "no program of cost ≤ 128 actions, ≤ 5 nodes, ≤ 16-bit slices in DSL62 agrees with `#SAT` on the tested ground with poly actions" — not `#P ⊄ FP`.

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

0 promotions: `TRUTH_SUM` is booked as a RENAME of room 57 `Q8` / room 58 `D_FULL`, not a new atom or kernel term; no finite-ground schema is promoted to an asymptotic counting functional.

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

Searched inward over 114,030 DSL62 compositions with semantic dedup and Pareto stratification; no polynomial-action exact schema found. Required import is a non-relativizing counting atom (OUTWARD), absent from `closure(Gamma62)`; S1/S2 refute any relativizing substitute.

## 8. Exact Lean-shape specification (uninhabited bond)

`CountFunctional62(F, D) := ∀ φ : CNF3(n), F(φ, D) = #SAT(φ) ∧ actions(F, n) ≤ poly(n)` and `PolyCountFromDec62 := ∃ F ∈ FP, ∃ D ∈ FP, (∀ φ, D(φ) = SAT(φ)) ∧ CountFunctional62(F, D)` are **exact Lean-shape specifications**, not checked terms; `PolyCountFromDec62` is uninhabited in `closure(Gamma62)` (0 Lean edits, 0 kernel receipts). No `sorry`, `admit`, or `axiom` is claimed or used.

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | 33 Pareto schemas, 7 representation slots, 4 separate prices kept in separate columns |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Exact bit-sliced integer equality anchors finite verdicts; kernel receipts anchor M2; published statements anchor S1/S2/S3; S1/S2 share one relativization evidence pool |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :23 "reading. It is a reading of nothing." | Shadow → budget → ground → synthesis → Pareto → hold-out → shape; any poly-action exactness claim below the `n ≤ 8` break is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census; `R_T = 0` promotions (§S6) |
| Fig 5 | :33 "The three guards are a product, not a checklist." | SUPPORT × REACHABILITY × NOVELTY applied before minting; 0 Lean candidates minted |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." | 114,030 compositions stay inside `closure(Gamma62)`; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 62 differs from room 58 (trace-to-count theorem) and room 57 (query injectivity): residual = general DSL synthesis of a counting functional |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." | `closure(Gamma62)` declared [D]; `CROSSES = 0` is a formal condition on DSL62, not `#P ⊄ FP` |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | [C] unbundles four prices + query vs code/trace; beam/stratified samples are filters, exact collision pairs and cap comparisons are witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." | `BUDGET`, literal encoding, `desc`, `q1`/`q2`, representation tags, closure are conventions; verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." | Habitat = declared `closure(Gamma62)` with 2304 train + 6144 window + 402 stratified formulas and 36 atoms |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond typed `F(φ,D) = #SAT(φ)` with `poly(n)` actions; actions [actions], description [bits], exactness [count] never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway." | `OUT-OF-REACH` / `CROSSES = 0` reported explicitly, not as silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold" ; :58 "the lineage is kept even when the copy is perfect" | 7 representation readings kept distinct; `TRUTH_SUM`'s 194-program equivalence class kept with `class_size`, not collapsed into a claim |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." | Load-bearing `⇒` (exactness witness / first failing n) and `¬` (cap refusal `256 > 128`, collision witnesses, `CROSSES = 0`) |
| Symbols table | :14 "closure(Γ)" ; :36 "R" ; :37 "the residual" | `closure(Gamma62)` declared [D]; residual = polynomial-action exact counting functional inside DSL62 |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39 and Fig 12 :125-126 converge on "no polynomial-action exact counting schema in `closure(Gamma62)`; required import is non-relativizing". World corroboration: S1 folklore oracle, Beigel 1994, Theorem 58.2, Lemma 17.7; none overrules the figures. Strain test: no strained line; BGS attribution disagreement reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `5ba21eb6` with the single programming question "synthesize `F(φ,D)` exact on `#SAT(φ)` with `poly(n)` D-calls by general DSL composition"; ended with a deterministic census-completion + falsification result: 114,030 compositions, 26,520 semantic classes, 1 exact-on-train class (`TRUTH_SUM`, a RENAME), 0 poly-bar exact schemas, 0 candidate schemas SURVIVING n ≤ 8 with polynomial D-calls, 7-representation shift verdict, and explicit coverage ceiling (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 2,304 exhaustive train + 6,144 exhaustive window + 402 stratified exact per-formula tests; 603,192 decider-cache entries; `TRUTH_SUM` exact on 6,479/6,479 in-budget formulas with `2^n` actions, refused at `n = 8` (`256 > 128`); best poly-bar schema `2^(n−1) + 2·D(φ∧x_0)` exact on 1,039/2,304 train, dies at `n = 3` with concrete collision pair `#SAT 4 vs 5`; best trace-augmented schema exact on 960/2,304, dies at `n = 3` (`M=−5` vs `#SAT=0`); 7 representation shifts all fail on stratified ground under `q1(5)=72` actions.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `PolyCountFromDec62`, `#P ⊆ FP^NP`, `PP ⊆ P^NP`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, `hPP` remain uninhabited. Closure requires an OUTWARD non-relativizing syntax-indexed counting atom (or a proof none exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY before minting; four separate prices; exactness axis as per-formula binary exactness + exact count + max error; representative convention (shortest by description bits, class size recorded); query-layer relativization ceiling; representation-shift ceiling; uniform-sampling blindness to adversarial fibers.
5. **STATUS PER QUESTION:** (M62-synthesis) 1 exact-on-train class = RENAME `TRUTH_SUM` / exponential actions / cap-refused at n = 8; (M62-polybar) REFUTED on tested ground at fixed cost; (M62-query-layer) INERTNESS (NOVELTY = 0, S1/S2); (M62-representation-shift) REFUTED for pure re-encodings, `REPR_CODE_TRACE` scoped by S3; (M1 crossing) `CROSSES = 0`; (M2) imported kernel receipt, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on DSL62 synthesis (1 census at fixed budget, five named failures #1/#5); next room, if any, is an OUTWARD import/source-gate room on a non-relativizing counting atom, or a separate room on `hAbs` / Lambda-bond C-PROD line.
7. **TRAVERSAL:** ZOOM (class-level decision-to-counting → DSL atom census → bit-sliced behavior classes → stratified failing terms), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `PolyCountFromDec62` = 0; S1/S2 force non-relativization, S3 forces `2^n` queried coordinates for trace-only, and the exact ground kills every poly-bar DSL62 schema by `n = 3`.
9. **SHAPE AS ANSWER:** `CountFunctional62`, `PolyCountFromDec62`, `BUDGET`, `DSL_EXTENSIONS`, 7 representation tags and 4 separate prices written as ordinary terms with falsifiers (S1/S2/S3 + exact collision witnesses + cap refusal); every front member accrued a named residual.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2 Lemma 17.7, `p_vs_NP_conditional45`, oracle attribution correction, room-46 `q > 2^(n−1)` and `q1(d)`, room-54 `q2(d)`, rooms 57/58/60 `CROSSES = 0`, Theorem 58.2. Did NOT transfer: room 57 `Q8` and room 58 `D_FULL` into traction (loss: booked as RENAME, `2^n` actions, `256 > 128` at n = 8); stratified coverage at `n ≤ 6` into `n = 7,8` majority targets (loss: `96` vs `63/64/65`, `192` vs `127/128/129`); pure input re-encoding into polynomial exactness (loss: S1/S2 + concrete failing terms). Attached at this stratum: bit-sliced synthesis census, 33-object Pareto front, 7-representation shift table, 402 per-formula hold-out rows.
11. **DEPTH:** deep and narrow: one question, 36 atoms, 114,030 compositions, 137.160578 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open synthesis question; N_after = 1 RENAME booking + 1 `INERTNESS-RelativizingQueryDesign62` + 33 settled Pareto schemas + 7 representation verdicts + 1 named coverage ceiling + 1 uninhabited Lean-shape bond. Closed minus spawned = +44 named refusals/settlements, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = DSL-class / behavior-class / stratified-failing-term stratum; error_named = yes (exact `256 > 128`, `114,030`, `87,510`, `26,520`, `194`, `1039/2304`, `4 vs 5`, `−5 vs 0`). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `PolyCountFromDec62` → (1) relativizing query/re-encoding leaf: INERTNESS (NOVELTY = 0) + S1/S2; (2) trace-only leaf: S3 + `18/402` stratified exactness; (3) formula/query sum leaves: exact collision witnesses at `n = 3`; (4) `TRUTH_SUM` leaf: RENAME of Q8/D_FULL, `2^n` actions, cap-refused at `n = 8`; (5) M2 leaf: imported kernel receipt; (6) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 36 DSL atoms and the general synthesis driver freely; exact ground, cap comparisons, collision witnesses and shadow test decided every schema (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 137.160578 s Python exact ground + synthesis, 603,192 cache entries, 0 Lean compiles, 0 wrapper calls, 0 tolerance widened, 0 push.
16. **WORK SPLIT:** generation/test-heavy (~75% DSL/driver engineering, exact ground, Pareto + stratified falsification and shadow analysis, ~25% figure/quote compliance and shape specification), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma62)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma62)` declared in §0 before the census; `closure(Gamma60)`, M1/M2, C1-C9 and rooms 46/53/54/55/56/57/58/60 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for formal in-repo statements, exact cslib names at pinned rev, exact published theorem statements plus venue/page/URL for S1/S2/S3, exact bit-sliced integer/per-formula/collision arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`BUDGET`, `DSL62`, `CountFunctional62`, `PolyCountFromDec62`, `CROSSES = 0`, `INERTNESS-RelativizingQueryDesign62`, 7 `REPR_*` tags, `q1`, `q2`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; 8 code defects corrected at identical budget/populations/caps/bars/tolerances before the final results JSON and disclosed in §0; `D`-calls [actions], description [bits], exact-formulas [formulas], additive error [count] and first failing n [n] all in their own units and never summed (Fig 12 :125-130); beam/stratified diagnostics booked as filters, never witnesses; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (general DSL synthesis of an exact counting functional), one new deterministic census with 114,030 compositions and 402 stratified hold-out tests, one representation-shift verdict; `TRUTH_SUM` booked as RENAME of Q8/D_FULL, M2 and prior absences imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**AT THE FIXED BUDGET, THE GENERAL SYNTHESIS DRIVER FINDS EXACTLY ONE EXACT-ON-TRAIN BEHAVIOR CLASS IN DSL62: `TRUTH_SUM`, `2^n` D-CALLS, 12 BITS, 194 SYNTACTIC PROGRAMS COLLAPSED — A RENAME OF ROOM 57 `Q8` / ROOM 58 `D_FULL`, NOT TRACTION.** It is exact on `6,479 / 6,479` in-budget tested formulas (`n ≤ 7`) and REFUSED at `n = 8` by the fixed `128`-action cap (`256 > 128`, [A]) with 0 additive error and no falsifying formula pair. **ZERO poly-bar exact schemas and ZERO candidate schemas SURVIVING n ≤ 8 with polynomial D-calls exist in `closure(Gamma62)` at cost ≤ 128 actions / ≤ 5 nodes / ≤ 16-bit slices.** The best polynomial-action schema `M(φ) = 2^(n−1) + 2·D(φ ∧ x_0)` (2 D-calls, 48 bits) fails first at `n = 3` on stratified `RAND_THRESHOLD` idx 0 (`M = 4` vs `#SAT = 0`) and has concrete collision pair with `#SAT = 4` vs `#SAT = 5` at `n = 4`; the best trace-augmented schema fails at `n = 3` (`M = −5` vs `#SAT = 0`), consistent with Theorem 58.2. The **input-representation-shift hypothesis is REFUTED for pure re-encodings**: under `q1(5) = 72` actions all seven representations fail on stratified ground with concrete failing terms (§S5.7); only `REPR_CODE_TRACE` supplies non-oracle information, and no trace-only reader escapes `2^n` queried coordinates. Shadow test first: the folklore oracle (`P^A = NP^A`, `PP^A != P^A`) plus Beigel 1994 (`P^{NP} ⊄ PP`) REFUTE every pure query-DSL program and every pure input re-encoding, so any surviving polynomial functional must be non-relativizing; no such atom exists in `closure(Gamma62)` (`CROSSES = 0`, booked `INERTNESS-RelativizingQueryDesign62`). The negative result is scoped strictly: **no program of cost ≤ c in DSL62 agrees with `#SAT` on the tested ground with polynomial actions**, and says nothing about `#P` vs `FP`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma62)` beyond its own ground script/results and this paper. `CountFunctional62` and `PolyCountFromDec62` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and equivalence statements are published-statement / cslib-declaration / kernel-receipt anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `#P ⊆ FP^NP`, `PP ⊆ P^NP`, `P = NP ⇒ PP = P`, `PP = P`, or `#P ⊄ FP`, and does not assert that no polynomial-action exact counting functional exists outside this DSL closure and fixed budget. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0`, the INERTNESS booking, the RENAME booking and the OUT-OF-REACH verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exhaustive behavior-vector counts, per-formula mismatches, collision witnesses and cap refusals are finite integer facts.
