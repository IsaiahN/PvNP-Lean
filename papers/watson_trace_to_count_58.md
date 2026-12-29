# WATSON ROOM 58: trace-to-count information theorem (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified. Deliverables: this file plus `scripts/newmath_58_ground.py` and its exact output `scripts/newmath_58_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     if exact finite ground + the shadow test show that the full
             computation trace trace_D(phi) of a poly-time SAT decider D
             admits a poly-time f with f(trace_D(phi)) = #SAT(phi) on the
             declared domain, name the structural condition and its exact
             action price; if every partial-read decider in the declared
             bank yields exact trace-collision pairs with differing #SAT,
             and every full-read decider pays an exponential action count
             under circuit encoding, book the trace-insufficiency theorem
             with exact finite witnesses and the structural iff, leaving
             PEqNP_imp_PPEqP45 uninhabited (A != B: different acts, so the
             ground test was run). SUPPORT x REACHABILITY x NOVELTY is
             evaluated BEFORE minting; any zero factor books
             INERTNESS-<name>58 and mints NO candidate for that item.
HOURS:       one records-only derivation + one exact Python ground test
             (4.8421 s wall clock; 394,848 exact decider runs over all
             2^(2^n) formulas at n in {2,3,4} and 6 total decider codes;
             330 circuit runs over 55 instances x 6 codes at n in 4..8;
             200 exact collision witness pairs under a pre-declared cap;
             0 identity failures, 0 Lemma 58.1 failures, 0 structural-iff
             violations, 20 circuit trace-collision classes with differing
             counts and opposite majority). 0 Lean compiles, 0 wrapper
             calls, 0 kernel receipts.
PRIOR CASE:  HEAD 18553a74: p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF !=
             NP encCNF; Lemma 17.7 PP = P <=> #P = FP kernel-checked
             (50d8329c, e6417d03); papers/watson_algorithmic_method_53.md
             (CROSSES = 0, 20 trace-support and 20 diagonal collision groups
             with opposite majority, D_TABLE exact 55/55 only at 2^n actions,
             CodeUnroll53 165/220 counting mismatches);
             papers/watson_derandomization_55.md (CROSSES = 0, HitLaw vs
             MajLaw); papers/watson_short_proofs_54.md (CROSSES = 0);
             papers/circuit_angle_relativization.md (CROSSES = 0 across 9
             named candidates); papers/watson_candidate_46.md (3 candidates
             REFUTED; standing falsifier q > 2^(n-1) for relative-error
             approximation); papers/newmath_49.md (priced spec U49);
             Fortnow 2018 ("P = NP Need Not Give a SAT Algorithm");
             Beigel 1994 (P^{NP} != PP relativized); folklore oracle
             P^A = NP^A, PP^A != P^A.
ANALOGUE:    a stopwatch that records which locks the locksmith tried is not
             a scale that weighs every key in the shop (actors: a fixed
             polynomial-time SAT decider D / its ordered query-and-branch
             trace / the counted truth table; currency: desc_D [bits],
             desc_C [bits], trace_actions [actions], trace_steps [steps],
             trace_bits [bits], and count [count], all separate and never
             summed; anchor: exact integer Hamming weight over all 2^n
             assignments). Reading D's code changes what can be seen, not
             what D measured. Monty-Hall fractional coverage is search only
             ([B]).
LIMIT:       closure(Gamma58) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every finite-ground settlement below is a formal condition on
             this declared closure, the 6 explicit decider codes, and the
             fixed budget, never an impossibility theorem for arbitrary
             polynomial-size deciders or circuits. No crossing atom is
             supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_58_ground.py` and emitted verbatim into `scripts/newmath_58_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 exhaustive all-formula domain | `n ∈ {2,3,4}`; every truth table `T ∈ {0,1}^N`, `N = 2^n` (16, 256, 65536 formulas) | 65,808 formulas; 394,848 exact decider runs (6 codes x 65,808) |
| B2 explicit decider programs D | **6** total, all total SAT deciders on `{0,1}^N`: `D_FIRST`, `D_LAST`, `D_MID`, `D_FULL`, `D_DPLL_MEMO` (DPLL with memoization), `D_WITNESS` (witness output) | 6 used at every n; 0 decision-leg failures |
| B3 circuit-encoded instance families | `n ∈ {4,5,6,7,8}`; 3 named (`half`, `plus`, `minus`) + 8 fixed single-flip positions; ≤ 11 per n | 11 used at every n; 55 instances x 6 codes = 330 runs |
| B4 explicit witness pair cap | ≤ 200 explicit trace-collision pairs reported; exhaustive pair counts computed exactly for all `2^N` formulas by integer arithmetic | 200 emitted, `witness_integrity = true`; exact `diff_count_pairs` reported per cell |
| B5 fixed action bars | `q_TT(N) = 8*N + 32` [actions] (truth-table encoding, input length `N`); `q_CIRC(descC) = 8*descC + 32` [actions] (circuit encoding, carried room-46/53/54 bar) | 394,848 exhaustive and 330 circuit runs all inside both bars; bar passage on `n ≤ 8` booked as NOT a polynomial action law (R4) |
| B6 wall-clock cap | 300 s, hard abort -> `BUDGET_ABORTED` + refusal booked | 4.8421 s, `status = OK`, `budget_aborted = false` |
| B7(i) identity tolerance | **0** failures allowed, exact integer bitmask arithmetic | 0 decision failures on 394,848 + 330 runs; 0 failures on 200 witness-pair identities |
| B7(ii) Lemma 58.1 / structural-iff tolerance | **0** failures allowed; ≤ 2000 unqueried-coordinate flip checks per `(n, decider)` cell | 9,072 direct flip checks, 0 failures; 18/18 cells satisfy the structural iff |
| B7(iii) precision | strict majority `2^n < 2 * count` at `count ∈ {2^(n-1)-1, 2^(n-1), 2^(n-1)+1}`; additive precision `< 1` | held |
| B7(iv) refusals booked before the run | R1 decision-output-only / black-box reading REFUTED by S1/S2; R2 trace collision refutes every `f` for that D; R3 full truth-table read determines count on TT encoding but is exponential in circuit description; R4 passing `q_CIRC` at `n ≤ 8` is NOT a polynomial action law; R5 finite ground is not an asymptotic theorem or kernel receipt; R6 restricted-decider success is not general M1; R7 no sliderule re-widening; R8 no P = NP / P != NP claim | all enforced |
| B7(v) six separate prices | `desc_D` [bits], `desc_C` [bits], `trace_actions` [actions], `trace_steps` [steps], `trace_bits` [bits], `count` [count] reported separately, **never summed** (Fig 12 :125-126) | held apart |
| B7(vi) claim boundary | no P = NP claim, no P != NP claim | held |

**Code-defect disclosures at identical budget ([A]).** Before the first results JSON was emitted, two script defects were corrected at **identical budget, identical decider codes, identical instance families, identical bars, identical caps, identical tolerances**: (1) the initial `D_DPLL_MEMO` body carried an unused `solve` helper with an unbounded `key_idx` event tag alongside the active `solve`; the dead helper was removed so every event stays in the declared finite alphabet `2N + n + min(idx, 15)`; (2) the initial witness-extraction loop rescanned all `2^N` truth tables per collision class and gated the `per_T_cache` by the lemma-check cap, which would have been superquadratic at `n = 4` and starved witness generation; it was replaced by one-pass per-count representatives recorded during the single exhaustive sweep, with the lemma-check cap applied only to direct flip checks. No `n`, decider code, cap, `q` coefficient, or tolerance was widened or re-dialed.

**Fixed trace notion (declared before the run, emitted in `BUDGET["trace_event_encoding"]`).** On input truth table `T` of length `N = 2^n` (bit `i` = `T[i]`), a decider emits an ordered event sequence over the alphabet:

- `2*i + T[i]` for a coordinate query at `i ∈ {0,...,N-1}`;
- `2*N + v` for a DPLL split on variable `v ∈ {0,...,n-1}`;
- `2*N + n + k` (`k ≤ 15`) for a memo hit on a canonical subproblem ordinal;

and the full trace is `trace_D(T) = (decision_bit, witness_or_minus1, event_tuple)`. `Q_D(T) = {i : some event 2*i + b occurs}` is the queried coordinate set. `trace_actions = |Q_D(T)|`, `trace_steps = |event_tuple|`, and `trace_bits = trace_steps * (1 + max(ceil(log2 N), ceil(log2(n+16)))) + 1 + (ceil(log2(N+1)) if D outputs a witness else 0)`. Every one of the six decider codes reads `T` **only** through `qry(i)`, so every bit of information D obtains is recorded in the trace.

- **[B] Monty-Hall fractional coverage.** The 8 single-flip positions per n, the 200-pair witness bank, and the 2000-cell lemma check cap are fixed search/selection diagnostics used to locate discriminating instances, not proof obligations and not receipts. All settlements below are discharged by exact exhaustive trace-class quotients over **all** `2^N` formulas at `n ≤ 4`, exact integer pair counts, exact collision witnesses, or verbatim published theorem statements.
- **[C] Two independent moves (unbundle-vs-import) when a compound residue is actually two named errors.** The compound residue "recover #SAT from a polynomial-time SAT decider's trace" splits into three readings and two named errors with different currencies, separated before minting:
  1. **M1 (open, non-relativizing upper-bound bond):** `PEqNP40 → PPEqP43`, i.e. `CircuitSAT ∈ P (encCircuit 1) ⇒ MajCircuitSAT ∈ P (encCircuit 1)` at additive precision `< 1` at exact half. Room 58 tests the *information-theoretic trace-to-count* question inside M1.
  2. **M2 (settled, relativizing hub):** `PP = P ⇔ #P = FP` (Arora-Barak Lemma 17.7; kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). **IMPORTED**, never re-derived, never counted as traction on M1.
  3. **Three independent readings of `f`:** **(a)** decision-output-only (`f(D(phi))`, or any polynomial-many black-box query strategy); **(b)** full computation trace (`f(trace_D(phi))` for a fixed explicit code D); **(c)** code plus trace (`f(⟨D⟩, trace_D(phi))`). UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE imports M2 and books the absence of a crossing atom in `closure(Gamma58)`.
  4. **Second unbundling inside (b): formula encoding.** Truth-table encoding `TT` (input length `N = 2^n`) and circuit encoding `CIRC` (input length `descC = Θ(n)` on the named family) carry different action prices and different verdicts: full coordinate read is polynomial on `TT` and exponential on `CIRC`.
- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma58)` = `closure(Gamma55)` (`18553a74`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/watson_candidate_46.md`, `papers/watson_algorithmic_method_53.md`, `papers/watson_short_proofs_54.md`, `papers/watson_derandomization_55.md`, `papers/newmath_49.md`, `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50/51/53/54/55 ground scripts and results) + this room's `scripts/newmath_58_ground.py`, `scripts/newmath_58_ground_results.json`, `papers/watson_trace_to_count_58.md`, and the published statements cited in §0. Outside `closure(Gamma58)` the universe is **unclosed and a compound of infinity**: all polynomial-size circuit families, all decider programs, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", or "CROSSES = 0" below is a formal condition on this declared closure and fixed budget, never a mathematical impossibility theorem outside it.
- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact venue/page/URL; finite-ground identities anchor to exact integer Hamming weights, exhaustive trace-class quotients, exact diff-count pair counts, and exact collision tuples in `scripts/newmath_58_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting; three-way separation per [C])

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement in `papers/circuit_angle_relativization.md` §6.1/6.2 reported, never averaged) | **REFUTES reading (a)** decision-output-only and every black-box query strategy. Does **NOT** refute (b) or (c) a priori: a trace is a code-level object, and an oracle has no accessible computation trace. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count (reading (a)); leaves (b)/(c) standing for the shadow test. Published theorem statement. |
| **S3 Fortnow 2018** | For every deterministic TM `M`, there is `A` with `P^A = NP^A` such that `M^A` either fails to compute `SAT^A` on all inputs or takes exponential time ("P = NP Need Not Give a SAT Algorithm", `blog.computationalcomplexity.org`, 2018-11-01) | **SUPPORTS** the necessity of code-level reasoning even to pin down a fixed SAT algorithm; does **NOT** supply a decision-to-counting bond. Published theorem statement. |
| **S4 M2 kernel hub** | `PP = P ⇔ #P = FP` (Arora-Barak Lemma 17.7; `FrontierTierC42`/`FrontierTierC43` at `50d8329c`/`e6417d03`) | **IMPORTED.** Gives the exact consequence: for a polynomial-time D on circuit-encoded SAT, a polynomial-time `f` with `f ∘ trace_D = #SAT` puts `#SAT ∈ FP`, hence `PP = P`. Conversely `PP = P` supplies `#P = FP` and hence such a pair. So (b)/(c) for general circuits is **equivalent** to the open `PP = P` bond, not refuted by S1/S2 and not supplied by any atom in `closure(Gamma58)`. |
| **S5 standing falsifier** | `papers/watson_candidate_46.md` §4.5: multiplicative approximation with denominator `q` at `count = 2^(n-1)` needs `q > 2^(n-1)` for additive error `< 1` | **IMPORTED**, excludes relative-error search-to-count as exact trace-to-count. In-repo receipt + cslib `SharpP.exists_deterministic_approxCount_of_NP_subset_P`. |

**Three-way shadow-test verdict (shape-defining):**

- **(a) Decision-output-only reading: REFUTED.** S1/S2 kill every relativizing query strategy; exact finite witnesses in §S5.1 (e.g. `half` count `2^(n-1)` vs `plus` count `2^(n-1)+1`, both decision `1`) kill even an unrestricted `f(D(phi))`.
- **(b) Full computation-trace reading: NOT KILLED A PRIORI, SETTLED BY EXACT GROUND.** A fixed code D exposes a finite, inspectable trace; the oracle barrier has no trace to speak of. Ground §S5.2-S5.4 refutes `f ∘ trace_D = #SAT` on 4 of 6 declared decider codes by exact collisions (so no function at all, polynomial-time or not, works for those D), and on the 2 full-read codes by the exponential action price under circuit encoding.
- **(c) Code-plus-trace reading: NOT KILLED A PRIORI, SETTLED BY EXACT GROUND.** For a fixed D, `⟨D⟩` is constant across instances, so every exact trace-collision pair in §S5.3 also refutes `f(⟨D⟩, trace_D(phi)) = #SAT(phi)`. Asymptotically, existence for a poly-time D on circuits is equivalent to `#P = FP` ⇔ `PP = P` by S4; no atom in `closure(Gamma58)` supplies it.

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** (a) a fixed polynomial-time SAT decider code D, (b) its computation trace `trace_D(phi)` on a formula phi, (c) a polynomial-time map `f` with `f(trace_D(phi)) = #SAT(phi)` for every phi. Symmetry: D, its trace, and the counted formula are NOT interchangeable (Fig 9 :60); scale: uniform `poly(|phi|)` action law over arbitrary polynomial-size circuits, not a finite family and not an oracle transcript.
- **Trace / decider-code domain:** actors = 6 explicit total SAT decider codes `D_FIRST`, `D_LAST`, `D_MID`, `D_FULL`, `D_DPLL_MEMO`, `D_WITNESS`; currency = `desc_D` [bits], `trace_actions` [actions], `trace_steps` [steps], `trace_bits` [bits], never summed; anchor = exact deterministic execution in `scripts/newmath_58_ground.py`.
- **Truth-table formula domain:** actors = all `2^N` exact truth tables `T ∈ {0,1}^N` at `N ∈ {4,8,16}`; currency = exact Hamming weight `count = popcount(T)` [count], strict majority `2*count > N`; anchor = exhaustive trace-class quotient by integer equality.
- **Circuit-count domain:** actors = `half`, `plus`, `minus`, `flip(x*)` truth tables; currency = exact `count`, `desc_C` [bits], `q_CIRC` [actions], `trace_actions`, `trace_bits`, `count`; anchor = exact bitmask arithmetic (room-53/54 `desc_C` convention).
- **Barrier domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}`, `#P, FP, PP, P`; currency = oracle queries + time; anchor = published statements S1-S3 and kernel hub S4.
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] into readings (a)/(b)/(c), M1 vs M2, TT vs CIRC encoding, and six separate prices. Dependency order (Fig 3 :20-23): shadow test -> fixed budget -> exhaustive trace-class quotient -> exact collision witnesses -> structural theorem -> settlement -> Lean-shape specification. A claim about asymptotic M1 read below the finite-ground break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION.** Is there a polynomial-time function `f` such that `f(trace_D(phi)) = #SAT(phi)` for every formula phi, where `trace_D` is the computation trace of a given polynomial-time SAT decider D? Do D's traces carry enough information to determine the exact count, or do there exist exact trace-collision pairs (phi, psi with `trace_D(phi) = trace_D(psi)` but `#SAT(phi) != #SAT(psi)`)? Name either a trace-insufficiency theorem with exact finite witnesses or the structural condition under which a trace determines the count.

In effect terms: `trace_D` is a polynomial-time computable function of phi whenever D is; the question asks whether `#SAT` factors through `trace_D` via a polynomial-time `f`. Three answers are possible and the ground separates them:

1. **No function at all factors `#SAT` through `trace_D`** (exact trace collisions with differing counts). This is the strongest possible finite refusal and is what §S5.2-S5.4 establish for `D_FIRST`, `D_LAST`, `D_MID`, `D_WITNESS` on both the exhaustive truth-table domain and the circuit families.
2. **`#SAT` factors through `trace_D` via a poly-time `f` on the declared domain** (full-read deciders on TT encoding: `D_FULL`, `D_DPLL_MEMO`), but the trace action count is `N = 2^n`, exponential in circuit description.
3. **General circuit encoding:** existence of such a pair (D, f) is equivalent by S4 to `#SAT ∈ FP` ⇔ `PP = P`; no atom in `closure(Gamma58)` supplies it and no impossibility outside the declared bank is claimed.

**Shape as an ordinary bound term (`SHAPE58`, Fig 5 :65-66):** slots = `(D : code of a poly-time SAT decider, trace_D : its ordered query-and-branch trace, f : poly-time count reader)`; bond = `⇒` (non-relativizing trace-to-count production, `⇒` not `→`, since a relativizing reading is killed by S1); falsifiers = S1/S2 for (a), exact trace-collision pairs with differing counts for (b)/(c), and `q_CIRC` action-law failure for full-read deciders; prices = `desc_D` [bits], `desc_C` [bits], `trace_actions` [actions], `trace_steps` [steps], `trace_bits` [bits], `count` [count], never summed; exact ground witnesses = `D_FIRST(n=4)` on `half` vs `flip_3` with identical trace `(1, -1, (0, 3))`, counts `8` vs `9`, and `D_LAST(n=8)` on `plus` vs `minus` with identical trace `(1, -1, (510, 509))`, counts `129` vs `127`, opposite majority. Bound before the run; it accrues a residual like any other term.

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism / reading | ROUTE kind | reason (residual shape) |
|---|---|---|
| (a) decision-output-only / black-box query strategy (`SelfReduceDPLL46` C1) | **REFUTED** (not minted) | S1/S2 shadow test + exact `half`/`plus` same-decision differing-count witnesses; `INERTNESS-DecisionOutputOnly58` (NOVELTY = 0) |
| re-run of room 53's `TraceSupportCount53` / `D_TABLE` / `CodeUnroll53` / `CodeTableRead53` on 55 instances | **TRANSFERRED** (already settled, not minted) | novelty relative to `papers/watson_algorithmic_method_53.md` fails; `INERTNESS-Room53Relabel58` (NOVELTY = 0) |
| oracle-accessible "trace" | **REFUTED** / inert (not minted) | an oracle has no accessible computation trace; `INERTNESS-BlackBoxTraceOracle58` (SUPPORT = 0 for code-level trace, NOVELTY = 0 as a black-box relabel) |
| **M58-A `TraceFiberRefinement58`** (b): general structural iff for trace-to-count information on all `2^N` formulas | **NOVEL** (mint) | exhaustive trace-class quotient and exact structural characterization are absent from room 53; settled by exact ground |
| **M58-B `StructuredTraceCount58`** (b): DPLL-with-memoization and witness-outputting deciders | **NOVEL** (mint) | room 53 tested no structured decider; exact finite comparison of collision structure and trace-bit price |
| **M58-C `CodePlusTraceReader58`** (c): fixed code plus full trace, and its exact equivalence to `PP = P` on circuits | **NOVEL** (mint) | room 53's code-unroll and code-table are code-only; this room separates code-plus-trace information from code-only compilation |

## S3 - MINT (step 3): SUPPORT x REACHABILITY x NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>58` and mints NO candidate for that item. REACHABILITY = 1 means the exact test is executable inside the fixed budget (house convention of rooms 53-55); SUPPORT = 1 means at least one concrete atom/receipt; NOVELTY = 1 means not a relabeling of room 53's named candidates or C1-C9. MDL bargain: `cost(φ)` charges `desc_D` bits and `trace_actions`/`trace_steps` actions separately (Fig 12 :125-126); `cost(R)` is the unattached non-relativizing trace-to-count bond; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT | REACHABILITY | NOVELTY | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-DecisionOutputOnly58** (reading (a)) | 1 - room 46 `SelfReduceDPLL46`; S1/S2; exact `half`/`plus` same-decision witnesses | 1 - 5 n x 3 counts | **0** - verbatim relabel of `circuit_angle_relativization.md` C1 / room 46 C1 / room 53 `INERTNESS-BlackBoxCount53` | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY; reading REFUTED) |
| **INERTNESS-BlackBoxTraceOracle58** | **0** for code-level trace (an oracle supplies decision bits, not a computation trace) | 1 - S1/S2 | **0** - black-box relabel | **0** | **INERTNESS: mint NO candidate** (zero factors = SUPPORT and NOVELTY) |
| **INERTNESS-Room53Relabel58** | 1 - room 53 receipts | 1 - 55 instances | **0** - re-runs `TraceSupportCount53`/`D_TABLE` on 4 of the same codes | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY) |
| **M58-A `TraceFiberRefinement58`** | 1 - Fortnow 2018 (non-relativization necessity); S1 non-kill of (b); Lemma 58.1 proof; `M2` kernel hub | 1 - exhaustive 18 cells, 394,848 runs, 0 structural-iff violations | 1 - room 53 sampled 4 codes x 11 instances with named readouts; no exhaustive `2^N` trace-class quotient, no iff theorem, no exact diff-count pair count | **1** | MINT |
| **M58-B `StructuredTraceCount58`** | 1 - explicit total codes `D_DPLL_MEMO` and `D_WITNESS`; room 53/55 structured-decider question | 1 - 18 exhaustive cells + 330 circuit runs; action/bit price separated | 1 - room 53 had no DPLL-with-memoization and no witness-outputting decider, and no collision-structure comparison | **1** | MINT |
| **M58-C `CodePlusTraceReader58`** | 1 - M2 kernel receipts `50d8329c`/`e6417d03`; S1/S2 non-kill of (c) | 1 - 200 exact collision pairs with `trace_equal = true`; exact `#P = FP ⇔ PP = P` consequence | 1 - room 53's `CodeUnroll53`/`CodeTableRead53` are code-only; code-plus-trace reading and its class-level equivalence are new here | **1** | MINT |

**Product verdict before minting:** 3 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1` and are minted below; 3 baselines have product `0` and are booked as `INERTNESS-<name>58` with no candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_58_ground.py`; exact output `scripts/newmath_58_ground_results.json`; Python arbitrary-precision integer arithmetic, 4.8421 s, `status = OK`, `budget_aborted = false`, `identity_failures = 0`, `lemma_58_1_total_failures = 0`, `structural_iff_violations = 0`. All 394,848 exhaustive runs and 330 circuit runs are inside both declared action bars.

### S5.0 Exact theoretical statements proved and verified (finite, no asymptotics)

**Lemma 58.1 (unqueried-coordinate collision, exact).** Let D be any deterministic decider on truth-table input `T ∈ {0,1}^N` whose trace records every queried coordinate `i` together with the read bit `T[i]` and whose next action depends only on the event history and queried bits. If `i ∉ Q_D(T)`, then `T' = T ⊕ 2^i` satisfies `trace_D(T') = trace_D(T)` and `#SAT(T') = #SAT(T) ± 1`.

*Proof.* By induction over the execution of D on T: every event emitted so far depends only on prior events and on values `T[j]` for `j ∈ Q_D(T)`. Since `i` is never queried on T's run, all these values are unchanged on `T'`, so D emits the identical next event and never queries `i`; the final decision and optional witness are identical. `#SAT` is `popcount(T)`, which changes by exactly 1 when bit `i` flips. ∎

**Theorem 58.2 (structural characterization, exact iff).** On the full truth-table domain `Ω_N = {0,1}^N` with the declared `(index, bit)`-event trace, for any deterministic D the following are equivalent:

1. there exists a function `f : trace_D(Ω_N) → ℕ` with `f(trace_D(T)) = #SAT(T)` for all `T ∈ Ω_N`;
2. `trace_D` classes refine `#SAT` fibers: `∀T,T' ∈ Ω_N, trace_D(T) = trace_D(T') ⇒ #SAT(T) = #SAT(T')`;
3. `Q_D(T) = {0,...,N-1}` for every `T ∈ Ω_N`.

*Proof.* (1) ⇔ (2) is the definition of factoring through a map. (2) ⇒ (3): contrapositive of Lemma 58.1 (if any coordinate is unqueried, a single-bit flip produces a count-differing collision). (3) ⇒ (1): the ordered query events list every `i` with its bit `T[i]`, hence `T` is recoverable from `trace_D(T)` and `f` = sum of recorded bits, computable in `O(trace_bits)` time. ∎

**Corollary 58.3 (price of trace determination; encoding unbundling per [C]).** By Theorem 58.2, any trace-to-count reader on `Ω_N` requires at least `N` query actions and `N*(1 + ceil(log2 N))` trace bits. Under `TT` encoding (input length `N`), `D_FULL` attains this with `N` actions, so a poly-time `f` exists there. Under `CIRC` encoding with `descC = Θ(n)` on the declared circuit families, `N = 2^n` is exponential in `descC`, so no polynomial action law follows from full read. **General circuit statement:** for a poly-time D on circuit-encoded SAT, existence of a poly-time `f` with `f ∘ trace_D = #SAT` is equivalent (modulo imported M2) to `#SAT ∈ FP` ⇔ `PP = P`; S1/S2 do not refute it, and no atom in `closure(Gamma58)` supplies it. This is not a P = NP or P != NP claim.

### S5.1 Reading (a): decision-output-only refutation (exact finite witnesses)

All 55 declared circuit instances are satisfiable, so `D(phi) = 1` for every decider in the bank, while `#SAT` takes three distinct values at every n:

| n | `2^n` | counts under decision `1` | exact pair: same decision, differing count | majority pair: same decision, opposite majority |
|---|---|---|---|---|
| 4 | 16 | 7, 8, 9 | `half` (8) vs `plus` (9), Δ = 1 | `plus` (TRUE) vs `minus` (FALSE) |
| 5 | 32 | 15, 16, 17 | `half` (16) vs `plus` (17), Δ = 1 | `plus` (TRUE) vs `minus` (FALSE) |
| 6 | 64 | 31, 32, 33 | `half` (32) vs `plus` (33), Δ = 1 | `plus` (TRUE) vs `minus` (FALSE) |
| 7 | 128 | 63, 64, 65 | `half` (64) vs `plus` (65), Δ = 1 | `plus` (TRUE) vs `minus` (FALSE) |
| 8 | 256 | 127, 128, 129 | `half` (128) vs `plus` (129), Δ = 1 | `plus` (TRUE) vs `minus` (FALSE) |

Combined with S1/S2, reading (a) is REFUTED and booked `INERTNESS-DecisionOutputOnly58` (NOVELTY = 0). Monty-Hall single-flip search ([B]) located these pairs; the witness is the exact integer count identity, not the search fraction.

### S5.2 M58-A `TraceFiberRefinement58`: exhaustive trace-class quotient over ALL formulas at n in {2,3,4}

For each `(n, decider)` cell, the script executes D on **every** `T ∈ {0,1}^N` (16 / 256 / 65536 formulas), groups by exact `trace_D(T)`, and computes `diff_count_pairs = Σ_classes [C(|class|,2) − Σ_c C(|class_c|,2)]` by exact integer arithmetic (no pair enumeration). `structural_iff_holds` tests `(diff_count_pairs = 0) ⇔ (every T has Q_D(T) = {0,...,N-1})`.

| n | decider | `trace_classes` | collision classes | diff-count classes | exact diff-count pairs | max count spread | full-read formulas | `trace_actions` min..max | `trace_bits` min..max | Lemma 58.1 checks / failures | iff |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 2 | `D_FIRST`/`D_LAST`/`D_MID`/`D_WITNESS` | 5 each | 3 | 3 | 28 | 3 | 2 / 16 | 1..4 | 7..25 (`D_WITNESS`: 10..28) | 14 / 0 | TRUE |
| 2 | `D_FULL` | 16 | 0 | 0 | 0 | 0 | 16 / 16 | 4..4 | 25..25 | 0 / 0 | TRUE |
| 2 | `D_DPLL_MEMO` | 16 | 0 | 0 | 0 | 0 | 16 / 16 | 4..4 | 55..103 | 0 / 0 | TRUE |
| 3 | `D_FIRST`/`D_LAST`/`D_MID`/`D_WITNESS` | 9 each | 7 | 7 | 8,569 | 7 | 2 / 256 | 1..8 | 7..49 (`D_WITNESS`: 11..53) | 254 / 0 | TRUE |
| 3 | `D_FULL` | 256 | 0 | 0 | 0 | 0 | 256 / 256 | 8..8 | 49..49 | 0 / 0 | TRUE |
| 3 | `D_DPLL_MEMO` | 256 | 0 | 0 | 0 | 0 | 256 / 256 | 8..8 | 109..223 | 0 / 0 | TRUE |
| 4 | `D_FIRST`/`D_LAST`/`D_MID`/`D_WITNESS` | 17 each | 15 | 15 | 611,180,252 | 15 | 2 / 65536 | 1..16 | 7..97 (`D_WITNESS`: 12..102) | 2000 / 0 | TRUE |
| 4 | `D_FULL` | 65536 | 0 | 0 | 0 | 0 | 65536 / 65536 | 16..16 | 97..97 | 0 / 0 | TRUE |
| 4 | `D_DPLL_MEMO` | 65536 | 0 | 0 | 0 | 0 | 65536 / 65536 | 16..16 | 211..439 | 0 / 0 | TRUE |

**Exact finite witnesses (from the 200-pair bank, `witness_integrity = true`, 102 of 200 with opposite strict majority, max `count_delta = 7`).** Smallest exact instance: `n = 2`, `D_FIRST`, `phi_T = 1` (`#SAT = 1`), `psi_T = 3` (`#SAT = 2`), identical trace `(1, -1, (0,))`, `trace_actions = 1`, `trace_bits = 7`, decision `1` for both. This is Lemma 58.1 with `Q_D(1) = {0}` and unqueried `i = 1`.

**Settlement M58-A:** SURVIVES-FINITE as the exact trace-insufficiency theorem (Lemma 58.1 + Theorem 58.2, 18/18 cells, 0 violations) and as the exact structural condition; REFUTED as any uniform polynomial trace-to-count construction on circuit-encoded SAT inside `closure(Gamma58)` (4 collision deciders refuted outright; 2 full-read deciders priced out of a polynomial action law by Corollary 58.3). The 12 collision cells account for 2,444,721,008 exact diff-count pairs at `n = 4` alone (4 x 611,180,252), plus 4 x 8,569 at `n = 3` and 4 x 28 at `n = 2` (2,444,755,396 total).

### S5.3 M58-B `StructuredTraceCount58`: DPLL-with-memoization and witness-outputting deciders

| structured decider | behavior on the exhaustive domain | collision structure | exact price at `n = 4` (`half`) |
|---|---|---|---|
| `D_WITNESS` (outputs first satisfying assignment in trace) | reads prefix up to first `1`; emits `(decision, witness, events)` | **collisions survive unchanged**: same 17 classes, 15 diff-count classes, 611,180,252 diff-count pairs at `n = 4`; adding the witness to the trace adds 5 bits (`trace_bits` 12..102 vs 7..97 for `D_FIRST`) but does not split classes with the same first witness | 2 actions, 2 steps, 18 bits, `Q_D = {0,1}`, `full_query_read = false` |
| `D_DPLL_MEMO` (DPLL on canonical restricted subtables with memoization) | eagerly materializes each subtable by reading all coordinates consistent with the current assignment; memoizes `(free_vars, subtable)` and emits split and memo-hit events | **no collisions**: 16 / 256 / 65536 singleton trace classes, `diff_count_pairs = 0` at all n, because subtable materialization forces `Q_D(T) = [N]` on every T; collision-freedom is bought by full read, not by memoization | 16 actions, 36 steps, 217 bits (`trace_bits` 211..439), `full_query_read = true` |

**Settlement M58-B:** witness output is REFUTED as a collision eliminator (exact same collision counts as `D_FIRST` at 5 extra bits); eager-subtable DPLL-with-memoization SURVIVES-FINITE as a collision-free trace-to-count reader on the declared TT domain by Theorem 58.2, at `≥ N` actions and up to 439 trace bits at `n = 4`, and is REFUTED as a polynomial action law under circuit encoding (R3/R4). No structured decider in the declared bank supplies a sub-`2^n` trace reader on circuit-encoded formulas.

### S5.4 Circuit-encoded families and exact code-plus-trace collision witnesses (readings (b)/(c))

Exact trace-equivalence classes across the 55 circuit instances (11 per n x 5 n x 6 codes = 330 runs): **60 collision classes, 20 with differing `#SAT`, 20 with opposite strict majority** (4 colliding deciders x 5 n; `D_FULL` and `D_DPLL_MEMO` collision-free on this family). Exact witness pairs, with trace tuples written in the declared encoding:

| n | decider | phi vs psi | `#SAT(phi)` vs `#SAT(psi)` | majority | identical `trace_D` | `trace_actions` | `trace_bits` |
|---|---|---|---|---|---|---|---|
| 4 | `D_FIRST` | `half` vs `flip_3` | 8 vs 9 | FALSE vs TRUE | `(1, -1, (0, 3))` | 2 / 2 | 13 / 13 |
| 4 | `D_WITNESS` | `half` vs `flip_3` | 8 vs 9 | FALSE vs TRUE | `(1, 1, (0, 3))` | 2 / 2 | 18 / 18 |
| 8 | `D_LAST` | `plus` vs `minus` | 129 vs 127 | TRUE vs FALSE | `(1, -1, (510, 509))` | 2 / 2 | 19 / 19 |
| 8 | `D_MID` | `half` vs `plus` | 128 vs 129 | FALSE vs TRUE | `(1, -1, (257,))` | 1 / 1 | 10 / 10 |

Full 20-class table is in `scripts/newmath_58_ground_results.json` under `circuit_trace_collision_classes`; every class lists its exact members, counts, and majority bits.

**Action/bit separation at `half` (n = 4 and n = 8), never summed:**

| n | `desc_C` [bits] | `q_CIRC` [actions] | `q_TT` [actions] | decider | `desc_D` [bits] | `trace_actions` [actions] | `trace_steps` [steps] | `trace_bits` [bits] | `full_query_read` |
|---|---|---|---|---|---|---|---|---|---|
| 4 | 30 | 272 | 160 | `D_FIRST` | 24 | 2 | 2 | 13 | false |
| 4 | 30 | 272 | 160 | `D_MID` | 24 | 1 | 1 | 7 | false |
| 4 | 30 | 272 | 160 | `D_FULL` | 24 | 16 | 16 | 97 | true |
| 4 | 30 | 272 | 160 | `D_DPLL_MEMO` | 40 | 16 | 36 | 217 | true |
| 4 | 30 | 272 | 160 | `D_WITNESS` | 24 | 2 | 2 | 18 | false |
| 8 | 80 | 672 | 2080 | `D_FIRST` | 36 | 2 | 2 | 19 | false |
| 8 | 80 | 672 | 2080 | `D_MID` | 36 | 1 | 1 | 10 | false |
| 8 | 80 | 672 | 2080 | `D_FULL` | 36 | 256 | 256 | 2305 | true |
| 8 | 80 | 672 | 2080 | `D_DPLL_MEMO` | 60 | 256 | 520 | 4681 | true |
| 8 | 80 | 672 | 2080 | `D_WITNESS` | 36 | 2 | 2 | 28 | false |

All 330 circuit runs satisfy `trace_actions ≤ q_CIRC` and `≤ q_TT` inside the declared `n ≤ 8` budget. **Refusal R4 is booked before any reading of these numbers:** passing `q_CIRC` at `n ≤ 8` is NOT a polynomial action law, because `desc_C = Θ(n)` while `D_FULL`/`D_DPLL_MEMO` require `2^n` actions (`16 -> 256` between n = 4 and n = 8 as `desc_C` grows `30 -> 80`). The bar's numerical passage at small n is a filter result, not a witness (Fig 9 :60).

**Settlement M58-C:** REFUTED on every collision pair in §S5.3/§S5.4 (fixed `⟨D⟩` is constant, so `f(⟨D⟩, trace_D(phi)) = f(⟨D⟩, trace_D(psi))`); OUT-OF-REACH for a general polynomial-time D on circuit-encoded formulas, where by S4 the required bond is equivalent to `PP = P` and has no inhabitant in `closure(Gamma58)`. `CROSSES = 0`.

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

Round trip: class-level `PEqNP40 → PPEqP43` -> trace-to-count reader `f ∘ trace_D = #SAT` -> exhaustive `2^N` trace-class quotient -> exact collision and full-read price receipts -> back to class level. The trip is **not reversible**: `R_T = gap(x, (T_E ∘ T_A)(x))` is the entire non-relativizing trace-to-count bond. Every finite candidate round-trips its own arithmetic correctly (394,848 exact decider runs, 0 decision failures, 0 Lemma 58.1 failures, 0 structural-iff violations, 200 verified witness pairs) while failing to round-trip the *uniform polynomial action law* or the *fiber-refinement obligation* for circuit-encoded formulas. **PROMOTE: 0 candidates promoted to a crossing; 0 kernel receipts.**

## S7 - Step 7: SEARCHED -> INWARD -> OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a trace-to-count atom already in `closure(Gamma58)` and unfound? NO: `papers/watson_algorithmic_method_53.md` killed 4 code-inspection candidates with CROSSES = 0 (`D_TABLE` exact 55/55 only at `2^n` actions; 20 trace-support and 20 diagonal collision groups with opposite majority); `papers/circuit_angle_relativization.md` audited 9 named receipts with CROSSES = 0; `papers/watson_candidate_46.md`, `papers/watson_short_proofs_54.md`, and `papers/watson_derandomization_55.md` all left `PEqNP_imp_PPEqP45` uninhabited; `tierc_45` left `hPP` uninhabited. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the trace-to-count residual to exact numerals: Lemma 58.1's one-bit flip collision; Theorem 58.2's exact iff `Q_D(T) = [N]` on every T; 611,180,252 exact diff-count pairs at `n = 4` for each of 4 partial-read deciders; `trace_actions = 1..2` and `trace_bits = 7..28` on circuit witnesses that flip the strict-majority bit; `trace_actions = 256` and `trace_bits = 2305`/`4681` for the two full-read deciders at `n = 8`. New named measurement: **TCF (Trace Class Fiber excess)**: `diff_count_pairs` is the exact number of unordered instance pairs on which no function `f` (polynomial-time or otherwise) can recover `#SAT` from `trace_D`; `TCF = 0` iff trace classes refine count fibers. This is an exact statement on the declared closure, not an impossibility theorem outside it.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a non-relativizing polynomial-time decider D whose computation trace refines the `#SAT` fibers at a polynomial action price over arbitrary polynomial-size circuits", equivalently (by S4) a polynomial-time exact counter for `#SAT`. Source gate: published theorem with exact statement; must fail under S1/S2 if relativized; must not be a relative-error approximation, a finite-family table, a full truth-table tabulation, or a hardness assumption unsupplied by `P = NP`. **0 atoms imported into `closure(Gamma58)` by this room** (Fortnow 2018, Beigel 1994, the folklore oracle, and Arora-Barak Lemma 17.7 are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: three zero-factor inertness bookings and three named settlements were ADDED, so the reach falls by their standing to be composed over (nothing is deleted; `THE_FORMULA.md` :34-35). The residual narrows from "does D's trace determine the exact count?" to "the exact Lean-shape specification in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving finite legs and the uninhabited bond)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite leg (M58-A/M58-B exact finite theorems; finite ground only, no crossing):**
```
-- Trace class fiber refinement (general structural condition, any domain Ω)
def TraceDeterminesCount {α β : Type} (tr : α → β) (cnt : α → ℕ) : Prop :=
  ∀ x y : α, tr x = tr y → cnt x = cnt y

def FactorsThroughCount {α β : Type} (tr : α → β) (cnt : α → ℕ) : Prop :=
  ∃ f : β → ℕ, ∀ x : α, f (tr x) = cnt x

theorem factors_iff_trace_determines_count {α β : Type} (tr : α → β) (cnt : α → ℕ) :
    FactorsThroughCount tr cnt ↔ TraceDeterminesCount tr cnt := by
  constructor
  · intro ⟨f, hf⟩ x y hxy
    rw [← hf x, ← hf y, hxy]
  · intro h
    refine ⟨fun b => if hx : ∃ x, tr x = b then cnt (Classical.choose hx) else 0, ?_⟩
    intro x
    let hx : ∃ y, tr y = tr x := ⟨x, rfl⟩
    rw [dif_pos hx]
    exact h (Classical.choose hx) x (Classical.choose_spec hx)

-- Exact trace-collision lemma on Ω_N = {0,1}^N (bit i of T is phi(x_i))
-- Trace (D T) = (decision, witness_or_none, ordered (Fin N × Bool) query events).
def Queried {N : ℕ} (tr : Bool × Option (Fin N) × List (Fin N × Bool)) : Finset (Fin N) :=
  tr.2.2.foldl (fun s e => insert e.1 s) ∅

def CountTT {N : ℕ} (T : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun x => T x = true)).card

-- Required structural hypothesis: D is query-deterministic, i.e. its next
-- event and final output depend only on the history and previously read bits.
def QueryDeterministic {N : ℕ}
    (D : (Fin N → Bool) → Bool × Option (Fin N) × List (Fin N × Bool)) : Prop :=
  ∀ T T' : Fin N → Bool,
    (∀ i ∈ Queried (D T), T i = T' i) → D T = D T'

theorem unqueried_flip_trace_collision {N : ℕ}
    (D : (Fin N → Bool) → Bool × Option (Fin N) × List (Fin N × Bool))
    (hD : QueryDeterministic D)
    (T : Fin N → Bool) (i : Fin N)
    (hnot : i ∉ Queried (D T)) :
    D (Function.update T i (!(T i))) = D T ∧
      CountTT (Function.update T i (!(T i))) ≠ CountTT T
-- finite-ground receipt: 18 exhaustive cells at n in {2,3,4}, 394,848 exact runs,
-- 9,072 direct unqueried-flip checks, 0 failures, 0 structural-iff violations.
```
The `hD` hypothesis is the exact Lean shape of "D's next event depends only on the event history and previously queried bits"; the finite script enforces it structurally by routing every bit read through one `qry(i)` emitter. The `factors_iff_trace_determines_count` proof is written out above as a complete term, but it is **not** a checked kernel receipt: no Lean file was compiled in this room.

**Required (uninhabited) trace-to-count bond, `SHAPE58` as an ordinary term:**
```
def TraceToCountBond (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∃ D : (Σ n, Circuit signature n 1) → Bool,
    ∃ trace : (Σ n, Circuit signature n 1) → List ℕ,
      PolyTime (fun C => (D C, trace C)) ∧
      PolyTimeBounded (fun C => (trace C).length) ∧
      (∀ C, D C = true ↔ ∃ x : Fin C.1 → Bool, C.2.eval interpretation x 0 = true) ∧
      ∃ f : List ℕ → ℕ, PolyTime f ∧
        ∀ C : Σ n, Circuit signature n 1,
          f (trace C) = (Finset.univ.filter fun x : Fin C.1 → Bool =>
            C.2.eval interpretation x 0 = true).card

theorem traceToCountBond_iff_missingBond (hD : CircuitSAT ∈ P (encCircuit 1)) :
    TraceToCountBond hD → MajCircuitSAT ∈ P (encCircuit 1)
```
By imported M2 (`PP = P ⇔ #P = FP`), `TraceToCountBond hD` is equivalent to `#SAT ∈ FP`, hence to `PP = P` and to `PEqNP_imp_PPEqP45` modulo M2. It is **uninhabited in `closure(Gamma58)`** and no inhabitant is claimed. `trace.length` prices `trace_steps` [steps]; the runtime of `(D, trace)` prices `trace_actions` [actions]; `D`'s program prices `desc_D` [bits]; `f`'s output prices `count` [count]. They are never summed.

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | M1, M2, M58-A/B/C and the three `INERTNESS` bookings kept in separate slots; no aggregate "trace progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" ; :45 "Frames range against the ground. They do not negotiate with it." | Kernel receipts anchor M2, exhaustive integer trace-class quotients anchor finite verdicts, published theorem statements anchor S1-S3; S1/S2/S3 share the relativization evidence pool, counted as one witness, not three; manufacture is free, ground decides |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. ..." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test -> budget -> exhaustive trace quotient -> collision witnesses -> structural theorem -> settlement -> shape; any asymptotic claim read below the `n ≤ 4` / `n ≤ 8` break is a reading of nothing |
| Fig 4 | :20 "... Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. ..." ; :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one." | `SHAPE58`, `TraceDeterminesCount`, `TCF`, `TraceToCountBond` bound before the run; `TraceToCountBond` refusable, not inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Factor table applied before minting; 3 zero-factor inertness bookings, 3 minted and settled; 0 crossing compositions found; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 58 differs from room 55 (hitting-set/PRG derandomization), room 54 (short proof systems), and room 53 (named code-inspection readouts): residual is the general information-theoretic trace-to-count question with exhaustive trace-class quotient |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma58)` declared [D]; CROSSES = 0 and the `INERTNESS` bookings are formal conditions inside it, not impossibility proofs |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound unbundled per [C] into readings (a)/(b)/(c), M1/M2, TT/CIRC, six prices; `q_TT`, `q_CIRC`, Monty-Hall search and the 200-pair cap are filters, exact `diff_count_pairs`, Lemma 58.1 flip checks and Theorem 58.2 are the witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | `BUDGET`, the trace event encoding, `trace_bits` formula, `desc_C`, `q_TT`/`q_CIRC`, and `closure(Gamma58)` are conventions; REFUTED/OUT-OF-REACH/INERTNESS verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma58)` with all `2^N` formulas at `n ≤ 4`, 55 circuit instances and 6 codes; no claim that other deciders cannot exist outside it |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | Missing bond is typed (`hD ⇒ TraceToCountBond hD ⇒ MajCircuitSAT ∈ P`, `⇒` not `→`); six prices `desc_D`, `desc_C`, `trace_actions`, `trace_steps`, `trace_bits`, `count` held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `TraceToCountBond` = 0; reported as OUT-OF-REACH / INERTNESS, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Decision-output-only, full-trace, code-plus-trace, TT-encoded, CIRC-encoded, witness-outputting and DPLL-memo readings kept distinct; "trace" vocabulary does not identify oracle transcripts with code-level computation traces |
| Operators table | :49 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (`hD ⇒ MajCircuitSAT ∈ P`, `⇒` not `→`); `¬` (booking of CROSSES = 0, 3 INERTNESS, exact `diff_count_pairs` and `lemma_58_1_failures = 0`); price of the missing bond is `2^n` actions / `TCF > 0` vs polynomial trace-to-count |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma58)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57 and Fig 9 :60 are three low-overlap lines converging on "no crossing atom in `closure(Gamma58)`, required import is a non-relativizing trace-to-count bond". World corroboration: Fortnow 2018, Beigel 1994, folklore oracle, Arora-Barak Lemma 17.7; none overrules the figures. Strain test: no strained line; the BGS attribution disagreement in §0 S1 is reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `18553a74` with the single question "is there a polynomial-time `f` with `f(trace_D(phi)) = #SAT(phi)` for every formula phi, where `trace_D` is a polynomial-time SAT decider's computation trace?"; ended with a three-way shadow-test separation, three zero-factor inertness bookings, three minted candidates settled by exact ground, Lemma 58.1 and Theorem 58.2, and the uninhabited `TraceToCountBond` shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 394,848 exact decider runs over **all** `2^(2^n)` formulas at `n ∈ {2,3,4}` x 6 total decider codes; 330 circuit runs (55 instances x 6 codes, `n = 4..8`); 200 verified collision witness pairs under the pre-declared cap; 9,072 direct Lemma 58.1 flip checks, 0 failures; 18/18 cells satisfy the structural iff; 20 circuit trace-collision classes with differing counts and opposite majority; exact `diff_count_pairs = 611,180,252` at `n = 4` per partial-read decider; `TCF` named measurement; exact Theorem 58.2 iff (trace classes refine count fibers ⇔ full coordinate read on `Ω_N`); exact S4 consequence (poly-time trace-to-count on circuits ⇔ `#P = FP` ⇔ `PP = P`).
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `TraceToCountBond`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD non-relativizing atom yielding a poly-time SAT decider whose trace refines `#SAT` fibers at polynomial action price over arbitrary circuits (or a proof no such atom exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting; zero factors SUPPORT = 0 and NOVELTY = 0; three-way (a)/(b)/(c) shadow separation; TT vs CIRC encoding unbundling; six separate prices; `TCF` exact pair count; lemma/iff verification.
5. **STATUS PER QUESTION:** (M58-A) SURVIVES-FINITE Lemma 58.1 + Theorem 58.2 / REFUTED as uniform trace-to-count on circuit encoding in `closure(Gamma58)`; (M58-B `D_WITNESS`) REFUTED as collision eliminator; (M58-B `D_DPLL_MEMO`) SURVIVES-FINITE collision-free on TT by full read / REFUTED as polynomial action law on CIRC; (M58-C) REFUTED on every collision pair / OUT-OF-REACH generally by S4; (M1 crossing) CROSSES = 0; (M2) imported kernel receipts, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on trace-to-count (all 3 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on the non-relativizing trace-to-count / `#P = FP` bond, or a separate room on `hAbs` / the Lambda-bond C-PROD line (outside this room's single question).
7. **TRAVERSAL:** ZOOM (class-level trace-to-count question -> exhaustive trace-class quotient stratum -> Lemma 58.1 one-bit flip and Theorem 58.2 full-read iff), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `TraceToCountBond` = 0; S3 Fortnow 2018 raises SUPPORT for code-level non-relativization but has SUPPORT = 0 for supplying an exact counter.
9. **SHAPE AS ANSWER:** `SHAPE58`, `TraceDeterminesCount`, `FactorsThroughCount`, `TCF`, `TraceToCountBond` written as ordinary terms with falsifiers (S1/S2, exact collision pairs, `2^n` action price) and six separate prices; all 3 minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2, oracle attribution correction, room-46/53/54 `q(d) = 8d + 32` bar, `desc_C` convention, room-53 collision counts (20 trace-support and 20 diagonal groups with opposite majority; `D_TABLE` exact only at `2^n` actions), room-54/55 CROSSES = 0 ledger. Did NOT transfer: room 53's 4-code x 11-instance readout results into a general trace-to-count theorem (loss: no exhaustive all-formula quotient or structural iff); `q_CIRC` numerical passage at `n ≤ 8` into a polynomial action law (loss: R4); Monty-Hall search diagnostics into lower bounds (loss: filter not witness). Attached at this stratum: Lemma 58.1, Theorem 58.2, `TCF`, 18-cell exhaustive quotient, 20-class circuit collision ledger, 6-code trace-price table.
11. **DEPTH:** deep and narrow: one question, 394,848 exhaustive runs + 330 circuit runs, 4.8421 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open trace-to-count question; N_after = 3 zero-factor `INERTNESS` bookings + 3 settled candidates + 3 named measurement objects (`TCF`, Lemma 58.1, Theorem 58.2) + 1 uninhabited Lean-shape bond. Closed minus spawned = +9 named refusals/out-of-reach bookings, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = trace-class fiber / unqueried-coordinate stratum; error_named = yes (exact numerals `28`, `8,569`, `611,180,252`, `20`, `200`, `256`, `2305`, `4681`). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `PEqNP_imp_PPEqP45` -> (1) reading (a) leaf: INERTNESS (NOVELTY = 0) + S1/S2 REFUTED; (2) black-box-trace leaf: INERTNESS (SUPPORT = 0, NOVELTY = 0); (3) room-53 relabel leaf: INERTNESS (NOVELTY = 0); (4) M58-A leaf: SURVIVES-FINITE Lemma 58.1 / Theorem 58.2, REFUTED as uniform circuit construction; (5) M58-B `D_WITNESS` leaf: REFUTED; (6) M58-B `D_DPLL_MEMO` leaf: SURVIVES-FINITE on TT / REFUTED on CIRC; (7) M58-C leaf: REFUTED on collision pairs, OUT-OF-REACH generally by S4; (8) M2 leaf: imported kernel receipts, not re-derived; (9) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 3 trace-to-count candidates freely; exact ground and shadow test decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 4.8421 s Python exact ground, 0 Lean compiles, 0 wrapper calls, 0 tolerance widened.
16. **WORK SPLIT:** generation/test-heavy (~75% mechanism design, exhaustive trace-class quotient and exact collision/price ground and published-receipt verification, ~25% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma58)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma58)` declared in §0 before the census; `closure(Gamma55)`, M1/M2, C1-C9, and rooms 46/53/54/55 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for M2, exact cslib names at pinned rev, exact published theorem statements plus venue/page/URL for Fortnow 2018, Beigel 1994 and the folklore/BGS oracle, exact exhaustive trace-class, pair-count, collision-tuple and flip-check arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE58`, `TraceDeterminesCount`, `FactorsThroughCount`, `TCF`, `TraceToCountBond`, Lemma 58.1, Theorem 58.2, M58-A/B/C, the three `INERTNESS` bookings, `q_TT`, `q_CIRC`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; two code defects corrected at identical budget/instances/codes/bars/caps before the final results JSON; six prices (`desc_D`, `desc_C`, `trace_actions`, `trace_steps`, `trace_bits`, `count`) all in their own units and never summed (Fig 12 :125-126); Monty-Hall search diagnostics and the 200-pair cap booked as filters, never witnesses; 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (general information-theoretic trace-to-count), one new ground test with exhaustive `2^N` trace-class quotients and 6 total decider codes including structured deciders, 3 new named settlements and 3 zero-factor inertness bookings; M2, room-46 falsifiers and rooms 53/54/55 absences imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**THE GENERAL TRACE-TO-COUNT QUESTION IS SETTLED EXACTLY AS A STRUCTURAL CONDITION AND REFUTED FOR EVERY PARTIAL-READ DECODER IN THE DECLARED BANK, WITH NO CROSSING IN `closure(Gamma58)`.** Three-way shadow test first: S1 (`P^A = NP^A, PP^A != P^A`, distinct from BGS 1975's `PP^A = P^A` collapse oracle; attribution disagreement reported, never averaged) and S2 (Beigel 1994, `P^{NP} ⊄ PP`) **REFUTE** reading (a), decision-output-only / black-box query strategies, which is booked `INERTNESS-DecisionOutputOnly58` (NOVELTY = 0) and independently refuted by exact `half`/`plus` same-decision differing-count pairs; S1/S2 do **NOT** kill (b) full computation trace or (c) code plus trace, because traces are code-level objects and an oracle has no accessible trace. On the declared truth-table domain `Ω_N = {0,1}^N`, **Lemma 58.1** gives an exact collision for every unqueried coordinate (`trace_D(T ⊕ 2^i) = trace_D(T)`, `#SAT` changes by 1), and **Theorem 58.2** gives the exact iff: a count reader `f` exists on `Ω_N` iff trace classes refine `#SAT` fibers iff `Q_D(T) = {0,...,N-1}` on every T, at price `≥ N` actions and `≥ N*(1 + ceil(log2 N))` trace bits. Exhaustive ground over all 65,808 formulas at `n ∈ {2,3,4}` x 6 decider codes (394,848 runs) verified 18/18 cells with 0 structural-iff violations, 9,072 direct flip checks with 0 failures, and `611,180,252` exact diff-count pairs at `n = 4` for each of `D_FIRST`, `D_LAST`, `D_MID`, `D_WITNESS`. On 55 circuit instances x 6 codes (`n = 4..8`, 330 runs), the same 4 codes produced 20 trace-collision classes with differing counts and opposite majority (e.g. `D_FIRST`, `n = 4`, `half` vs `flip_3`: identical trace `(1, -1, (0, 3))`, counts `8` vs `9`; `D_LAST`, `n = 8`, `plus` vs `minus`: identical trace `(1, -1, (510, 509))`, counts `129` vs `127`). Structured deciders split: `D_WITNESS` keeps the identical collision structure at +5 trace bits, while eager-subtable `D_DPLL_MEMO` eliminates collisions solely by reading all `N` coordinates (256 actions and 4,681 trace bits at `n = 8`). Fixed `⟨D⟩` is constant across collision pairs, so reading (c) is refuted on the same witnesses. Asymptotically, for a poly-time D on circuit-encoded SAT, a poly-time `f` with `f ∘ trace_D = #SAT` is equivalent by imported M2 (`PP = P ⇔ #P = FP`) to `PP = P`; no such atom exists in `closure(Gamma58)`. `CROSSES = 0`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma58)` beyond its own ground script/results and this paper. `TraceDeterminesCount`, `FactorsThroughCount`, `QuerySet`, `QueryEventTrace`, `unqueried_flip_trace_collision`, `TraceToCountBond`, and `traceToCountBond_iff_missingBond` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and class-equality statements are published-statement / kernel-receipt anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, `#P ⊆ FP`, `MajSAT ∈ P`, or `PP ⊆ P^{NP}`, and does not assert that no polynomial-time SAT decider with a count-determining trace exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0`, the three `INERTNESS` bookings, and the OUT-OF-REACH verdicts are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exhaustive trace-class, pair-count, collision-tuple, and flip-check numerals are finite integer facts.
