# WATSON ROOM 67: PROMOTE / improve-and-compose the working decision-level diagonal generator `SelfRefDiag53` toward a count analogue (records-only)

MODE: grounded. Tier C. Records-only room: **0 `.lean` edits**, 0 Lean builds, 0 kernel receipts, 0 existing paper or script modified, 0 sibling touched. Disjoint deliverables: `PvNP-Lean/papers/watson_diagonal_promotion_67.md`, `PvNP-Lean/scripts/newmath_67_ground.py`, `PvNP-Lean/scripts/newmath_67_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim; no `sorry`, `admit`, or `axiom` used or smuggled.

```
DECIDES:     if the WORKING decision-level diagonal generator SelfRefDiag53
             (Q(D,C) = NOT D(C)) is iterated, nested, promoted across zooms, or
             composed with held atoms (coset pairing pi_h(x) = x XOR h, adaptive
             query state, exact-cover quotient, threshold shift, sign-reversing
             involution) to yield a polynomial-time COUNT analogue -- either (i)
             exact #SAT(phi) from D's code/trace at additive precision < 1, or
             (ii) a count-level contradiction as freely as NOT flips a decision
             bit -- name the surviving mechanism and its exact unpaid residual;
             if all 5 promoted compositions are killed by exact failing terms
             inside the fixed polynomial action law 16*q(descD), book the named
             absence ABSENCE-COUNT-LEVEL-NEGATION-67 with the exact price of the
             missing count-level NOT. NO in closure(Gamma67): CROSSES = 0;
             decision-flip PROMOTES cleanly, count-increment does not.
HOURS:       one records-only derivation + one exact Python ground test
             (0.122 s wall clock; 5 n x 14 exact instances x 4 explicit decider
             codes x 6 generators = 1680 exact generator runs, 0 identity
             failures, 0 action-cap violations, 95 code-visible collision groups
             with differing counts over the 5 promoted generators, 0 promoted
             crossings, 280/280 exact-count hits for the non-diagonal coset
             control at N/2 direct C-evaluations). 0 Lean compiles, 0 wrapper
             calls, 0 kernel receipts.
PRIOR CASE:  HEAD 10fe954f. Starting ledger imported, NOT re-derived:
             papers/watson_algorithmic_method_53.md (SelfRefDiag53: 20 diagonal
             collision groups, 2^n = 16..256 min diagonal actions; CodeUnroll53
             decision leg 220/220, counting leg 165/220, additive error 126..129
             at n=8; D_TABLE/D_LUT exact only at 2^n actions/bits);
             papers/watson_candidate_47.md C2 CountDelayedDiagonal (REFUTED:
             k=15 unrealizable over 43,146 union masks; circular counting
             requirement); papers/pysearch_hard_instance_generator_63.md (24/24
             DIAG ASTs, 838 refusals, 0 on Pareto front);
             papers/watson_trace_to_count_58.md Theorem 58.2 / Cor 58.3 (trace
             count reader exists iff all N coordinates queried; >= N actions,
             >= N(1+ceil(log2 N)) trace bits);
             papers/watson_constraints_crossing_56.md Lemma 56.1 (Rel closed
             under composition), C1..C9, NonRelativizingSignPreservingUpperBond56
             and SignReversingInvolution56;
             papers/pysearch_counting_functional_62.md (26,520 behavior classes,
             zero polynomial-budget exact schemas);
             papers/pysearch_recursion_schemes_65.md (no uniform shift; first
             uniform death n=6 on MAJORITY_MINUS, additive error 1);
             papers/watson_lambda_production_50.md, watson_lambda_circuit_51.md,
             watson_lambda_tiling_52.md (coset pairing pi_h(x)=x XOR h, exact-cover
             quotient), watson_query_design_57.md (adaptive query state).
ANALOGUE:    a locksmith who has a working pick that flips one tumbler (NOT on a
             decision bit) asks whether stacking five picks can weigh the exact
             number of tumblers in every lock. Actors = decider code D, instance
             circuit C, composed diagonal generator; currency = desc [bits:
             decider code, circuit description, trace events], act [D-actions /
             trace evaluations], count [exact integer #SAT], precision [additive
             error] held strictly separate (Fig 12 :125-126); anchor = exact
             bitmask enumeration over all 2^n inputs. Effects travel, causes do
             not (shape rule, watson/LOCAL_PRACTICE.md :29, Fig 6 :30).
             Monty-Hall fractional coverage is search only ([B]).
LIMIT:       closure(Gamma67) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every REFUTED / OUT-OF-REACH / ABSENCE verdict below is a formal
             condition on this declared closure and fixed budget, never an
             impossibility proof for arbitrary polynomial-size circuits.
```

---

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, closure, anchor currency

Between-room questions from the user, quoted verbatim and shaping every step:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

User's word for this room, quoted verbatim: **"you already have a working tool. tether says to improve on it or compose on top of it"**.

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_67_ground.py` and emitted verbatim into `scripts/newmath_67_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 max n, exact full truth-table ground | n ≤ 8; `n ∈ {4,5,6,7,8}`, `N = 2^n = 16..256` | reached exactly, 0 identity failures |
| B2 decider codes per n | 4: `D_BF`, `D_TABLE`, `D_SYNTAX`, `D_LUT` (room-53 behavior verbatim; `D_SYNTAX`/`D_LUT` scoped finite-family witness codes) | 4 used at every n |
| B3 exact stratified instance families | 3 named parity (`half`, `plus`, `minus`) + 8 fixed single-flip positions + 3 named threshold (`thr_minus`, `thr_half`, `thr_plus`); **14 per n** | 14 used at every n; 70 exact truth tables; 1,680 generator runs |
| B4 max composition depth / width | `depth ≤ 3`; `|H| ≤ 3` coset generators `H(n) = [1, 2, 1<<(n-2)]`; `≤ 4` exact-cover quotient blocks | held by assertion in script |
| B5 fixed action law | `q(descD) = 8*descD + 32` [actions] per D invocation; **cap = `16 * q(descD)` [actions] per generator run** | 0/1680 cap violations; max 2056 [actions] at n = 8 (cap ≥ 3584) |
| B6 wall-clock cap | `600.0 s`, hard abort → `BUDGET_ABORTED` + refusal booked | 0.122 s, `status = OK` |
| B7 identity tolerance | **0** failures allowed, exact CPython integer bitmask arithmetic | 0 failures on all 70 count identities and 1,680 runs |
| B8 precision / refusal booked before run | additive `< 1` on `#SAT`; refusals (i)-(vii) below booked **before** first run; **no re-widening to `≤ 1`, `≤ 2`, relative error, or majority accuracy** | 5/5 promoted generators fail at n = 4; 0 widened |
| B9 currencies | `desc` [bits] (code, circuit, trace events, constructed-circuit descriptors) and `act` [D-actions / trace evaluations / direct C-evaluations] reported separately, **never summed** (Fig 12 :125-126) | held apart throughout |
| B10 claim boundary | no P = NP / no P != NP claim; finite ground is not an asymptotic proof or kernel receipt | held |

**Refusals booked before the first run** (verbatim from `BUDGET["refusals_booked_before_run"]`): (i) black-box oracle search-to-count is not code inspection (S1/S2); (ii) multiplicative approximation is not additive precision `< 1`; (iii) finite-family memorization is not a uniform construction; (iv) full truth-table tabulation / exponential trace support is not a polynomial action law; (v) finite ground is not an asymptotic proof or a kernel receipt; (vi) re-running `SelfRefDiag53` alone is a rename, not traction (`INERTNESS`, NOVELTY = 0); (vii) no sliderule re-widening of precision, action cap, or sample size after any number.

**Code-defect correction honesty note.** Before the first results JSON was emitted, the `thr_minus` truth table removed `x = 2^n - 2` instead of `x = 2^(n-1) - 1` (identity assertion fired at `n = 4`); it was corrected to the declared definition `[x < 2^(n-1)] AND NOT [x = 2^(n-1)-1]` at **identical budget, identical codes, identical instances, identical rules**, and the re-run gave 0 identity failures. A derived-statistics initialization bug (resetting `majority_hits` once per n) was likewise corrected before the final results JSON; the generator outputs, collisions, and errors were unchanged. No bound, tolerance, cap, or sample size was widened.

- **[B] Monty-Hall fractional coverage.** The 8 single-flip positions per n, the 3 count-lift readout rules per generator, and the 3 coset generators are fixed **search/selection diagnostics** used to locate discriminating instances and to show that no member of the declared readout family works; they are never proof obligations and never receipts. All settlements are discharged by exact integer bitmask identities, exact code-visible collision groups, exact additive count errors, or verbatim published/imported theorem statements.

- **[C] Two independent moves — unbundle-vs-import.** The compound residue "promote the decision-level `¬` to a count-level `¬`" is **two separately named errors** with different currencies, unbundled before minting:
  1. **E1 (code-observable insufficiency, UNBUNDLE):** every composed diagonal readout is a function of a code-visible key `(diagonal answers, trace lengths, trace ones, feedback state)` that is invariant under `±1` count perturbations; 95 exact collision groups with differing counts across the 5 promoted generators, and diagonal-vote rules output a single constant `2^(n-1) ± 1` per `(code, n)`. UNBUNDLE prices E1 in [actions], [bits], and [precision] separately, and does not supply a count bond.
  2. **E2 (missing count-level `¬`, IMPORT-OR-ABSENCE):** none of the held atoms supplies an operator that changes `#SAT` by exactly `±1` (or extracts `#SAT` at additive `< 1`) from `D`'s code in polynomial actions/bits. IMPORT-OR-ABSENCE checks `closure(Gamma67)`, finds no such atom, and books **`ABSENCE-COUNT-LEVEL-NEGATION-67`** with the exact external import shape `CountLevelNegation67` (§8), without re-deriving room 56's `NonRelativizingSignPreservingUpperBond56` or room 58's Theorem 58.2. The two moves do not commute and neither is a proof attempt.
  3. A second unbundling separates **decision leg** (majority accuracy of a readout, `190/280` best) from **counting leg** (additive precision `< 1`, `≤ 120/280`, of which all trace-value exact hits are `D_TABLE`'s exponential full read) — room 53's `CodeUnroll53` split carried one level up.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma67)` = `closure(Gamma66)` (`papers/watson_currency_exchange_bond_66.md`, inheriting `closure(Gamma64)`, `closure(Gamma61)`, `closure(Gamma60)`, `closure(Gamma58)`, `closure(Gamma56)`, `closure(Gamma54)`, `closure(Gamma52)`, `closure(Gamma45)`, TierB CLOSED at `3a4d9136`, `p_vs_NP_conditional45`, Lemma 17.7 kernel receipts `50d8329c` / `e6417d03`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, `papers/circuit_angle_relativization.md` C1-C9, `papers/watson_algorithmic_method_53.md`, `papers/watson_candidate_47.md`, `papers/watson_trace_to_count_58.md`, `papers/watson_constraints_crossing_56.md`, `papers/pysearch_counting_functional_62.md`, `papers/pysearch_hard_instance_generator_63.md`, `papers/pysearch_recursion_schemes_65.md`) + this room's `scripts/newmath_67_ground.py`, `scripts/newmath_67_ground_results.json`, and this paper. Outside `closure(Gamma67)` the universe is **unclosed and a compound of infinity**: all polynomial-size circuit families, all decider programs, all asymptotic price laws, and all future literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", "ABSENCE-*", "INERTNESS-*", and "CROSSES = 0" below is a formal condition on this declared closure and fixed budget, never a mathematical impossibility theorem outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements to exact declaration names at pinned rev; published barrier statements to published theorem statements plus exact attribution; finite-ground identities, collision groups, and additive errors to exact integer arithmetic in `scripts/newmath_67_ground_results.json`; figure rulings to `watson/FIGURES_TEXT.md` line numbers. No citation is promoted to a kernel receipt, no kernel term is demanded for a finite enumeration, and disagreement is reported verbatim, never averaged (Fig 6 :30; Fig 2 :40).

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` | **REFUTES** every relativized count-extraction leg of all 5 promoted generators; distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A` and does **not** witness `PP^A != P^A`. Attribution disagreement reported, never averaged (room 53 §0, `papers/circuit_angle_relativization.md` §6.1/6.2). Published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box poly-many NP-query search-to-count; published theorem statement. |
| **S3 Lemma 56.1-56.3 (imported)** | `Rel` is closed under composition; any crossing composite must contain a non-relativizing component whose sign-information survives every downstream map | **IMPORTED**, not re-derived. Every held atom composed with the diagonal here (coset pairing, adaptive state, threshold split, exact-cover quotient, sign-reversing involution) is a relativizing downstream quotient, hence cannot manufacture the missing non-relativizing count bond. |
| **S4 Theorem 58.2 / Cor 58.3 (imported)** | On `Ω_N = {0,1}^N`, a trace-to-count reader exists iff all `N` coordinates are queried; price `≥ N` actions and `≥ N(1+⌈log₂N⌉)` trace bits | **IMPORTED**, not re-derived. Binds every trace-value leg on circuit encoding; the coset control C67-0 attains exact count at `N/2` actions only by direct C-evaluation of all `N/2` coset pairs, which is still exponential in `descC` and uses **no** D code. |

**Shadow-test consequence.** S1/S2 do **not** by themselves refute code-level trace access (room 58 §0), so a code-inspection composition passes the *necessary* condition of Fortnow 2018. Sufficiency is decided by the exact ground plus S3/S4: none of the 5 promoted compositions converts the decision-level `¬` into a count-level `±1`.

## Domain census (before any figure line)

- **R (residual), arity 4, symmetry, scale:** (a) the working decision-level diagonal generator `SelfRefDiag53 : (D, C) ↦ Q(D,C) = ¬D(C)`; (b) the promoted/composed count-lift candidate `Π_67(D, C) → ĉ ∈ [0, 2^n]`; (c) the exact `#SAT(C)` at additive precision `< 1`; (d) the price in `[actions]`, `[bits]`, `[precision]`. Symmetry: `D` (machine code) and `C` (counted circuit) are **not** interchangeable, and decision-flip `¬` and count-increment `±1` are **not** interchangeable. Scale: uniform `poly(|D| + |C|)` actions/bits over arbitrary polynomial-size circuits, not a finite family and not an oracle transcript.
- **Diagonal-promotion domain:** actors = 5 promoted generators + 1 control; currency = `[actions]` D-calls and trace/C-evaluations, `[bits]` descD/descC/trace events/constructed-circuit descriptors, `[count]` exact integer `#SAT`, `[precision]` additive error; anchor = exact bitmask enumeration in `scripts/newmath_67_ground_results.json`.
- **Decider-code domain:** actors = `D_BF`, `D_TABLE`, `D_SYNTAX`, `D_LUT`; currency = `descD` [bits] separate from trace support `S(D,C)` [actions]; anchor = room-53 deterministic decider behavior verbatim.
- **Instance domain:** actors = `half`/`plus`/`minus`/`flip(x*)` parity family and `thr_minus`/`thr_half`/`thr_plus` threshold family; currency = exact `2^n`-bit truth table, `descC` [bits]; anchor = exact `tt.bit_count()`.
- **Barrier / composition domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}`, `Rel`, `NonRelativizingSignPreservingUpperBond56`, Theorem 58.2; currency = oracle queries/actions, sign-collision pairs; anchor = S1-S4 verbatim statements.
- **Partition or union (Fig 9 :54-58).** UNION with two named compounds unbundled per [C] (E1 code-observable insufficiency vs E2 missing count-level `¬`; decision leg vs counting leg). Dependency order (Fig 3 :20-23): shadow test → fixed budget → promoted-generator construction → exact ground/collision/error receipts → settlement → `R_T` metering → Lean-shape specification. A claim about a count analogue read below the first failing `n = 4` is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION (unbundled; NOT a proof attempt).** `SelfRefDiag53` (`Q(D,C) = ¬D(C)`) is a working decision-level atom that flips a decision bit using `D`'s code. Can it be **improved on or composed on top of** — iterated, nested, promoted across zooms, or composed with held atoms (Lambda-bond coset pairing `π_h(x) = x⊕h`, adaptive query state, exact-cover quotient, threshold shift, sign-reversing involution) — to produce a polynomial-time **count** analogue: (i) exact `#SAT(φ)` from `D`'s code/trace at additive precision `< 1`, or (ii) a count-level contradiction injected into any putative fast SAT decider as freely as `¬` flips a decision bit? Meter the round-trip gap `R_T` explicitly: what survives promotion, what is lost, and at what price in `[actions]`/`[bits]`/`[precision]`.

**Shape as an ordinary bound term (`SHAPE67`, Fig 5 :65-66).** Slots = `(D : code of a poly-time CircuitSAT decider, C : arbitrary poly-size Circuit, Q : decision-level diagonal atom)`; bond = `⇒` (non-relativizing count-level production); falsifiers = S1/S2, S3 Lemma 56.1, S4 Theorem 58.2, exact code-visible collision groups with differing counts, and exact additive errors `≥ 1`; prices = `descD`/`descC`/trace-event bits [bits] separate from `act` [actions] and additive precision [precision]. Bound before the run; it accrues a residual like any other term. Acceptance condition `cost(φ) + left(R, φ) < cost(R)` is evaluated by the ground, never by manufacture (Fig 2 :45, Fig 9 :60).

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| replay of `SelfRefDiag53` alone (no new composition) | **REFUTED** (not minted) | `INERTNESS-Room53Replay67`, NOVELTY = 0: verbatim room 53 M53-B; five named failures #1/#5 refuse re-running room 53 |
| **G67-1 `NestedDiag67`** (`Q_{j+1} = ¬D(Q_j)`, depth 3) | **BROKEN · mechanism** | 20 diagonal collision groups; nested answers depend only on `D(C)`, never on `#SAT(C)` |
| **G67-2 `DiagCoset67`** (`π_h(x) = x⊕h` + diagonal) | **BROKEN · mechanism** (collision diagnostic **IMPROVED**: 15 vs 20 groups) | coset shift changes `D_BF`'s trace support but not the count-blind diagonal answers; `D_TABLE` hits exact count only at `3·(2+N)` actions |
| **G67-3 `DiagAdaptive67`** (diagonal + adaptive query-state feedback) | **BROKEN · mechanism** | adaptive state mask is a function of D's diagonal query sequence only; 20 collision groups |
| **G67-4 `DiagThresholdShift67`** (half-cube shift `x_0=0/1` + diagonal) | **BROKEN · mechanism** | split is exact (`#SAT = #SAT(R_0) + #SAT(R_1)`), but diagonal answers on `R_i` are count-blind; 20 collision groups |
| **G67-5 `DiagCoverQuotient67`** (4-block exact-cover quotient + diagonal) | **BROKEN · mechanism** | exact-cover partition is sign-faithful in principle, but the ±1 diagonal increments take only coarse per-code values; 20 collision groups |
| **C67-0 `CosetInvolutionControl`** (oriented `π_1` pair-readout, no diagonal) | **NOVEL** (control; **SURVIVES-FINITE / OUT-OF-REACH**) | exact count at `N/2` direct C-evaluations (factor-2 gain over Theorem 58.2's `N` on `Ω_N`), exponential in `descC`; contributes 0 actions to the diagonal, isolating the coset gain |
| `NonRelativizingSignPreservingUpperBond56` / `CountLevelNegation67` | **TRANSFERRED** (wrong direction / imported shape, not minted) | room 56's C1..C9 + Lemma 56.1 price the required external atom; no atom in `closure(Gamma67)` inhabits it |

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Every candidate is scored on all three factors **before** any candidate is minted; a zero in any factor forces `INERTNESS-<name>67` and mints NO candidate. MDL bargain: `cost(φ)` charges `descD`, `descC`, trace-event bits and `act` separately; `cost(R)` is the unattached non-relativizing count-level `¬` bond; acceptance `cost(φ) + left(R,φ) < cost(R)` is decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of room 53 M53-A..D or C1..C9) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-Room53Replay67** | 1 — `SelfRefDiag53` (20 diagonal collision groups) | 1 — room 53 n ≤ 8 ground | **0** — verbatim relabeling of `papers/watson_algorithmic_method_53.md` M53-B | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY) |
| **G67-1 `NestedDiag67`** | 1 — `SelfRefDiag53` + Williams diagonal iteration (`loop_williams_sources_01.md`) | 1 — exact depth-3 ground on 70 instances × 4 codes | 1 — room 53 used one diagonal step only; no iterated/nested diagonal in C1..C9 or M53-A..D | **1** | MINT |
| **G67-2 `DiagCoset67`** | 1 — `SelfRefDiag53` + Lambda-bond coset pairing `π_h(x)=x⊕h` (`watson_lambda_production_50.md`, `watson_lambda_tiling_52.md`) + sign-reversing involution (`SignReversingInvolution56`) | 1 — exact 3-generator coset ground | 1 — no room-53 candidate permutes the instance by a coset before diagonalizing | **1** | MINT |
| **G67-3 `DiagAdaptive67`** | 1 — `SelfRefDiag53` + adaptive query state (`watson_query_design_57.md`) | 1 — exact 3-round adaptive-feedback ground | 1 — room 53's diagonal query sequence was read only, never fed back as a circuit state | **1** | MINT |
| **G67-4 `DiagThresholdShift67`** | 1 — `SelfRefDiag53` + threshold shift (`pysearch_recursion_schemes_65.md`) + room-47 `CountDelayedDiagonal` failure term | 1 — exact half-cube split ground on parity and threshold families | 1 — no prior room diagonalizes both half-cubes of a `x_0` threshold split | **1** | MINT |
| **G67-5 `DiagCoverQuotient67`** | 1 — `SelfRefDiag53` + exact-cover quotient (`watson_lambda_tiling_52.md`) | 1 — exact 4-block quotient ground | 1 — no prior room composes a 4-block exact-cover partition with per-block diagonal increments | **1** | MINT |
| **C67-0 `CosetInvolutionControl`** | 1 — oriented coset involution `x ↔ x⊕1` (room 56 `SignInvolutionLaw`; room 52 cosets) | 1 — exact `N/2` pair-evaluation ground | 1 — isolates the factor-2 TT action saving absent from room 53 (`2^n` trace actions) and room 58 (`N` actions) | **1** | MINT (control; OUT-OF-REACH settlement in §S5.4) |

**Product verdict before minting:** 6 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1`, minted below; the room-53 replay has product `0` (NOVELTY = 0) and is booked `INERTNESS-Room53Replay67` with no candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_67_ground.py`; exact output `scripts/newmath_67_ground_results.json`; CPython exact integer bitmask arithmetic, 0.122 s, `status = OK`, `identity_failures = 0`, `action_cap_violations = 0`. 1,680 exact generator runs (5 n × 14 instances × 4 codes × 6 generators) all inside `16 * q(descD)` [actions].

### S5.0 Ground conventions (fixed before the run)

Truth table `tt` = exact `2^n`-bit integer, bit `x` = `C(x)`; `count = tt.bit_count()`, `majority = (2 * count > N)` (strict, matching cslib `MAJSAT`). Per n: `half` = parity (`count = 2^(n-1)`, FALSE), `plus` = `half OR [x=0]` (`2^(n-1)+1`, TRUE), `minus` = `half AND NOT [x=1]` (`2^(n-1)-1`, FALSE); `thr_half` = `[x < 2^(n-1)]` (`2^(n-1)`, FALSE), `thr_plus` = `thr_half OR [x = 2^n-1]` (`2^(n-1)+1`, TRUE), `thr_minus` = `thr_half AND NOT [x = 2^(n-1)-1]` (`2^(n-1)-1`, FALSE); 8 `flip(x*)` = `parity XOR [x = x*]` for `x* ∈ {0,1,2,3, 2^(n-2), 2^(n-2)+1, 2^n-2, 2^n-1}` (count `2^(n-1)+1` for even-popcount `x*`, else `2^(n-1)-1`). 70/70 exact count identities held.

| n | `N = 2^n` | `descC` (parity/flip · threshold) [bits] | `descD` (`D_BF`,`D_SYNTAX`,`D_LUT` / `D_TABLE`) [bits] | `q(descD)` (those / `D_TABLE`) | action cap `16·q` (min / max) |
|---|---|---|---|---|---|
| 4 | 16 | 61 · 39 | 16 / 24 | 160 / 224 | 2560 / 3584 |
| 5 | 32 | 74 · 52 | 18 / 27 | 176 / 248 | 2816 / 3968 |
| 6 | 64 | 87 · 65 | 20 / 30 | 192 / 272 | 3072 / 4352 |
| 7 | 128 | 100 · 78 | 22 / 33 | 208 / 296 | 3328 / 4736 |
| 8 | 256 | 117 · 91 | 24 / 36 | 224 / 320 | 3584 / 5120 |

One D-call returns `(sat_bit, trace_support, events)`; `[actions] = 1 + |trace|` (invocation plus C-evaluations), `trace_bits = |trace| * (1 + ⌈log₂ N⌉)` (room-58 `(index, bit)`-event convention), plus `desc_extra_bits` for constructed circuits and state. All prices are in their own units and never summed (Fig 12 :125-126).

### S5.1 The five promoted generators and the control (exact definitions)

| generator | exact construction from `SelfRefDiag53` + held atom | D-calls | fixed count-lift rules (search-only [B]) |
|---|---|---|---|
| **G67-1 `NestedDiag67`** | `Q_0 = C`, `a_0 = D(C)`; `Q_{j+1} = ¬D(Q_j)` unrolled as a constant circuit, `a_{j+1} = D(Q_{j+1})`, `j = 0..2` (depth 3) | 4 | `ND_vote = N/2 + [2Σa_j > 4]·2 - 1`; `ND_last_bit = N/2 + (a_3 ? 1 : -1)`; `ND_trace_ones_last = ones(S_3)` |
| **G67-2 `DiagCoset67`** | `H(n) = [1, 2, 1<<(n-2)]`; `tt_h[x] = tt[x⊕h]` (coset pairing), `a_h = D(C_h)`, `Q_h = ¬D(C_h)`, `b_h = D(Q_h)` | 6 | `DC_diag_sum = N/2 + Σ_h(b_h ? +1 : -1)`; `DC_diag_vote = N/2 + [2Σb_h > 3]·2 - 1`; `DC_trace_ones_h0 = ones(S(C_{h=1}))` |
| **G67-3 `DiagAdaptive67`** | 3 adaptive rounds: `r_t = D(tt_state)`, `b_t = D(¬r_t)`; feedback `state_mask ^= mask_from_trace(trace(D, ¬r_t))`, `tt_state ^= state_mask` | 6 | `AD_diag_last = N/2 + (b_2 ? 1 : -1)`; `AD_trace_increment = N/2 + (ones(S_2) - ones(S_0))`; `AD_trace_ones_last = ones(S_2)` |
| **G67-4 `DiagThresholdShift67`** | split on `x_0 = 0` / `x_0 = 1` into `R_0, R_1` with `#SAT(R_0) + #SAT(R_1) = #SAT(C)`; `a_i = D(R_i)`, `b_i = D(¬D(R_i))` | 4 | `TS_sum_half = (N/4)Σa_i + Σ(b_i ? +1 : -1)`; `TS_sum_trace = ones(S(R_0)) + ones(S(R_1))`; `TS_diag_increment = N/2 + Σ(b_i ? +1 : -1)` |
| **G67-5 `DiagCoverQuotient67`** | exact cover `[0,N) = ⊔_{j=0..3} B_j` by top two input bits; `tt_j = tt & B_j`; `a_j = D(C^{(j)})`, `b_j = D(¬D(C^{(j)}))` | 8 | `CQ_block_sum = (N/4)Σa_j + Σ(b_j ? +1 : -1)`; `CQ_trace_sum = Σ_j ones(S(C^{(j)}))`; `CQ_diag_increment = N/2 + Σ(b_j ? +1 : -1)` |
| **C67-0 `CosetInvolutionControl`** | oriented `π_1` pair-readout `Ω = Σ_{x even}[(2C(x)-1) + (2C(x⊕1)-1)]`, `ĉ = N/2 + Ω/2`; **NO D access**, 2 direct C-evaluations per coset pair | 0 (direct C) | `CC_oriented_pair = N/2 + Ω/2` |

All count candidates are clamped to `[0, N]`. For G67-2, `G67-3`, `G67-4`, `G67-5`, the sign-reversing involution enters as the coset pairing `x ↔ x⊕h` (G67-2, and C67-0 for `h = 1`), the adaptive feedback mask (G67-3), the half-cube split (G67-4), and the block partition (G67-5); all are held atoms from `closure(Gamma67)`.

### S5.2 Exact first failing n, concrete falsifying formula, and collision pair

| generator | first failing n | concrete first failing run (rule, decider, formula, true `#SAT`, `ĉ`, additive error) | first concrete code-visible collision pair (same key, differing counts) | collision groups (opp. majority) |
|---|---|---|---|---|
| **G67-1 `NestedDiag67`** | **4** | `ND_vote`, `D_BF`, `half` (`parity(x)`), `8` → `7`, **err 1** (`act 39`, `trace_bits 175`, `desc_extra 52`); key `answers=[T,F,T,F], lens=[2,16,1,16], ones=[1,0,1,0]` | `half` (`parity`, count `8`, FALSE) vs `flip_2` (`parity XOR [x=2]`, count `7`, FALSE), and group contains TRUE `flip_3` (count `9`): 7 instances `{half, flip_2, flip_3, flip_4, flip_5, flip_14, flip_15}`, counts `{7,8,9}` | **20** (20) |
| **G67-2 `DiagCoset67`** | **4** | `DC_diag_sum`, `D_BF`, `half`, `8` → `5`, **err 3** (`act 57`, `trace_bits 255`, `desc_extra 51`); key `a=[T,T,T], b=[F,F,F], lens=[(1,16)]×3, ones=[1,1,1]` | `half` (count `8`, FALSE) vs `plus` (count `9`, TRUE), group `{half, plus, thr_half, thr_plus, thr_minus, flip_0, flip_3, flip_5, flip_14, flip_15}`, counts `{7,8,9}` | **15** (15) |
| **G67-3 `DiagAdaptive67`** | **4** | `AD_diag_last`, `D_BF`, `half`, `8` → `7`, **err 1** (`act 58`, `trace_bits 260`, `desc_extra 55`); key `answers=[(T,F)]×3, lens=[(2,16),(1,16),(1,16)], ones=[1,1,1], state_mask=65535` | `half` (count `8`) vs `flip_2` (count `7`), group `{half, flip_2, flip_3, flip_4, flip_5, flip_14, flip_15}`, counts `{7,8,9}` | **20** (20) |
| **G67-4 `DiagThresholdShift67`** | **4** | `TS_sum_half`, `D_BF`, `half`, `8` → `6`, **err 2** (`act 41`, `trace_bits 185`, `desc_extra 30`); key `a=[T,T], b=[F,F], lens=[(3,16),(2,16)], ones=[1,1]` | `half` (count `8`) vs `flip_3` (count `9`), group `{half, flip_3, flip_4, flip_5, flip_14, flip_15}`, counts `{7,8,9}` | **20** (20) |
| **G67-5 `DiagCoverQuotient67`** | **4** | `CQ_block_sum`, `D_BF`, `half`, `8` → `12`, **err 4** (`act 102`, `trace_bits 470`, `desc_extra 54`); key `a=[T,T,T,T], b=[F,F,F,F], lens=[(2,16),(5,16),(9,16),(14,16)], ones=[1,1,1,1]` | `half` (count `8`) vs `flip_2` (count `7`), group `{half, flip_2, flip_3, flip_5, flip_14, flip_15}`, counts `{7,8,9}` | **20** (15) |
| **C67-0 `CosetInvolutionControl`** | none (exact at all n ≤ 8) | 0 additive error on 280/280 runs at `act = N/2 = 8..256`, `trace_bits = N/2(1+⌈log₂N⌉) = 80..2304` | key is constant (`direct_C_pair_readout`): 14 instances × 4 codes, counts `{7,8,9}`; the readout does **not** factor through the key (it reads C directly) | 20 (20) |

**Aggregate promoted collision receipt: 95 exact code-visible collision groups with differing counts (90 with opposite majority), first at n = 4 for every generator.** G67-2's 15 groups are one per non-full-read code per n (`D_BF`, `D_SYNTAX`, `D_LUT`); `D_TABLE` has 0 collision groups there only because it paid `N` C-evaluations on each of the 3 coset-shifted circuits (`act = 1542` at n = 8), i.e. the exponential full read of [A] refusal (iv) and Theorem 58.2.

### S5.3 Exact sufficiency table: decision leg vs counting leg ([C] unbundling)

Over 280 exact runs per generator (5 n × 14 instances × 4 codes):

| generator | rule | majority hits / 280 | precision `< 1` hits / 280 | of which `D_TABLE` full read | distinct predicted counts at n=4 per code `BF/TABLE/SYNTAX/LUT` | min / max additive error (n=4 / n=8) |
|---|---|---|---|---|---|---|
| G67-1 | `ND_vote` | 140 | 120 | 30 | `{7}/{7}/{9}/{9}` | 0..2 / 0..2 |
| G67-1 | `ND_last_bit` | 140 | 120 | 30 | `{7}/{7}/{9}/{9}` | 0..2 / 0..2 |
| G67-1 | `ND_trace_ones_last` | 160 | **0** | 0 | `{0}/{0}/{0}/{0}` | 7..9 / 127..129 |
| G67-2 | `DC_diag_sum` | 140 | **0** | 0 | `{5}/{5}/{11}/{11}` | 2..4 / 2..4 |
| G67-2 | `DC_diag_vote` | 140 | 120 | 30 | `{7}/{7}/{9}/{9}` | 0..2 / 0..2 |
| G67-2 | `DC_trace_ones_h0` | **190** | 70 | **70** | `{1}/{7,8,9}/{0}/{0}` | 0..9 / 0..129 |
| G67-3 | `AD_diag_last` | 140 | 120 | 30 | `{7}/{7}/{9}/{9}` | 0..2 / 0..2 |
| G67-3 | `AD_trace_increment` | 130 | 40 | 10 | `{8}/{6,8,10}/{8}/{8}` | 0..3 / 0..3 |
| G67-3 | `AD_trace_ones_last` | 130 | 10 | 10 | `{1}/{7,8,9}/{0}/{0}` | 0..9 / 0..129 |
| G67-4 | `TS_diag_increment` | 140 | **0** | 0 | `{6}/{6}/{10}/{10}` | 1..3 / 1..3 |
| G67-4 | `TS_sum_half` | 140 | **0** | 0 | `{6}/{6}/{10}/{10}` | 1..3 / 1..3 |
| G67-4 | `TS_sum_trace` | **190** | 70 | **70** | `{2}/{7,8,9}/{0}/{0}` | 0..9 / 0..129 |
| G67-5 | `CQ_block_sum` | 140 | 10 | 5 | `{8,10,12}/{8,10,12}/{16}/{16}` | 0..9 / 0..129 |
| G67-5 | `CQ_diag_increment` | 140 | 10 | 5 | `{4,6,8}/{4,6,8}/{12}/{12}` | 0..5 / 0..5 |
| G67-5 | `CQ_trace_sum` | **190** | 70 | **70** | `{2,3,4}/{7,8,9}/{0}/{0}` | 0..9 / 0..129 |
| C67-0 | `CC_oriented_pair` | **280** | **280** | 70 (irrelevant) | `{7,8,9}/{7,8,9}/{7,8,9}/{7,8,9}` | 0 / 0 |

**Reading of the sufficiency table (two named errors, [C]):** (1) Every diagonal-only rule (`ND_vote`, `ND_last_bit`, `DC_diag_sum`, `DC_diag_vote`, `AD_diag_last`, `TS_diag_increment`, `TS_sum_half`) outputs a **single constant per `(code, n)`** — at n = 4, `D_BF`/`D_TABLE` always predict `7` (`ND_vote`, `DC_diag_vote`, `AD_diag_last`), `5` (`DC_diag_sum`), or `6` (`TS_*`), while `D_SYNTAX`/`D_LUT` always predict `9`, `11`, or `10` respectively — so the 120 precision hits of `ND_vote`/`ND_last_bit`/`DC_diag_vote`/`AD_diag_last` are exactly the 6 instances per code whose true count happens to equal that constant (`30` per code × 4 codes). That is a one-sided count guess, not `#SAT` extraction; its best majority accuracy is `140/280 = 50.0%`. (2) Every trace-value rule's precision hits are **70/70 from `D_TABLE`**, whose full truth-table tabulation gives the exact count at `N` C-evaluations per call (`act = 68..2056`, `trace_bits = 320..18432`), booked OUT-OF-REACH by [A] refusal (iv) and Theorem 58.2; their best majority accuracy is `190/280 = 67.9%`, still non-uniform. The control C67-0 is the only exact reader, and it never calls D.

### S5.4 Control C67-0: exact price of the one real action improvement

For odd-shift coset pairing `h = 1`, each pair `{x (even), x⊕1 (odd)}` contains one even-parity and one odd-parity input, so `Ω = Σ_{x even}[(2C(x)-1)+(2C(x⊕1)-1)] = 2·#SAT(C) - N` for **every** truth table. `CosetInvolutionControl` therefore computes exact `#SAT(C)` at **`N/2` direct C-evaluations** (`8, 16, 32, 64, 128` at n = 4..8) and `N/2(1+⌈log₂N⌉)` trace bits (`80, 192, 448, 1024, 2304`), i.e. a **factor-2 action saving** over room 58's `≥ N` actions and room 53's `2^n` trace evaluations on the truth-table domain `Ω_N`.

**Settlement C67-0: SURVIVES-FINITE / OUT-OF-REACH (not a crossing).** The gain comes entirely from the coset pairing atom, contributes **0 actions and 0 bits** to `SelfRefDiag53`, and is exponential in `descC` (`39..117` bits) under circuit encoding; [A] refusal (iv) books it as tabulation, not a polynomial action law. It is the exact control separating "coset pairing improves a TT-domain count readout by 2×" from "composing with the diagonal promotes decision-flip to count-increment".

### S5.5 Candidate settlement ledger

| candidate | settlement | exact failing term / exact residual |
|---|---|---|
| `INERTNESS-Room53Replay67` | **INERTNESS** (NOVELTY = 0) | relabeling of room 53 M53-B; no candidate minted |
| G67-1 `NestedDiag67` | **REFUTED-with-exact-term** | first fail n = 4 (`D_BF`, `half`, `8 → 7`, err 1, act 39); 20 collision groups; constant `{7}/{9}` predictions |
| G67-2 `DiagCoset67` | **REFUTED-with-exact-term** (diagnostic improved) | first fail n = 4 (`D_BF`, `half`, `8 → 5`, err 3, act 57); 15 collision groups (vs 20 in room 53); `D_TABLE` exact only at 1542 actions |
| G67-3 `DiagAdaptive67` | **REFUTED-with-exact-term** | first fail n = 4 (`D_BF`, `half`, `8 → 7`, err 1, act 58); 20 collision groups; feedback state depends on D's query sequence only |
| G67-4 `DiagThresholdShift67` | **REFUTED-with-exact-term** | first fail n = 4 (`D_BF`, `half`, `8 → 6`, err 2, act 41); 20 collision groups; `0/56` exact on both diagonal rules at every n |
| G67-5 `DiagCoverQuotient67` | **REFUTED-with-exact-term** | first fail n = 4 (`D_BF`, `half`, `8 → 12`, err 4, act 102); 20 collision groups; exact-cover partition does not repair count-blind diagonal increments (`CQ_diag_increment` takes only `{4,6,8}` for `D_BF`/`D_TABLE` and `{12}` for `D_SYNTAX`/`D_LUT` at n = 4: 10/280 precision hits) |
| C67-0 `CosetInvolutionControl` | **SURVIVES-FINITE / OUT-OF-REACH** | 280/280 exact at `N/2` direct C-evaluations; factor-2 TT gain, exponential in `descC`, 0 D-code inspection |
| M1 crossing (count analogue) | **CROSSES = 0** | `ABSENCE-COUNT-LEVEL-NEGATION-67` booked; `CountLevelNegation67` uninhabited in `closure(Gamma67)` |

## S6 - PROMOTE (step 6): explicit round-trip gap `R_T` metered

Round trip: class-level `PEqNP40 → PPEqP43` (with `SelfRefDiag53` working at decision level) → `T_A`: promote/compose the decision diagonal into a count-lift generator on circuit-encoded instances → `T_E`: evaluate on exact finite ground at additive precision `< 1` → back to class level. `R_T = gap(x, (T_E ∘ T_A)(x))` is exactly the missing count-level `¬` (Fig 14 :75-77).

| generator | [actions] first-fail / max (n=8) | [bits] trace + desc_extra at n=8 | [precision] first-fail err / max err | what survives `T_A ∘ T_E` (round-trips correctly) | what is lost in `R_T` | price of the loss |
|---|---|---|---|---|---|---|
| **G67-1 `NestedDiag67`** | 39 / 1028 | 9216 + 84 | 1 / 129 | exact nested diagonal bit; `16·q` action law; 120/280 one-sided constant count hits | count increment `±1`; uniform precision | 4 D-calls, 4 constant-circuit descriptors, `descD = 24`, additive error `1..2` on diagonal rules, `127..129` on trace-value rule |
| **G67-2 `DiagCoset67`** | 57 / 1542 | 13824 + 87 | 3 / 129 | 15 (vs 20) collision groups; `π_h` shifts `D_BF` trace support; exact count via `D_TABLE` | count increment; `D_TABLE`'s 70 precision hits | 6 D-calls, 3 coset permutations (`3·idx_width`), `3N` trace evaluations for full read |
| **G67-3 `DiagAdaptive67`** | 58 / 1542 | 13824 + 95 | 1 / 129 | nontrivial adaptive feedback `state_mask = 65535` at n=4; exact action accounting | count increment; adaptive state carries query positions, not count | 6 D-calls, 3 feedback rounds, `state_mask` [bits], additive error `1..3` on best rules |
| **G67-4 `DiagThresholdShift67`** | 41 / 1028 | 9216 + 50 | 2 / 129 | exact half-cube count identity `#SAT(R_0)+#SAT(R_1) = #SAT(C)`; `TS_sum_trace` 70/70 D_TABLE hits | diagonal votes on half-cubes are count-blind (`0/56` exact on both diagonal rules at every n) | 4 D-calls, 1 coordinate index [bits], min additive error `1` at n=4 |
| **G67-5 `DiagCoverQuotient67`** | 102 / 2056 | 18432 + 86 | 4 / 129 | exact-cover partition (`4` disjoint blocks) and 70/70 D_TABLE trace-sum hits | ±1 diagonal increments collapse to `{4,6,8}` (`D_BF`/`D_TABLE`) and `{12}` (`D_SYNTAX`/`D_LUT`) at n = 4 | 8 D-calls, 4 block descriptors, additive error `4` at first failure |
| **C67-0 `CosetInvolutionControl`** | `N/2` = 8 / 256 (direct C) | 80..2304 + 8 | 0 / 0 | exact `#SAT` on 280/280; factor-2 TT action saving over `N` | D-code/trace inspection (uses **no** D), polynomial law under `descC = Θ(n log n)` | `N/2` direct C-evaluations = exponential in `descC`; 0 D-calls, 0 diagonal composition |

**PROMOTE settlement:** **5 promoted compositions, 0 crossings, 0 kernel receipts, 1 zero-factor inertness booking.** Every promoted generator stays inside the fixed polynomial action law `16·q(descD)` (max `2056` [actions], `18432` trace [bits], `95` extra description [bits] at n = 8) and **still fails additive precision `< 1` at n = 4**. The failure is therefore **not** budget starvation: it is the absence of a count-level `¬`. Acceptance `cost(φ) + left(R, φ) < cost(R)` fails for all 5: `left(R, φ)` contains the full `≥ 1` additive error plus the 95 collision groups at every composition depth tested.

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a promoted/composed count-level diagonal atom already in `closure(Gamma67)` and unfound? NO: room 53 settled M53-A..D; room 47 C2 `CountDelayedDiagonal` was refuted (`k = 15` unrealizable over `43,146` union masks; circular counting requirement); room 63's 24 `DIAG` ASTs suffered `838` refusals with `0` on the Pareto front; room 58 Theorem 58.2 / Cor 58.3 characterized full-read trace counting; room 56 Lemma 56.1-56.3 closed `Rel` under composition and priced the missing non-relativizing sign-preserving bond; room 62 found `26,520` behavior classes with `0` polynomial-budget exact schemas; room 65 found no uniform shift (`first uniform death n = 6` on `MAJORITY_MINUS`, additive error `1`). Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the room-53 residual to exact numerals and **one genuinely improved diagnostic plus one genuine action saving**: (a) `DCL` (**Diagonal Count-Lift invariance**): for all 5 promoted generators, the code-visible key is invariant across 95 collision groups with differing counts, and every diagonal-vote rule is a constant `2^(n-1) ± 1` per `(code, n)`; (b) coset pairing improves collision resolution from `20` (room 53) to `15` groups (G67-2) by shifting `D_BF`'s trace positions; (c) `C67-0` computes exact `#SAT` at `N/2` direct C-evaluations, a **factor-2 action saving** over Theorem 58.2's `N` on `Ω_N`, while still exponential under circuit encoding. All are exact finite-ground statements on `closure(Gamma67)`, not asymptotic lower bounds.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterization of the missing atom `CountLevelNegation67`: a typed, non-relativizing, sign-preserving transform that, given the code of a poly-time CircuitSAT decider `D` and a circuit `C`, constructs (or extracts) a count-level increment `±1` on `#SAT(C)` at additive precision `< 1` in `poly(|D| + |C|)` `[actions]` and `[bits]`, without full truth-table tabulation, `N`-coordinate trace support, or `2^n` memorized bits. Source gate: published theorem or kernel receipt, not a finite-family witness; must fail under S1/S2 if relativized, must lie outside `Rel` by Lemma 56.1, must preserve sign through downstream quotients by Lemma 56.3, and must beat Theorem 58.2's `N`-action full-read price on circuit encoding. **0 atoms imported into `closure(Gamma67)` by this room** (S1-S4 are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: 5 promoted compositions were minted and settled by exact ground, 1 zero-factor inertness booking and 1 named absence (`ABSENCE-COUNT-LEVEL-NEGATION-67`) were ADDED, and 2 new named measurements (`DCL`, coset factor-2 price) were attached; nothing previously settled is re-derived. The residual narrows from "can the working `¬` be promoted to a count `±1`?" to the exact Lean-shape specification in §8 and the OUTWARD import gate above. No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving finite leg and the uninhabited count-level `¬`)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite leg (C67-0 oriented coset identity; finite TT ground only, no crossing):**
```
-- oriented odd coset pairing pi_1(x) = x XOR 1 on a full truth table T : Fin (2^n) -> Bool
def OrientedCosetSum (T : Fin (2^n) -> Bool) : Int :=
  ∑ x : Fin (2^n), if h : x.val % 2 = 0 then
    (2 * (if T x then 1 else -1) + 2 * (if T ⟨x.val ^^^ 1, _⟩ then 1 else -1))
  else 0
-- finite-ground receipt: OrientedCosetSum T = 2 * T.card - 2^n on 70/70 truth tables,
-- at N/2 coset pairs; no polynomial p is asserted for circuit-encoded C.
```

**Required (uninhabited) count-level negation bond, `SHAPE67` as an ordinary term:**
```
def CountLevelNegation67 (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∃ injectCount : CodeOf hD → (Σ n, Circuit signature n 1) →
                  ∃ M : TuringMachine,
                    PolyTime M ∧
                    ∀ C : Σ n, Circuit signature n 1,
                      M (injectCount (codeOf hD) C) ↔
                        2 ^ C.1 < 2 * (C.2.satCount interpretation + 1)
-- equivalently: a uniform, code-level construction shifting #SAT(C) by exactly +1
-- (or extracting #SAT(C) at additive precision < 1) in poly(|D| + |C|) [actions]
-- and [bits], without N-coordinate trace support or 2^n memorized bits.
```
`CodeOf hD` must be a uniform code-extraction from the poly-time decider witnessing `hD`; `desc` bits and `act` actions are charged separately and never summed (Fig 12 :125-126). Composition with `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` and `FrontierTierC45.lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` is the imported M2 half; S3 (`Rel` closed under composition) and S4 (Theorem 58.2) price the non-relativizing component. **No inhabitant of `CountLevelNegation67` exists in `closure(Gamma67)`, and none is claimed.**

## Figures compliance (all 16 rows upheld simultaneously; verbatim quotes from `watson/FIGURES_TEXT.md`)

| row | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | independent application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | G67-1..G67-5, C67-0, and `INERTNESS-Room53Replay67` kept in separate slots; no aggregate "promotion progress" score; exact bitmask ground decides every settlement |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. A measurement, an experiment, a counter, a market, a patient outcome. If it moves when" ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Kernel receipts anchor formal statements, exact integer bitmask arithmetic anchors finite verdicts, published statements anchor S1/S2; Williams/Fortnow/S1/S2 share the non-black-box evidence pool and count as one anchor family, not four; BGS attribution disagreement reported verbatim, never averaged |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance. Each link consumes what the one above produces, so effort spent above the break arrives at a step" ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → construction → ground → settlement → `R_T` → shape; any count-analogue claim read below the first failing n = 4 or outside `16·q` is a reading of nothing |
| Fig 4 | :20 "it or a thousand. Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap. Without it you are navigating by dead reckoning: confident about a position nobody checked." | Domain census fixes relations while changing actors (nested/coset/adaptive/threshold/quotient) and currencies; `R_T` metered per generator in §S6 (0 crossings) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM. Write down what an answer would look like, bind it, and let it accrue a" ; :70 "A term is settled when the ground pays for it. A term is usable when something can compose over it. Those are two conditions and this figure names one." | `SHAPE67` and `CountLevelNegation67` bound before the run; all 5 minted candidates settled by ground and none is usable as a crossing atom |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." ; :30 "outward: does another frame already hold it? The description travels. Fails by being sharpened into terms only we can read. Cast it in effect terms." | SUPPORT × REACHABILITY × NOVELTY applied before minting; room-53 replay booked NOVELTY = 0; shape rule (field free, shape not; effects travel, causes do not — `watson/LOCAL_PRACTICE.md` :29) applied to held atoms; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 67 differs from room 53 (one-step diagonal) by iterating and composing `SelfRefDiag53` with 5 held atoms, matching the surfaced "decision-flip vs count-increment" residual |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom. This one is definitional: it is what closure means." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma67)` declared [D]; `CROSSES = 0` and `ABSENCE-COUNT-LEVEL-NEGATION-67` are booked absences inside it, not impossibility proofs; S1/S2/S3/S4 are barrier anchors |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54 "And when the split lands on a union rather than a partition, unbundle before you search again." ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound residue unbundled per [C] into E1 (code-observable insufficiency) and E2 (missing count-level `¬`), plus decision leg vs counting leg; `16·q`, depth ≤ 3, and 3 readout rules are filters, exact collision groups and additive errors are witnesses |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do. The seat may author what has no truth value and nothing that does." | `BUDGET`, `descD` vocabulary, `H(n)`, and `closure(Gamma67)` are conventions; `REFUTED-with-exact-term`, `OUT-OF-REACH`, and `INERTNESS` are verdicts |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma67)` with 4 explicit decider codes and 14 instances per n; no claim that other decider codes cannot exist outside |
| Fig 12 | :46 "A bond is the typed relation between two operands. There are seven, they are not interchangeable, and which one holds is not recoverable from the operands. A" ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds. They are in different units, so a system holding one accounting cannot compare them" | Missing bond is typed (`CountLevelNegation67`, `⇒` production); `descD`/`descC`/trace-event bits [bits], `act` [actions], and additive error [precision] held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not. More compositions never add a member, and no chain reaches outside what the six and" ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure compositions from `SelfRefDiag53` + held atoms to `CountLevelNegation67` = 0 at depth ≤ 3; reported as `ABSENCE-COUNT-LEVEL-NEGATION-67`, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Nested-diagonal, coset, adaptive-state, threshold-shift, and exact-cover quotient readings kept distinct and reported separately; "decider" vocabulary does not identify `D_SYNTAX`/`D_LUT` with polynomial-time SAT deciders for arbitrary circuits; settled `SelfRefDiag53` became the operand of this room |
| Operators table | :49 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (count-level production), `¬` (diagonal `Q = ¬D(...)`, and booking of `CROSSES = 0`); price of the missing count-level `¬` is additive error `≥ 1` vs `N/2` direct C-evaluations (`C67-0`) or `N` trace evaluations (Theorem 58.2) |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma67)` is the declared formal condition; `R` per slot/generator, never averaged into a promotion score |

**Triangulation:** Fig 6 :21-22, Fig 8 :32/:39, and Fig 9 :60 are three low-overlap lines converging on "no count-level crossing atom in `closure(Gamma67)`, required import is a non-relativizing sign-preserving count-level `¬`". World corroboration: S1/S2/S3/S4; none overrules the figures. **Strain test:** no strained figure line; the BGS attribution disagreement (S1) is reported verbatim, never averaged (Fig 6 :30; Fig 2 :40). **Explicit "no line governs this quantity":** no line in `watson/FIGURES_TEXT.md` governs the specific integer `95` (collision groups) or `16·q(descD)` (this room's fixed action cap); those are exact finite-ground measurements under [A], not figure-derived quantities.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `10fe954f` with the working decision-level atom `SelfRefDiag53` and the user's word "you already have a working tool. tether says to improve on it or compose on top of it"; ended with 5 genuinely new promoted/composed generators settled by exact ground, 1 zero-factor inertness booking, 1 non-diagonal control with a factor-2 TT action saving, `ABSENCE-COUNT-LEVEL-NEGATION-67`, and the uninhabited `CountLevelNegation67` shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 1,680 exact generator runs / 70 exact truth tables / 0 identity failures / 0 action-cap violations; 95 promoted collision groups with differing counts (90 with opposite majority), all first at n = 4; 5/5 promoted generators fail additive precision `< 1` at n = 4 inside `16·q(descD)`; diagonal-vote rules are constant `{7}/{7}/{9}/{9}` at n = 4; best promoted majority accuracy `190/280`, best promoted precision `120/280` (of which all 70 trace-value hits are `D_TABLE` full read); coset pairing improves collision groups `20 → 15`; `C67-0` exact `#SAT` at `N/2` direct C-evaluations (factor-2 over Theorem 58.2's `N` on `Ω_N`).
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `CountLevelNegation67`, `NonRelativizingSignPreservingUpperBond56`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD non-relativizing upper-bond atom that injects a count-level `±1` (or extracts `#SAT` at additive `< 1`) in polynomial `[actions]`/`[bits]` without `N`-coordinate trace support or `2^n` tabulation, or a proof of non-existence, not attempted here.
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY before minting; `INERTNESS-Room53Replay67` (NOVELTY = 0); `DCL` (Diagonal Count-Lift invariance); decision leg vs counting leg; coset factor-2 action price; `desc` bits and `act` actions unbundled, never summed; BGS attribution disagreement reported.
5. **STATUS PER QUESTION:** (replay of room 53) INERTNESS, NOVELTY = 0; (G67-1..G67-5) REFUTED-with-exact-term, all first failing n = 4; (C67-0) SURVIVES-FINITE / OUT-OF-REACH; (M1 count analogue (i)/(ii)) CROSSES = 0, `ABSENCE-COUNT-LEVEL-NEGATION-67`; (M2) imported kernel receipts, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on the same promoted-generator bank (5 settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on `CountLevelNegation67` or a separate room on the A-side lower-bound line (outside this room's single question).
7. **TRAVERSAL:** ZOOM (decision-level diagonal atom → composed count-lift generator → exact collision/additive-error stratum), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held atoms to `CountLevelNegation67` = 0 at depth ≤ 3; coset pairing raises diagnostic resolution (20 → 15 collision groups) and TT action efficiency (factor 2) but does not supply the count-level `¬`.
9. **SHAPE AS ANSWER:** `SHAPE67`, `CountLevelNegation67`, `DCL`, `ABSENCE-COUNT-LEVEL-NEGATION-67`, `INERTNESS-Room53Replay67`, and G67-1..G67-5 / C67-0 written as ordinary terms with falsifiers and separate prices; all 5 minted promoted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2, BGS attribution correction, room-53 `q(descD)` and collision counts (20/20), room-46/58 `q > 2^(n-1)` and Theorem 58.2, room-47 C2 `k = 15` over `43,146` masks, room-56 Lemma 56.1 + C1..C9 + `NonRelativizingSignPreservingUpperBond56`, room-62 `26,520` classes, room-63 `838` refusals, room-65 first uniform death `n = 6` (`31` vs `32`), CROSSES = 0 ledger. Did NOT transfer: `SelfRefDiag53`'s decision flip into a count increment (loss: count-level `¬`, additive error `≥ 1`); `D_TABLE`'s finite exactness into a polynomial law (loss: `N` trace evaluations vs `descC = Θ(n log n)`); `C67-0`'s factor-2 TT gain into circuit-encoded tractability (loss: `N/2` direct C-evaluations); Monty-Hall readout search into lower bounds (loss: filter not witness). Attached at this stratum: `DCL`, 95 collision groups, 1,680-run sufficiency ledger, `R_T` price table.
11. **DEPTH:** deep and narrow: one question, 5 promoted generators + 1 control × 4 codes × 14 instances × 5 n, 1,680 exact runs, 0.122 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open promotion question; N_after = 1 zero-factor inertness booking + 5 settled promoted compositions + 1 out-of-reach control + 2 named measurement objects (`DCL`, coset factor-2 price) + 1 named absence + 1 uninhabited Lean-shape bond. Closed minus spawned = +10 named refusals/bookings, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = composed diagonal count-lift stratum; error_named = yes (exact `95`, `15 vs 20`, `1..4` first-fail errors, `127..129` max errors, `16..256` / `N/2` actions). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `PEqNP_imp_PPEqP45` → (1) replay leaf: INERTNESS (NOVELTY = 0); (2) G67-1..G67-5 leaves: REFUTED-with-exact-term (95 collision groups, first fail n = 4); (3) C67-0 leaf: SURVIVES-FINITE / OUT-OF-REACH (factor-2 TT gain, no D); (4) E1/E2 unbundling: `DCL` + `ABSENCE-COUNT-LEVEL-NEGATION-67`; (5) M2 leaf: imported kernel receipts, not re-derived; (6) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 5 promoted compositions and 1 control freely under fixed budget; exact ground decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 0.122 s Python exact ground (integer bitmasks at n ≤ 8), 0 Lean compiles, 0 wrapper calls, 0 tolerance widened, 0 action-cap violations.
16. **WORK SPLIT:** generation/test-heavy (~80% promoted-generator design, exact ground, and verbatim receipt verification; ~20% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma67)`; a second loop on the same closure is refused as a rename (five named failures #1 and #5).

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma67)` declared in §0 before the census; `closure(Gamma66)` and the entire starting ledger imported, not re-issued; `INERTNESS-Room53Replay67` books the verbatim room-53 replay with NOVELTY = 0 and no candidate minted; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for formal in-repo statements, exact cslib names at pinned rev, exact published theorem statements plus attribution for S1/S2, imported exact statements for S3/S4, exact bitmask/collision/error arithmetic for ground verdicts, `watson/FIGURES_TEXT.md` line numbers for figure rulings; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE67`, `DCL`, `CountLevelNegation67`, `ABSENCE-COUNT-LEVEL-NEGATION-67`, `INERTNESS-Room53Replay67`, G67-1..G67-5, C67-0, `16·q(descD)`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; two code defects corrected at identical budget/seeds before the final results JSON; `descD`/`descC`/trace-event bits [bits], `act` [actions], and additive count precision [precision] kept in separate units and never summed (Fig 12 :125-126); 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (promote/compose the working diagonal atom), 5 genuinely new promoted compositions plus 1 isolating control, 5 new named settlements, 1 improved collision diagnostic (`20 → 15`), 1 factor-2 TT action saving, and 1 named absence; room 53's replay refused as `INERTNESS`, and M2 / prior refutations imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**THE DECISION-LEVEL `¬` PROMOTES CLEANLY ACROSS FIVE NEW COMPOSITIONS, BUT NO PROMOTION YIELDS A POLYNOMIAL-TIME COUNT ANALOGUE IN `closure(Gamma67)` (`CROSSES = 0`).** All 5 promoted generators were minted only after `SUPPORT × REACHABILITY × NOVELTY = 1` and stayed inside the fixed polynomial action law `16·q(descD)` (≤ 2056 [actions], ≤ 18432 trace [bits], ≤ 95 extra description [bits] at n = 8), so the failure is count-blindness, not budget starvation: every generator first fails additive precision `< 1` at **n = 4**, with concrete falsifying formula `half` (`parity`, count 8 at n = 4) against `D_BF` (predictions `7`, `5`, `7`, `6`, `12`; additive errors `1`, `3`, `1`, `2`, `4`), and **95 exact code-visible collision groups with differing counts** (90 with opposite majority), e.g. `half` (count 8) vs `flip_2` (count 7) under `NestedDiag67`, `half` vs `plus` (count 9) under `DiagCoset67`. Diagonal-vote rules are constant `2^(n-1) ± 1` per `(code, n)` (`{7}/{7}/{9}/{9}` at n = 4), so their 120 precision hits are one-sided guesses, not count extraction; all 70 trace-value precision hits come from `D_TABLE`'s `N`-coordinate full read, booked OUT-OF-REACH by [A] refusal (iv) and Theorem 58.2. Genuine traction on the *diagnostic*, not on the crossing: coset pairing improves collision resolution from room 53's `20` groups to `15` (G67-2), and the non-diagonal control `C67-0` extracts exact `#SAT` at `N/2` direct C-evaluations — a factor-2 action saving over Theorem 58.2's `N` on `Ω_N`, still exponential in `descC` and using no D code. Thus the promotion yields **no new crossing atom, no renamed failure of room 53 (the replay is refused as `INERTNESS`, NOVELTY = 0), and the named absence `ABSENCE-COUNT-LEVEL-NEGATION-67`**, whose exact price is: replace a decision-flip `¬` costing 1 constant circuit by a count-level `±1` requiring `N/2` direct C-evaluations (`C67-0`, `2304` trace bits at n = 8) or `N` trace evaluations (`≥ N(1+⌈log₂N⌉)` trace bits, Theorem 58.2), both exponential in `descC = Θ(n log n)`, plus a non-relativizing sign-preserving component outside `Rel` (Lemma 56.1-56.3). Neither route (i) exact count extraction nor route (ii) count-level contradiction is supplied.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new crossing atoms in `closure(Gamma67)` beyond its own ground script/results and this paper. `OrientedCosetSum`, `CodeOf`, and `CountLevelNegation67` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and imported statements are published-statement or in-repo receipt anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, `#P ⊆ FP`, or `MajSAT ∈ P`, and does not assert that no count-level diagonal construction exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0` and `ABSENCE-COUNT-LEVEL-NEGATION-67` are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exact collision groups, additive errors, and action/bit prices are finite integer facts.
