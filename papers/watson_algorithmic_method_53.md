# WATSON ROOM 53: algorithmic method on the decider's code (records-only)

MODE: grounded. Tier C. Records-only room: no `.lean` file edited, no Lean build launched, no kernel receipt produced, no existing paper or script modified. Deliverables: this file plus `scripts/newmath_53_ground.py` and its exact output `scripts/newmath_53_ground_results.json`. LOCAL COMMIT ONLY (no push; main session pushes sequentially). No P = NP claim and no P != NP claim.

```
DECIDES:     if exact finite ground + code-inspection show that exploiting a
             poly-time SAT decider's CODE (Williams-style non-black-box
             diagonalization against the machine, not black-box oracle access)
             yields exact #SAT / majority within the fixed action budget
             -> name the surviving mechanism and its exact unpaid residual;
             if all manufactured code-inspection maps are killed by exact
             failing terms or reduced to finite-family memorization / full
             truth-table tabulation -> book the named refusals and OUT-OF-REACH
             verdicts, leaving PEqNP_imp_PPEqP45 uninhabited (A != B: different
             acts, so the ground test was run). SUPPORT x REACHABILITY x
             NOVELTY is evaluated BEFORE minting; any zero factor books
             INERTNESS-<name>53 and mints no candidate for that item.
HOURS:       one records-only derivation + one exact Python ground test
             (0.007 s wall clock; 55 exact circuit instances, 220 exact
             decider runs over 4 explicit decider codes, 0 identity failures,
             20 trace-support collisions and 20 diagonal collisions with
             opposite majority, 0 decision-compilation failures, 165 counting
             mismatches, 15/15 finite-family table hits). 0 Lean compiles,
             0 wrapper calls, 0 kernel receipts.
PRIOR CASE:  HEAD 5524fffc: p_vs_NP_conditional45 (hAbs) (hPP) : P encCNF !=
             NP encCNF; Lemma 17.7 PP = P <=> #P = FP kernel-checked
             (50d8329c, e6417d03); papers/circuit_angle_relativization.md
             (CROSSES = 0 across 9 named candidates; required ingredient =
             non-relativizing upper-bound decision-to-counting bond at additive
             precision < 1); papers/watson_candidate_46.md (3 candidates
             REFUTED; exact standing falsifier q > 2^(n-1) for relative-error
             approximation; finite all-NO adversary); papers/newmath_49.md
             (priced spec U49 = (A49, B49)); papers/watson_lambda_production_50.md
             and papers/watson_lambda_circuit_51.md (C-EXIST refuted by ELCS,
             C-PROD uninhabited); papers/loop_algorithmic_method.md and
             papers/loop_williams_sources_01.md (Williams algorithmic method).
ANALOGUE:    a locksmith who reads the lockmaker's workshop notes is not
             weighing the contents of every lock (actors: decider code /
             its evaluation trace / the instance circuit; currency: description
             bits of the code separate from D-actions and trace evaluations,
             additive precision < 1 for the count; anchor: exact bitmask
             enumeration over all 2^n inputs). Code access changes what can be
             seen, not what the code measured. Monty-Hall fractional coverage
             is search only ([B]).
LIMIT:       closure(Gamma53) is declared as a formal condition per room ([D]);
             outside it the universe is unclosed and a compound of infinity.
             Every finite-ground settlement below is a formal condition on
             this declared closure and fixed budget, never an impossibility
             proof for arbitrary polynomial-size circuits. The surviving
             finite-family readings are NOT crossings: no non-relativizing
             upper-bound decision-to-counting bond is supplied or claimed.
```

## 0. Before-room declarations: verbatim [A]-[D], fixed budget, shadow test, closure, anchor currency

Between-room questions from the user, quoted verbatim and applied below:

- **[A]** "the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;"
- **[B]** "Monty-Hall fractional coverage is legit as search, not as a proof obligation;"
- **[C]** "two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;"
- **[D]** "unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room."

### [A] Fixed budget, declared BEFORE the first run (never widened post-hoc)

`BUDGET` is hard-coded at the head of `scripts/newmath_53_ground.py` and emitted verbatim into `scripts/newmath_53_ground_results.json`:

| item | fixed value | exact outcome |
|---|---|---|
| B1 max n, exact full truth-table enumeration | n ≤ 8; `n ∈ {4,5,6,7,8}` | reached exactly (`2^n = 16, 32, 64, 128, 256`) |
| B2 decider codes per n | 4: `D_BF`, `D_TABLE`, `D_SYNTAX`, `D_LUT` | 4 used at every n |
| B3 instance families per n | 3 named (`half`, `plus`, `minus`) + 8 fixed single-flip positions; ≤ 11 per n | 11 used at every n; 55 total |
| B4 fixed action budget | `q(descD) = 8 * descD + 32` [actions], where `descD` = decider program bits in a fixed instruction vocabulary | 160..320; all 220 decider runs inside budget |
| B5 wall-clock cap | 600 s, hard abort → `BUDGET_ABORTED` + refusal booked | 0.007 s, `status = OK` |
| B6(i) identity tolerance | **0** failures allowed, exact integer bitmask arithmetic | 0 failures on 55 exact count identities + 220 exact decider runs |
| B6(ii) precision | strict majority `2^n < 2 * count` at `count ∈ {2^(n-1)-1, 2^(n-1), 2^(n-1)+1}`; additive precision `< 1` | held |
| B6(iii) refusals booked before the run | (i) black-box oracle search-to-count is not code inspection; (ii) multiplicative approximation is not additive precision `< 1`; (iii) finite-family memorization is not a uniform construction; (iv) full truth-table tabulation is not a polynomial action law; (v) finite ground is not an asymptotic proof or kernel receipt; (vi) restricted-class / restricted-decider success is not general M1; (vii) no sliderule re-widening after any number | all enforced |
| B6(iv) two currencies | `desc` [bits: decider code length, circuit description, table bits] and `act` [D-actions / trace evaluations] reported separately, **never summed** (Fig 12 :125-130) | held apart |
| B6(v) claim boundary | no P = NP / no P != NP claim | held |

**No re-widening and no post-hoc re-scoping.** One code-defect correction occurred before the first results JSON was emitted: the initial `run_M53_C` unrolled an empty trace to a constant-FALSE circuit, contradicting `D_SYNTAX`/`D_LUT`'s TRUE decision (110 decision-leg failures); it was corrected to unroll an empty trace to the constant-`sat_bit` circuit at **identical budget, identical seeds, identical instruction vocabulary**, and the re-run gave 0 decision-leg failures. No bound, sample size, `q(descD)` coefficient, or tolerance was widened.

- **[B] Monty-Hall fractional coverage.** The 8 single-flip positions per n are a fixed search/selection diagnostic used to locate discriminating instances, not a proof obligation and not a receipt. All settlements below are discharged by exact integer bitmask identities, exact trace/diagonal collision witnesses, exact additive count errors, or verbatim published theorem statements.

- **[C] Two independent moves — unbundle-vs-import — when a compound residue is actually two named errors.** The compound residue "algorithmic method on the decider's code" splits into two named errors with different currencies, separated before minting:
  1. **M1 (open, non-relativizing upper-bound bond):** `PEqNP40 → PPEqP43`, i.e. `CircuitSAT ∈ P (encCircuit 1) ⇒ MajCircuitSAT ∈ P (encProd ...)` at additive precision `< 1` over arbitrary poly-size circuits. This room manufactures code-inspection candidates for M1 only.
  2. **M2 (settled, relativizing hub):** `PP = P ⇔ #P = FP` (Arora-Barak Lemma 17.7; kernel `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` at `50d8329c`, `FrontierTierC43.sharpPEqFP43_imp_pPEqP43` at `e6417d03`). **IMPORTED**, never re-derived, never counted as traction on M1.
  3. A second unbundling inside M1 separates **code-visible information** (`descD` bits and the trace/diagonal query sequence exposed by D's code) from **decision actions** (`act`: D invocations / trace evaluations), and separates the **decision-compilation leg** of M53-C from its **counting leg**. UNBUNDLE supplies no bond; IMPORT-OR-ABSENCE imports M2 and books the absence of a crossing atom in `closure(Gamma53)`.

- **[D] Closure declared as a formal condition per room; unclosed-universe / compound-of-∞ caveat.** `closure(Gamma53)` = `closure(Gamma51)` (`5524fffc`: in-repo TierC up to `FrontierTierC45`, TierB CLOSED at `3a4d9136`, `papers/circuit_angle_relativization.md`, `papers/downloads_reference_scan.md`, `papers/banked_new_math_derivation.md`, `papers/watson_new_math_T.md`, `papers/watson_candidate_46.md`, `papers/newmath_49.md`, `papers/newmath_48.md`, `papers/watson_lambda_production_50.md`, `papers/watson_lambda_circuit_51.md`, pinned cslib rev `4e3058677529fddd9cbef66184387b976c00e4b0`, finite 135-PDF shelf, rooms 46/48/50/51 ground scripts and results) + this room's `scripts/newmath_53_ground.py`, `scripts/newmath_53_ground_results.json`, `papers/watson_algorithmic_method_53.md`, and the three published statements cited in §0 (Fortnow 2018, Beigel 1994, folklore oracle). Outside `closure(Gamma53)` the universe is **unclosed and a compound of infinity**: all polynomial-size circuit families, all decider programs, all asymptotic price laws, and the evolving literature are not closed by this declaration. Every "REFUTED", "OUT-OF-REACH", or "CROSSES = 0" below is a formal condition on this declared closure and fixed finite ground, never a mathematical impossibility theorem outside it.

- **Anchor currency (five named failures, rule ii).** Formal in-repo statements anchor to kernel receipts (EXIT = 0, trio axioms `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`); cslib statements anchor to exact declaration names at pinned rev; textbook and barrier statements anchor to published theorem statements plus exact page/URL; finite-ground identities anchor to exact bitmask/collision/error computations in `scripts/newmath_53_ground_results.json`. No citation is promoted to a kernel receipt, and no kernel term is demanded for a finite enumeration.

### DECISIVE SHADOW TEST (run FIRST, before minting)

| shadow item | exact statement | verdict in this room |
|---|---|---|
| **S1 folklore oracle** | `∃ A, P^A = NP^A` and `PP^A != P^A` | **REFUTES** every candidate that treats the SAT decider as a black-box oracle. Distinct from BGS 1975's TQBF/PSPACE collapse oracle, which satisfies `PP^A = P^A` and does **not** witness `PP^A != P^A`. Attribution corrected in `papers/circuit_angle_relativization.md` §6.1/6.2; **REPORT disagreement, never average**. Grade: published/folklore barrier statement, no kernel receipt. |
| **S2 Beigel 1994** | `∃ A, P^{NP^A} ⊄ PP^A` ("Perceptrons, PP, and the Polynomial Hierarchy", Comput. Complexity 4:339-349) | **REFUTES** black-box polynomial-many NP-query search-to-count. Published theorem statement. |
| **S3 Fortnow 2018** | For every deterministic TM `M`, there is `A` with `P^A = NP^A` such that `M^A` either does not compute `SAT^A` on all inputs or takes exponential time ("P = NP Need Not Give a SAT Algorithm", `blog.computationalcomplexity.org`, 2018-11-01, theorem and proof opened this room) | **SUPPORTS** the necessity of non-relativizing code-level reasoning even for pinning down a fixed SAT algorithm under `P = NP`; does **NOT** supply a decision-to-counting bond. Published theorem statement, no kernel receipt. |
| **S4 standing falsifier** | `watson_candidate_46.md` §4.5: multiplicative approximation at `count = 2^(n-1) ± 1` requires denominator `q > 2^(n-1)` | **IMPORTED**, not re-derived; excludes Stockmeyer relative error as additive precision `< 1`. |
| **S5 finite all-NO adversary** | `watson_candidate_46.md` §4.6: all-NO oracle transcript leaves `A_- = {v}` and `A_+ = {0,1}^m \ U` consistent while `|U| < 2^(m-1)` | **IMPORTED** scoped finite corroboration, not the general relativized separation. |

**Shadow-test consequence:** a construction that uses D only as an oracle cannot cross M1. A candidate can be considered for minting only if it consumes D's *code* (instruction structure, evaluation trace, or self-referential embedding of D). That is a necessary condition, not a sufficiency proof: Fortnow 2018 shows non-relativization is required; it does not say code inspection can count.

## Domain census (before any figure line)

- **R (residual), arity 3, symmetry, scale:** (a) the code of a polynomial-time SAT decider `D`, (b) the instance circuit `C` over `n` inputs, (c) a poly-time map `Π(D, C)` yielding the exact majority bit `2^n < 2 * satCount(C)` at additive precision `< 1`. Symmetry: `D` and `C` are NOT interchangeable (D's code is a machine description; C is the counted object); scale: uniform `poly(|D| + |C|)` action budget over arbitrary polynomial-size circuits, not a finite family and not an oracle transcript.
- **Decider-code domain:** actors = explicit decider programs `D_BF`, `D_TABLE`, `D_SYNTAX`, `D_LUT` in a fixed instruction vocabulary; currency = `descD` [bits] and evaluation trace support `S(D,C)` [positions/actions], never summed; anchor = exact deterministic execution in `scripts/newmath_53_ground.py`.
- **Circuit-count domain:** actors = `half`, `plus`, `minus`, `flip(x*)` bitmask truth tables; currency = exact integer `count`, `descC` [bits], additive error `|count - U_satCount|`; anchor = exact bitmask enumeration over all `2^n` inputs.
- **Diagonalization domain:** actors = self-referential circuit `Q(D,C) = ¬D(C)` and its query sequence `y_1, ..., y_k`; currency = diagonal D-actions and query-sequence length; anchor = exact collision groups with opposite majority.
- **Barrier domain:** actors = `P^A, NP^A, PP^A, P^{NP^A}`; currency = oracle queries + time; anchor = published oracle statements S1-S3 (no kernel receipt).
- **Partition or union (Fig 9 :54-58):** UNION with named compounds, unbundled per [C] (M1 open vs M2 imported; code-visible information vs decision actions; compilation leg vs counting leg). Dependency order (Fig 3 :20-23): shadow test → fixed budget → code/circuit ground → collision and error receipts → settlement → Lean-shape specification. A claim about asymptotic M1 read below the finite-ground break is a reading of nothing.

---

## S1 - PERCEIVE (step 1): the single question in effect terms

**SINGLE QUESTION.** Can a polynomial-time SAT *decider's code* (Williams-style algorithmic method / diagonalization against the machine, inspecting the decider's structure rather than treating it as a black-box oracle) be exploited to produce an exact `#SAT` / majority computation in polynomial time, i.e. a non-relativizing construction for `PEqNP_imp_PPEqP45 : PEqNP40 → PPEqP43`?

In effect terms, `P = NP` hands us a poly-time decider `D` for `CircuitSAT`. Black-box, `D` returns one bit per query and room 46's exact bound is `2^(n+1) - 2` decision calls against `q(d) = 8d + 32` (and relative-error approximation needs `q > 2^(n-1)`). The code-inspection hypothesis is that reading `D`'s program structure — its branch structure, evaluation trace, compiled computation, or a self-referential diagonal embedding of `D` — extracts the high-order count bit `2^n < 2 * satCount(C)` at polynomial action price, at additive precision `< 1`, for arbitrary poly-size circuits.

**Shape as an ordinary bound term (`SHAPE53`, Fig 5 :65-66):** slots = `(D : code of a poly-time CircuitSAT decider, C : arbitrary poly-size Circuit signature n 1)`; bond = `⇒` (non-relativizing code-to-majority production, `⇒` not `→`); falsifiers = S1 (`P^A = NP^A, PP^A != P^A`), S2 (Beigel 1994), and exact trace/diagonal collision groups; prices = `descD` [bits] separate from `act` [D-actions] and additive count precision `< 1`; exact ground witness = `half` (`2^(n-1)`, FALSE) vs `plus` (`2^(n-1)+1`, TRUE) vs `minus` (`2^(n-1)-1`, FALSE), plus the 8 single-flip circuits per n. Bound before the run; it accrues a residual like any other term.

## S2 - ROUTE (step 2): sorting the mechanisms before minting

| named mechanism | ROUTE kind | reason (residual shape) |
|---|---|---|
| black-box SAT-oracle search-to-count (`SelfReduceDPLL46` / C1) | **REFUTED** (not minted) | shadow test S1/S2 + room 46 exact term `2^(n+1)-2`; not code inspection; booked `INERTNESS-BlackBoxCount53` in §S3 |
| `TraceSupportCount53` (M53-A): read majority from D's code + evaluation trace | **BROKEN · mechanism** | code-visible trace supports collide on opposite-majority instances; a new counting bond is owed |
| `SelfRefDiag53` (M53-B): Williams-style diagonal circuit `Q(D,C)` embedding D's code | **BROKEN · mechanism** | the diagonal fixed point is count-blind; it proves a contradiction against a class, not a count |
| `CodeUnroll53` (M53-C): compile D's code into a circuit `U_D` and read its weight | **BROKEN · rebinding** (compilation leg survives) | compilation decides SAT exactly (0 failures), but its `satCount` is the count over D's trace support, not over all `2^n` inputs |
| `CodeTableRead53` (M53-D): read a hardwired majority table in D's code | **BROKEN · rebinding** (finite survivor) | exact on the 3 named families at 3 bits, but full single-flip coverage needs `2^n` table bits; finite memorization, no uniform bond |
| Williams/CTW restricted-class SAT algorithms → lower bounds (C4/C5) | **TRANSFERRED** (wrong direction, not minted) | `circuit_angle_relativization.md` C4/C5: `NEXP ⊄ ACC⁰ ∘ THR` from fast restricted SAT; exact failing term "lower-bound direction vs upper-bound direction" |

## S3 - MINT (step 3): SUPPORT × REACHABILITY × NOVELTY BEFORE minting

Per the mandatory guard, every candidate is scored on all three factors **before** any candidate is minted. A zero in any factor forces `INERTNESS-<name>53` and mints NO candidate for that item. MDL bargain: `cost(φ)` charges `descD` bits and `act` actions separately; `cost(R)` is the unattached non-relativizing decision-to-majority bond; acceptance `cost(φ) + left(R,φ) < cost(R)` is claimed only by manufacture and decided by the ground (Fig 2 :45, Fig 9 :60).

| candidate | SUPPORT (≥1 concrete atom/receipt) | REACHABILITY (exact test within fixed budget) | NOVELTY (not a relabeling of C1-C9) | product | verdict before minting |
|---|---|---|---|---|---|
| **INERTNESS-BlackBoxCount53** (baseline: black-box oracle search-to-count) | 1 — room 46 `SelfReduceDPLL46`; cslib `SharpP.exists_deterministic_approxCount_of_NP_subset_P` | 1 — S1/S2 shadow test + room 46 §4.6 finite all-NO adversary | **0** — verbatim relabeling of `circuit_angle_relativization.md` C1 and room 46 C1 (`2^(n+1)-2` calls) | **0** | **INERTNESS: mint NO candidate** (zero factor = NOVELTY) |
| **M53-A `TraceSupportCount53`** | 1 — `loop_algorithmic_method.md` (instrument readings, Fig 6 :32-35); room 46 §4.2 (branch trace `2^(n+1)-2`); Fortnow 2018 (fixed decider code is non-relativizing) | 1 — exact trace-support collision + 3 readout rules + single-flip separation deficit on 4 codes × 11 instances × 5 n | 1 — C1 prices SAT *calls*, C2 the `2^n` ANF array, C3 hash buckets; none reads a decider's evaluation-trace support as the counted object | **1** | MINT |
| **M53-B `SelfRefDiag53`** | 1 — `loop_williams_sources_01.md` (opened Williams, "Non-Uniform ACC Circuit Lower Bounds", CCC 2011 / JACM 2014); `loop_algorithmic_method.md` Theorem 2.1 (Williams CSL 2015); `circuit_angle_relativization.md` C4/C5; Williams CACM 2018 ("Given the code of your black-box SAT algorithm A, one can note the sequence of k-bit inputs y1, y2, ... that A calls the oracle on...") | 1 — exact diagonal circuit `Q(D,C) = ¬D(C)`, query-sequence collision groups, `2^n` minimum diagonal actions | 1 — C4/C5 use code inspection for a restricted-class **lower bound**; M53-B aims diagonalization at the **upper-bound counting** direction (C4's exact failing term is "lower-bound direction vs upper-bound direction") | **1** | MINT |
| **M53-C `CodeUnroll53`** | 1 — Fortnow 2018 (no fixed relativizing SAT algorithm); `FrontierTierC40.sharpPSubsetFP40_imp_pEqNP40` (decision-to-count direction); rooms 48/50/51 syntax-indexed production shape | 1 — exact `U_D` decision identity + `satCount(U_D)` vs `satCount(C)` additive error on 220 runs | 1 — C7/C8/C9 are class equalities; C6 is relative approximation; none compiles a decider's code into a circuit and audits its counting weight | **1** | MINT |
| **M53-D `CodeTableRead53`** | 1 — explicit `D_LUT` code atom (3-bit majority table) + [B] search diagnostic | 1 — exact 3-bit vs `2^n`-bit memorization price at n = 4..8 | 1 — finite-family code lookup appears nowhere in C1-C9 | **1** | MINT (settled OUT-OF-REACH in §S5) |

**Product verdict before minting:** 4 candidates have `SUPPORT × REACHABILITY × NOVELTY = 1 × 1 × 1 = 1` and are minted below; the black-box baseline has product `0` (NOVELTY = 0) and is booked as `INERTNESS-BlackBoxCount53` with no candidate minted. Minting is free; the ground decides (Fig 2 :45).

## S4 - ACCEPT (step 4) and S5 - SETTLE (step 5): exact finite-ground receipts

Script `scripts/newmath_53_ground.py`; exact output `scripts/newmath_53_ground_results.json`; Python exact integer bitmask arithmetic, 0.007 s, `status = OK`, `budget_aborted = false`, 0 identity failures. All 55 instances (5 n × 11) and 220 decider runs (55 × 4 codes) are inside the fixed `q(descD)` budget.

### S5.0 Ground conventions (fixed before the run)

Truth table `tt` = exact `2^n`-bit integer, bit `x` = `C(x)`; `count = tt.bit_count()`, `majority = (2 * count > 2^n)` (strict, matching cslib `MAJSAT : 2 ^ φ.vars.toFinset.card < 2 * SharpSAT φ`). Instances at each n: `half` = parity (count `2^(n-1)`, FALSE), `plus` = parity OR `[x=0]` (count `2^(n-1)+1`, TRUE), `minus` = parity AND NOT `[x=1]` (count `2^(n-1)-1`, FALSE), and 8 fixed single-flip circuits `flip(x*)` = parity XOR `[x=x*]` for `x* ∈ {0,1,2,3, 2^(n-2), 2^(n-2)+1, 2^n-2, 2^n-1}`. `descC` uses the room-46 gate-description convention (`3 + Σ_gates(3 + 2⌈log₂(n+g+1)⌉)`); `descD` = instruction count × `(3 + ⌈log₂(2^n+1)⌉)` bits plus optional table bits; `q(descD) = 8*descD + 32`. `descD`, `descC`, and `act` are reported separately, never summed.

Four explicit decider codes per n: `D_BF` (first-satisfying linear scan; total SAT decider on all `n`-input circuits; trace support = prefix up to first 1), `D_TABLE` (full tabulation, `exact_count_seen_by_code`; total SAT decider; trace support = all `2^n` positions), `D_SYNTAX` (syntax-tag decision; finite-family scoped; trace support = ∅), `D_LUT` (hardwired 3-bit majority table for `half`/`plus`/`minus`; finite-family scoped; trace support = ∅). `D_SYNTAX` and `D_LUT` return TRUE on every declared instance (all are satisfiable), so they are correct SAT deciders *on the declared finite family*, and their code exposes no count. Scoping is stated plainly: they are finite-ground witness programs, not polynomial-time SAT deciders for arbitrary circuits.

### S5.1 Exact ground identities

| n | instances | `2^(n-1)-1 / 2^(n-1) / 2^(n-1)+1` | `descC` (half / plus, minus) | `descD` (`D_BF`,`D_SYNTAX`,`D_LUT` / `D_TABLE`) | `q(descD)` (those / `D_TABLE`) | `2^n` |
|---|---|---|---|---|---|---|
| 4 | 11 | 7 / 8 / 9 | 30 / 61 / 61 | 16 / 24 | 160 / 224 | 16 |
| 5 | 11 | 15 / 16 / 17 | 41 / 74 / 74 | 18 / 27 | 176 / 248 | 32 |
| 6 | 11 | 31 / 32 / 33 | 54 / 87 / 87 | 20 / 30 | 192 / 272 | 64 |
| 7 | 11 | 63 / 64 / 65 | 67 / 100 / 100 | 22 / 33 | 208 / 296 | 128 |
| 8 | 11 | 127 / 128 / 129 | 80 / 117 / 117 | 24 / 36 | 224 / 320 | 256 |

55/55 exact count identities matched; 220/220 decider outputs matched SAT = TRUE; 0 identity failures (B6(i)).

### S5.2 M53-A `TraceSupportCount53`: trace-support insensitivity and single-flip deficit

**Exact collision receipt.** Grouping instances by `(code_id, trace_support_positions)` yields **20 collision groups with opposite majority** (4 per n × 5 n), one for each decider code at each n. At n = 4 and n = 8:

| n | decider | code-visible trace key | colliding instances (opposite majority in group) |
|---|---|---|---|
| 4 | `D_BF` | `(0, 1)` (trace evaluations = 2) | `half`, `flip_2`, `flip_3`, `flip_4`, `flip_5`, `flip_14`, `flip_15` (FALSE and TRUE) |
| 4 | `D_TABLE` | `(0,1,...,2^n-1)` (trace evaluations = 16) | all 11 instances (FALSE and TRUE) |
| 4 | `D_SYNTAX` / `D_LUT` | `()` (trace evaluations = 0) | all 11 instances (FALSE and TRUE) |
| 8 | `D_BF` | `(0, 1)` (trace evaluations = 2) | `half`, `flip_2`, `flip_3`, `flip_64`, `flip_65`, `flip_254`, `flip_255` |
| 8 | `D_TABLE` | `(0,1,...,255)` (trace evaluations = 256) | all 11 instances |
| 8 | `D_SYNTAX` / `D_LUT` | `()` (trace evaluations = 0) | all 11 instances |

Interpretation, stated precisely: the collision key is the **trace support (list of positions)**. `D_TABLE`'s trace *values* at all `2^n` positions do determine the exact count, but only because `D_TABLE` evaluated `C` on all `2^n` inputs. Three natural deterministic readout rules from trace support give aggregate mismatches over 220 runs: `rule_a_trace_ones_gt_zeros` = **65**, `rule_b_trace_len_gt_half` = **105**, `rule_c_trace_len_odd` = **100**.

**Exact single-flip separation deficit on baseline `half` (derived on already-run data, no extra executions under B3).** For every even-popcount `x*` (there are `2^(n-1)`), `flip(x*)` has count `2^(n-1)+1` (majority TRUE), so a trace-based map separates `half` from `flip(x*)` only if `x*` lies in `S(D, half)`; the deficit is counted exactly over all `2^(n-1)` even positions from the single recorded trace `S(D, half)`, while only the 8 budget-declared flip circuits per n were executed:

| n | even-popcount positions | `D_BF` missed / trace len | `D_TABLE` missed / trace len | `D_SYNTAX`, `D_LUT` missed / trace len |
|---|---|---|---|---|
| 4 | 8 | **7** / 2 | 0 / 16 | **8** / 0 |
| 5 | 16 | **15** / 2 | 0 / 32 | **16** / 0 |
| 6 | 32 | **31** / 2 | 0 / 64 | **32** / 0 |
| 7 | 64 | **63** / 2 | 0 / 128 | **64** / 0 |
| 8 | 128 | **127** / 2 | 0 / 256 | **128** / 0 |

**Settlement M53-A.** Split by [C] into two separately priced sub-variants:
- **M53-A1 (support-only readout): REFUTED-with-exact-term.** Failing term = `20` code-visible collision groups with opposite majority, and `2^(n-1) - 1 = 7, 15, 31, 63, 127` missed even-popcount flip positions (`D_BF`), `2^(n-1) = 8, 16, 32, 64, 128` (`D_SYNTAX`, `D_LUT`).
- **M53-A2 (trace-value readout, `D_TABLE`): SURVIVES-FINITE / OUT-OF-REACH.** Exact majority on all 55 instances at `act = 2^n = 16, 32, 64, 128, 256 ≤ q(descD_TABLE) = 224, 248, 272, 296, 320`, because the code itself tabulated all `2^n` values (`exact_count_seen_by_code`). Booked **OUT-OF-REACH as a crossing** by [A] refusal (iv) and Fig 9 :60: `2^n` trace evaluations is exponential in `descC = Θ(n log n)`; finite survival at n ≤ 8 is not an asymptotic polynomial law and does not discharge M1. Code inspection recovered no count the code had not already paid for.

### S5.3 M53-B `SelfRefDiag53`: count-blind diagonal fixed point

`Q(D,C) = ¬D(C)` is unrolled as a constant circuit over the `n` inputs (`tt_Q = 0` since `D(C) = TRUE` on all declared instances); the Williams-style query sequence is `trace(D, Q(D,C))`.

| n | `D_BF`, `D_TABLE`: `D(Q)` / query seq len | `D_SYNTAX`, `D_LUT`: `D(Q)` / query seq len | diagonal collision groups (opposite majority) | min diagonal actions for all single flips |
|---|---|---|---|---|
| 4 | FALSE / 16 | TRUE / 0 | 4 (one per decider code) | 16 |
| 5 | FALSE / 32 | TRUE / 0 | 4 | 32 |
| 6 | FALSE / 64 | TRUE / 0 | 4 | 64 |
| 7 | FALSE / 128 | TRUE / 0 | 4 | 128 |
| 8 | FALSE / 256 | TRUE / 0 | 4 | 256 |

**Settlement M53-B: REFUTED-with-exact-term.** Failing term = `20` diagonal collision groups (`(D_of_Q, query_seq_len)` identical across `half`/`plus`/`minus`/all tested flips while majority differs), plus the exact combinatorial count `2^n = 16, 32, 64, 128, 256` of diagonal circuits needed to separate every single-flip circuit over all `2^n` positions (only the 8 budget-declared positions per n were executed under B3). The diagonal fixed point flips a *decision* bit, not a *count* bit: it yields a contradiction against a class (Williams' lower-bound direction) and carries zero information about the `±1` boundary.

### S5.4 M53-C `CodeUnroll53`: decision leg survives, counting leg refuted

Compile `D`'s trace on `C` into `U_D(C) = OR_{x ∈ S(D,C)} C(x)`; when `S = ∅`, unroll `D`'s decision as the constant-`sat_bit` circuit. Two legs priced separately ([C]):

| leg | exact receipt | settlement |
|---|---|---|
| decision compilation | `U_D(C) = SAT(C)` on **220/220** runs (0 failures); `U_gates ∈ {0, 1, 2, 3, 2^n}` | **SURVIVES-FINITE** (decision leg only; not a crossing) |
| counting weight | `satCount(U_D) = satCount(C)` on **55/220** runs (`D_TABLE` only); **165 mismatches**; e.g. n = 8: `D_BF` gives `U_satCount = 1` vs `128 / 129 / 127` (additive error `127 / 128 / 126`), `D_SYNTAX`/`D_LUT` give `U_satCount = 256` (error `128 / 127 / 129`); `D_TABLE` gives exact count at `256` gates and `256` trace evaluations | **REFUTED-with-exact-term** as a counting bond; `D_TABLE`'s 55 exact hits are the same exponential tabulation of S5.2 A2, OUT-OF-REACH |

### S5.5 M53-D `CodeTableRead53`: finite survival by memorization, priced

`D_LUT`'s code contains a hardwired 3-bit majority table (`half → FALSE`, `plus → TRUE`, `minus → FALSE`). Reading it gives **15/15** exact majority hits on the 3 named families at `act = 1`, `descD = 19, 21, 23, 25, 27` bits, `q(descD) = 184, 200, 216, 232, 248` (n = 4..8). Extending the table to the 8 single-flip circuits per n (and hence to arbitrary single-flip location) requires exactly `2^n` table bits: `16, 32, 64, 128, 256` (`descD_full = 32, 50, 84, 150, 280` bits; `q = 288, 432, 704, 1232, 2272`).

**Settlement M53-D: SURVIVES-FINITE (3 named families) / OUT-OF-REACH (no crossing).** Booked by [A] refusal (iii)/(v) and Fig 9 :60: the survivor is finite-family memorization in the code, not a uniform poly-time construction over arbitrary polynomial-size circuits; the exact memorization price `2^n` bits is exponential in `n`.

### S5.6 Candidate settlement ledger

| candidate | settlement | exact failing term / exact residual |
|---|---|---|
| `INERTNESS-BlackBoxCount53` | **INERTNESS** (zero factor: NOVELTY = 0) | relabeling of C1 / room 46 `SelfReduceDPLL46`; shadow test S1/S2 refutes; no candidate minted |
| M53-A1 `TraceSupportCount53` (support-only) | **REFUTED-with-exact-term** | 20 trace-support collision groups with opposite majority; missed flip positions `7,15,31,63,127` (`D_BF`) and `8,16,32,64,128` (`D_SYNTAX`,`D_LUT`) |
| M53-A2 `TraceSupportCount53` (trace-value) | **SURVIVES-FINITE / OUT-OF-REACH** | 55/55 exact at `act = 2^n` (inside finite `q`); exponential in `descC = Θ(n log n)`, not a polynomial crossing |
| M53-B `SelfRefDiag53` | **REFUTED-with-exact-term** | 20 diagonal collision groups; `2^n = 16..256` minimum diagonal actions; diagonal fixed point is count-blind |
| M53-C `CodeUnroll53` | **SURVIVES-FINITE (decision leg) / REFUTED-with-exact-term (counting leg)** | 0/220 decision failures; 165/220 count mismatches; additive error `127..129` at n = 8; exact leg requires `2^n` gates/actions |
| M53-D `CodeTableRead53` | **SURVIVES-FINITE / OUT-OF-REACH** | 15/15 named-family hits at 3 table bits; full single-flip coverage needs `2^n = 16..256` table bits (memorization) |

## S6 - PROMOTE (step 6): round-trip gap `R_T` metered

Round trip: class-level `PEqNP40 → PPEqP43` → exact circuit phrasing `CircuitSAT ∈ P (encCircuit 1) → MajCircuitSAT ∈ P (encCircuit 1)` → explicit decider-code ground → back to class level. The trip is **not reversible**: `R_T = gap(x, (T_E ∘ T_A)(x))` is the entire non-relativizing decision-to-majority bond. Every finite candidate round-trips its own arithmetic correctly (trace collisions exact, diagonal fixed points exact, decision compilation 220/220, `D_TABLE` count 55/55) while failing to round-trip the *uniform resource bound* or *additive precision* over arbitrary poly-size circuits. **PROMOTE: 0 candidates promoted to a crossing; 0 kernel receipts.**

## S7 - Step 7: SEARCHED → INWARD → OUTWARD/import (in that order)

- **SEARCHED (asked first).** Is a code-inspection decision-to-counting atom already in `closure(Gamma53)` and unfound? NO: `tierc_45` left `PEqNP_imp_PPEqP45` uninhabited; `circuit_angle_relativization.md` audited 9 named receipts with CROSSES = 0 and typed the required non-relativizing upper-bound bond; `downloads_reference_scan.md` found M2 and barriers but no M1 conversion; `loop_algorithmic_method.md` records the lower-bound direction as the method's output and the general-CircuitSAT speedup as OWED; `watson_candidate_46.md` killed the three black-box candidates. Searched closure named; absence booked, never promoted to impossibility (Fig 8 :39).
- **INWARD (instrument extension, in our own terms).** The ground sharpens the code-inspection residual to exact numerals: `20` trace-support collisions, `20` diagonal collisions, single-flip deficits `7..127` and `8..128`, compilation additive errors `126..129` at n = 8, memorization price `2^n` bits. New named measurement: **TCS (Trace-Content Sufficiency)**: a decider code's inspection can yield exact majority only to the extent that the code already evaluated `C` at every position of a separating set of size `2^n` for arbitrary single-flip pairs. This is an exact finite-ground statement on the declared closure, not an asymptotic lower bound.
- **OUTWARD / import (opposed to INWARD; never read against it).** Effect-terms characterisation of R: "a uniform, non-relativizing upper-bound bond that converts the code of a poly-time `CircuitSAT` decider into an exact high-order/threshold count bit at additive precision `< 1` for arbitrary polynomial-size boolean circuits, without full truth-table tabulation, exponential trace support, or exponential memorization." Source gate: published theorem with exact statement, not a preprint claim (`arXiv:2603.22211` already audited and refuted at `7ce7a2bd`). Shadow test: must fail under S1 (`P^A = NP^A, PP^A != P^A`) and S2 (Beigel 1994) if relativized; must be an upper bound, not a Williams lower bound; must not collapse to Stockmeyer relative approximation or finite-family lookup. **0 atoms imported into `closure(Gamma53)` by this room** (Fortnow 2018, Beigel 1994, and the folklore oracle are cited as anchors, not absorbed as new atoms).
- **REPEAT (step 8).** The REACH is different: four named refusals/out-of-reach bookings and one zero-factor inertness booking were ADDED, so the reach falls by their standing to be composed over (nothing is deleted). The residual narrows from "does code inspection cross?" to "the exact Lean-shape specification in §8 and the OUTWARD import gate above". No second loop on the same closure is run (five named failures #1 and #5).

## 8. Exact Lean-shape specification (surviving legs and the uninhabited bond)

All names below are **specification placeholders**, not existing cslib or in-repo Lean declarations; no `.lean` file was edited and no kernel receipt is claimed.

**Surviving finite leg (M53-C decision compilation; finite ground only, no crossing):**
```
-- decider code paired with its compiled decision circuit
def CodeUnrollCompiles (D : DeciderCode) (C : Σ n, Circuit signature n 1) : Prop :=
  ∃ U_D : Circuit signature C.1 1,
    U_D.size ≤ p (D.length + C.2.size) ∧
    (∀ x : Fin C.1 → Bool, U_D.eval interpretation x 0 = D.decides C)
-- finite-ground receipt: 220/220 exact on the 4-code x 55-instance ground;
-- no polynomial p is asserted for arbitrary circuits.
```

**Required (uninhabited) code-inspection counting bond, `SHAPE53` as an ordinary term:**
```
def CodeInspectCountBond (hD : CircuitSAT ∈ P (encCircuit 1)) : Prop :=
  ∃ extract : CodeOf hD → (Σ n, Circuit signature n 1) →
              ∃ M : TuringMachine,
                PolyTime M ∧
                ∀ C : Σ n, Circuit signature n 1,
                  M (extract (codeOf hD) C) ↔
                    2 ^ C.1 < 2 * C.2.satCount interpretation

theorem codeInspect_imp_majCircuitSAT
    (hD : CircuitSAT ∈ P (encCircuit 1))
    (hBond : CodeInspectCountBond hD) :
    MajCircuitSAT ∈ P (encCircuit 1)
```
`CodeOf hD` must be a *uniform code-extraction* from the polynomial-time decider witnessing `hD` (the non-relativizing atom Fortnow 2018 shows cannot be obtained relativizingly); `M` must decide strict majority at additive precision `< 1` with `desc` bits and `act` actions each `poly(|D| + |C|)` and never summed. Composition with `FrontierTierC42.pp_eq_p_imp_sharpP_eq_FP42` and `FrontierTierC45.missing_iff_PEqNP_imp_PPEqP45` is the imported M2 half. **No inhabitant of `CodeInspectCountBond` exists in `closure(Gamma53)`, and none is claimed.**

## Figures compliance (all 15 figures upheld simultaneously; verbatim lines)

| figure | governing line (verbatim, `Fig N :line` in `watson/FIGURES_TEXT.md`) | application in this room |
|---|---|---|
| Fig 1 | :19 "The residual is indexed by object slot, not aggregated." ; :23 "The ground enters as the only metric." | M53-A/B/C/D and `INERTNESS-BlackBoxCount53` kept in separate slots; no aggregate "code progress" score |
| Fig 2 | :29 "An anchor is whatever settles the question and does not change its answer because of what any frame thinks. ..." ; :40 "disqualifying for a verdict: agreement about the world is worthless when the agreeing frames share an evidence pool" | Kernel receipts anchor formal statements, exact bitmask arithmetic anchors finite verdicts, published theorem statements anchor barriers; Williams/CTW/Fortnow share the non-black-box evidence pool and count as one witness, not three |
| Fig 3 | :20 "The chain is ordered by dependency, not by importance." ; :22 "A step whose input never arrives cannot be diagnosed, only its predecessor can. Which is why a reading taken below the break is not a weak" ; :23 "reading. It is a reading of nothing." | Shadow test → budget → ground → settlement → shape; any asymptotic claim read below the n ≤ 8 finite-ground break is a reading of nothing |
| Fig 4 | :20 "Only the actors, the currency and the anchor change." ; :30 "So take the round trip and measure the gap." | Domain census fixes relations while changing actors/currency/anchor; `R_T` metered in §S6 (0 promotions) |
| Fig 5 | :65 "The remedy is a discipline rather than a branch: make the sought-for shape an ORDINARY TERM." ; :70 "A term is settled when the ground pays for it." | `SHAPE53` bound before the run; `CodeInspectCountBond` typed and refusable, not inhabited |
| Fig 6 | :21 "MINT composes inside the closure and can never add an atom." ; :22 "NOVEL means novel relative to atoms, not to the world. IMPORT adds an atom, and the added atom is what expands the closure." | Factor table applied before minting; no crossing composition found; 0 atoms imported |
| Fig 7 | :36 "A chain of mirrors is one long room. The next room must differ from the last, and match the residual it surfaced." | Room 53 differs from room 51 (coset production) and room 46 (black-box circuits): residual is decider-code access |
| Fig 8 | :32 "Closure is idempotent. Composing inside a closed set never leaves it, so no search, however long, adds an atom." ; :39 "So a search that finds nothing is never a proof of absence." ; :57 "holography, the relativization barriers in complexity theory." | `closure(Gamma53)` declared [D]; CROSSES = 0 is a booked absence inside it, not an impossibility proof |
| Fig 9 | :5 "are not one hard question but several well-formed ones. Split it rather than search." ; :54-58 compound ; :60 "Use filters for the budget and witnesses for the verdict. Never let a filter hand you a verdict." | Compound unbundled per [C]; fixed `q(descD)` is a filter, exact collision/error numerals are the witnesses; finite survival never promoted |
| Fig 10 | :45 "It does author conventions, because nothing else can see across a seam." ; :46 "A convention makes no claim about the world; a verdict and an atom both do." | `BUDGET`, `descD` vocabulary, and `closure(Gamma53)` are conventions; REFUTED/OUT-OF-REACH verdicts are not |
| Fig 11 | :43 "The habitat is enumerated, never composed." ; :66 "Isolation is not removal of the habitat. It is substitution of one habitat for another." | Habitat = declared `closure(Gamma53)` with 4 explicit decider codes; no claim that other decider codes cannot exist outside |
| Fig 12 | :46 "A bond is the typed relation between two operands." ; :125 "A composition costs in two currencies, and they do not add." ; :126 "Bits price the description. Actions price finding out whether it holds." | Missing bond is typed (`code(D) ⇒ MajCircuitSAT`); `descD`/`descC`/table bits [bits] and `act`/trace evaluations [actions] held apart, never summed |
| Fig 13 | :113 "So the array is unbounded and the reach is not." ; :134 "So the system can report that it lacks something rather than producing an answer anyway. Unreachable is a verdict here, not a silence," | Viable in-closure paths from held receipts to `CodeInspectCountBond` = 0; reported as OUT-OF-REACH, not silence |
| Fig 14 | :3 "Each reading is complete for one question and blind to what the others hold; the discarded readings re-enter the projection as noise." ; :58 "The projection is never the web: indiscernibility is not identity, and the lineage is kept even when the copy is perfect (Fig 13 :127-130)." ; :210 "The readings apply at every stratum: a settled reading becomes an operand for whatever composes over it." | Code-trace reading, diagonal reading, unrolling reading, and code-table reading kept distinct; "decider" vocabulary does not identify `D_LUT` with a poly-time SAT decider for arbitrary circuits |
| Operators table | :48 "A produces B; B did not exist before" ; :75 "A bond costs what it could have been." ; :67 "this does not hold" | Load-bearing `⇒` (code-to-majority production), `¬` (diagonal flip `Q(D,C)`, and booking of CROSSES = 0); price of the missing bond is additive precision `< 1` vs exponential trace/table |
| Symbols table | :14 "closure(Γ)" ; :15 "the reach" ; :36 "R" ; :37 "the residual" | `closure(Gamma53)` is the declared formal condition; `R` per slot, never averaged |

Triangulation: Fig 6 :21-22, Fig 8 :32/:39/:57, and Fig 9 :60 are three low-overlap lines converging on "no crossing atom in `closure(Gamma53)`, required import is a non-relativizing upper-bound code-to-counting bond". World corroboration: Fortnow 2018, Beigel 1994, folklore oracle, Williams ACC/CACM; none overrules the figures. Strain test: no strained line; the BGS attribution disagreement in §0 S1 is reported, never averaged.

## 9. Between-loop aggregate (canonical order, 17 items)

1. **WHERE DID YOU START / WHAT TRACTION:** started from HEAD `5524fffc` with the single question "can the SAT decider's *code* yield exact #SAT/majority in polynomial time?"; ended with a decisive shadow-test verdict (black-box is REFUTED; code inspection is necessary but not sufficient), 4 minted code-inspection candidates settled by exact ground, 1 zero-factor inertness booking, and the uninhabited `CodeInspectCountBond` shape (0 Lean edits).
2. **WHAT TRACTION HAS BEEN FOUND:** 55 exact instances / 220 exact decider runs / 0 identity failures; 20 trace-support collision groups and 20 diagonal collision groups with opposite majority; single-flip deficits `7..127` (`D_BF`) and `8..128` (`D_SYNTAX`,`D_LUT`); 0/220 decision-compilation failures vs 165/220 counting mismatches; 15/15 finite-table hits at 3 bits vs `2^n = 16..256` bits for full flip coverage; Fortnow 2018 as published SUPPORT for non-relativizing code-level necessity.
3. **STILL OPEN / WHAT WOULD CLOSE IT:** `CodeInspectCountBond`, `PEqNP_imp_PPEqP45`, `MissingSharpCountToPNeNP40`, and `hPP : PEqNP40 → PPEqP43` remain uninhabited. Closure requires an OUTWARD non-relativizing upper-bound atom that extracts additive-precision `< 1` counts from a poly-time SAT decider's code without `2^n` trace support, `2^n` diagonal circuits, or `2^n` memorized bits (or a proof that no such atom exists, not attempted here).
4. **AGGREGATE SURFACED:** SUPPORT × REACHABILITY × NOVELTY applied before minting; zero-factor `INERTNESS-BlackBoxCount53`; code-visible trace support vs trace values; diagonal fixed point count-blindness; decision leg vs counting leg of compilation; finite memorization price `2^n` bits; BGS attribution disagreement reported; `desc` bits and `act` actions unbundled, never summed.
5. **STATUS PER QUESTION:** (black-box oracle baseline) REFUTED by S1/S2 + INERTNESS (NOVELTY = 0); (M53-A1 support-only) REFUTED-with-exact-term; (M53-A2 trace-value) SURVIVES-FINITE / OUT-OF-REACH; (M53-B diagonal) REFUTED-with-exact-term; (M53-C compilation) SURVIVES-FINITE decision / REFUTED counting; (M53-D table) SURVIVES-FINITE 3-family / OUT-OF-REACH; (M1 crossing) CROSSES = 0 in `closure(Gamma53)`; (M2) imported, not re-derived.
6. **WHICH ARE ROOMS:** no second finite-ground room on code-inspection mechanisms (all four settled at fixed budget, five named failures #1/#5); the next room, if any, is an OUTWARD import/source-gate room on the non-relativizing code-to-counting bond, or a separate room on `hAbs` / the Lambda-bond C-PROD line (outside this room's single question).
7. **TRAVERSAL:** ZOOM (class-level implication → decider-code instruction/trace stratum → exact collision and additive-error numerals), not a dial turn on tolerance or sample size; [A] never widened.
8. **CONTRACTION:** viable in-closure paths from held receipts to `CodeInspectCountBond` = 0; Fortnow 2018 raises the SUPPORT factor for non-relativization but does not supply the counting bond.
9. **SHAPE AS ANSWER:** `SHAPE53` and `CodeInspectCountBond` written as ordinary terms with falsifiers (S1/S2/exact collisions) and separate prices; all four minted candidates accrued named residuals.
10. **TRANSFER AUDIT:** carried unchanged: `PEqNP40`, `PPEqP43`, `PEqNP_imp_PPEqP45`, `hAbs`, M2, oracle attribution correction, room-46 `q > 2^(n-1)` and finite all-NO adversary, CROSSES = 0 ledger. Did NOT transfer: Fortnow 2018's fixed-algorithm non-relativization into a counting algorithm; Williams/CTW lower bounds into an upper bound (round-trip loss: direction and class); `D_LUT`'s 3-family success into arbitrary circuits (loss: `2^n` memorized bits); `D_TABLE`'s finite budget pass into a polynomial law (loss: `2^n` trace evaluations vs `descC = Θ(n log n)`). Attached at this stratum: TCS, trace-collision groups, diagonal-collision groups, compilation decision/count split, memorization price.
11. **DEPTH:** deep and narrow: one question, 4 explicit decider codes × 11 instances × 5 n, 220 exact runs, 0.007 s; no shelf re-search.
12. **DISTANCE (Doppler):** N_before = 1 open code-inspection question; N_after = 1 zero-factor inertness booking + 4 settled candidates + 2 named measurement objects (TCS, trace/diagonal collision groups) + 1 uninhabited Lean-shape bond. Closed minus spawned = +5 named refusals/out-of-reach bookings, 0 kernel terms; net shift positive in diagnosis, 0 in formal closure. zoom depth = decider-code trace/diagonal stratum; error_named = yes (exact groups `20`/`20`, deficits `7..128`, additive errors `126..129`, table bits `16..256`). ETA not computable (records-only); instrument reading only, not evidence (Fig 2 :40).
13. **PATH MAPPING:** `PEqNP_imp_PPEqP45` → (1) black-box leaf: INERTNESS (NOVELTY = 0) + S1/S2 REFUTED; (2) M53-A leaf: REFUTED / OUT-OF-REACH; (3) M53-B leaf: REFUTED; (4) M53-C leaf: decision SURVIVES-FINITE, counting REFUTED; (5) M53-D leaf: SURVIVES-FINITE, OUT-OF-REACH; (6) M2 leaf: imported kernel receipt, not re-derived; (7) required bond: honestly external/open. 0 leaves claimed kernel-discharged here.
14. **MANUFACTURE:** manufactured 4 code-inspection candidates freely; exact ground decided every one (Fig 2 :45, Fig 9 :60).
15. **COST PROFILE AT DEPTH:** 0.007 s Python exact ground (bitmask arithmetic at n ≤ 8), 0 Lean compiles, 0 wrapper calls, 0 tolerance widened.
16. **WORK SPLIT:** generation/test-heavy (~80% mechanism design + exact ground + published-receipt verification, ~20% figure/quote compliance), consistent with the deep end of `methods_canon.md` §Build discipline.
17. **REPEAT / STATUS:** one loop on `closure(Gamma53)`; a second loop on the same closure is refused as a rename.

## 10. Five named failures audit

1. **Rooms that rename a closure:** `closure(Gamma53)` declared in §0 before the census; `closure(Gamma51)`, M1/M2, C1-C9, and rooms 46/48/50/51 verdicts imported, not re-issued; no second loop on the same closure.
2. **Anchor read too narrowly:** kernel receipts for formal in-repo statements, exact cslib names at pinned rev, exact published theorem statements plus page/URL for Fortnow 2018, Beigel 1994, and the folklore/BGS oracle, exact bitmask/collision/error arithmetic for ground verdicts; BGS attribution disagreement reported verbatim, never averaged; no citation promoted to a kernel receipt.
3. **Inert vocabulary:** every term decides a step (`SHAPE53`, `TCS`, `CodeInspectCountBond`, `INERTNESS-BlackBoxCount53`, M53-A/B/C/D, `q(descD)`); no descriptive label that cannot refuse a candidate.
4. **Pricing that is descriptive:** `BUDGET` fixed before the first run and never re-widened; one code defect corrected at identical budget/seeds before any results JSON; `descD` [bits], `descC` [bits], `act` [D-actions / trace evaluations], table bits, and additive count precision `< 1` all in their own units and never summed (Fig 12 :125-130); 0 Lean compiles, 0 refusals booked by post-hoc re-dial.
5. **Repetition as traction:** one new question (decider-code access), one new ground test with 4 explicit decider codes, 4 new named settlements and 1 zero-factor inertness booking; M2 and room-46 falsifiers imported, not re-derived.

## 11. Verdict and explicit no-receipt / no-claim statement

**CODE INSPECTION IS NECESSARY AND SUPPORTED AS A MECHANISM, BUT NO CODE-INSPECTION CONSTRUCTION IN `closure(Gamma53)` CROSSES TO EXACT MAJORITY WITHIN THE FIXED BUDGET.** Shadow test first: the folklore oracle with `P^A = NP^A` and `PP^A != P^A` (distinct from BGS 1975's TQBF collapse oracle, which satisfies `PP^A = P^A`; attribution disagreement reported, never averaged) plus Beigel 1994 `P^{NP} ⊄ PP` REFUTE every black-box oracle construction, and Fortnow 2018 shows even fixing a single SAT algorithm under `P = NP` cannot relativize. Four genuinely novel code-inspection candidates passed SUPPORT × REACHABILITY × NOVELTY (= 1) and were settled by exact ground on 55 instances / 220 runs with 0 identity failures: M53-A1 (support-only readout) REFUTED by 20 trace-support collision groups and single-flip deficits `7..127` / `8..128`; M53-B (Williams-style diagonal `Q(D,C)`) REFUTED by 20 diagonal collision groups and minimum `2^n` diagonal actions; M53-C (code unrolling) SURVIVES-FINITE on the decision leg (220/220) but REFUTED on the counting leg (165/220 mismatches, additive error `126..129` at n = 8); M53-A2 (`D_TABLE` trace-value readout) and M53-D (`D_LUT` 3-bit table) SURVIVE-FINITE only by paying `2^n` trace evaluations or `2^n` memorized table bits and are booked OUT-OF-REACH, not crossings. The black-box baseline is booked `INERTNESS-BlackBoxCount53` with zero factor NOVELTY = 0, no candidate minted. The required non-relativizing upper-bound code-to-counting bond `CodeInspectCountBond` is typed in §8 and remains **uninhabited**; `CROSSES = 0` in `closure(Gamma53)`.

**No receipt:** this room produced zero Lean kernel receipts, zero new `.lean` declarations, zero axioms, and zero new atoms in `closure(Gamma53)` beyond its own ground script/results and this paper. `DeciderCode`, `CodeUnrollCompiles`, `CodeOf`, and `CodeInspectCountBond` are exact Lean-shape *specifications*, not checked terms; no `sorry`, `admit`, or `axiom` is claimed or used. All barrier and algorithmic-method statements are published-statement / URL anchors.

**No claim:** this room makes **no P = NP claim and no P != NP claim**, claims no proof of `PEqNP_imp_PPEqP45`, `P = NP ⇒ PP = P`, `#P ⊆ FP`, or `MajSAT ∈ P`, and does not assert that no code-inspection counting construction exists outside this closure. `p_vs_NP_conditional45` is cited only as the conditional head residual; its hypothesis `hPP : PEqNP40 → PPEqP43` remains uninhabited. By [D], `CROSSES = 0` and the OUT-OF-REACH bookings are formal conditions on this declared closure and fixed finite ground, not mathematical impossibility statements; the exact collision groups, additive errors, and memorization prices are finite integer facts.
