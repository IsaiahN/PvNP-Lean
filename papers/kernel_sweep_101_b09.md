# ROOM 105 / B09 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 401–450)

```
DECIDES:     YES — 4/4 currency-preserving candidates produced field-native, kernel-checked receipts: 1 hAbs-face exact β-normal-form count recovery (BetaNormalFormUniqueness101 -> SharpPSubsetFP40), 2 direct hPP-face reductions (LumpedBiotCoolingThreshold101 -> PPEqP43 => hPP; DenotationalLFPOrder101 -> PPEqP43 => hPP, EQMemP48), 1 NEW-ATOM-CANDIDATE canonical Hoare loop-invariant digest (HoareLoopInvariantDigest101 -> EQMemP48, reverse obligation booked). 46 own-currency UNCONDITIONALLY-INHABITED trivialities, 0 refuted, 0 OUT-OF-INTERFACE. EXIT=0 on attempt 1/3; 64/64 `#print axioms` lines strictly within [propext, Classical.choice, Quot.sound], 0 `sorryAx`, 0 warnings. Neither hAbs nor hPP is inhabited; REACHABILITY = 0, CROSSES = 0.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per batch file under
             `lean-build-slot.ps1 -Mode Run -Owner tierc-105`. B09 consumed
             1/3 (EXIT=0 on attempt 1; attempts 2 and 3 unused); 0 timeouts; `refusal_runtime_budget_105_b09`
             is NOT booked, no tolerance widened. Disjoint files for b08, b09,
             b10; no existing file edited, 0 git commands.
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/translation_room_95.md` :148 (known-good build command),
             `papers/translation_room_100.md` (`FrontierRealImport100`,
             EXIT=0, 33/33 trio), `lean/FrontierRealImport100.lean`,
             `lean/FrontierTranslation95.lean`, `lean/FrontierTierC45..49.lean`,
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`,
             `papers/kernel_sweep_101_b01.md`, `papers/kernel_sweep_101_b02.md`,
             `papers/kernel_sweep_101_b01_b02.json`.
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native mechanisms (Church-Rosser β-normal-form measure, Biot-uniform lumped cooling step, syntax-directed Hoare invariant digest, Scott-domain least fixed point, Fick diffusion balance, Riccati/logistic S-curve, Chang-Roberts ring election max, semicircle stability margin, buoyancy metacenter, Hill dose-response ratio); currency = exact integer/rational/order; anchor = `#print axioms` receipt. Effects travel, causes do not. [B] Monty-Hall fractional coverage (4/50 = 8%) is search only; [C] unbundle-vs-import remain independent moves (e.g. `Concurrent_programming_02`: bivalent-configuration impossibility vs admissible-schedule commutativity are two distinct named errors).
LIMIT:       `ClosureGamma10109 := FrontierTierC49.ClosureGamma49`, witnessed by
             `closureGamma10109` (trio-only). Declared as a formal condition
             per room ([D]); the universe outside it is unclosed and a compound
             of ∞. `hAbs` and `hPP` are never inhabited and never used as
             hypotheses of a proved bridge; no unconditional P=NP or P≠NP claim.
```

**Verbatim between-room questions (every room):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room

---

## Exact compile receipts and axiom audit (fixed budget 3 × 180 s)

Command (serialized slot, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner tierc-105 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b09.lean -o FrontierKernelSweep101_b09.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | **`EXIT=0`** | 0 errors, 0 warnings; `lean/FrontierKernelSweep101_b09.olean` = 260,176 bytes, `lean/FrontierKernelSweep101_b09.lean` = 55,278 bytes. |
| 2–3 | not consumed | Fixed sliderule [A] declared before attempt 1; no re-widening, no refusal booked. |

Axiom audit (**64/64** `#print axioms` lines in namespace `FrontierKernelSweep101_09`): **33/64 strictly `[propext, Classical.choice, Quot.sound]`**, **29/64 `does not depend on any axioms`** (empty set, a strict subset of the trio), **2/64 `[propext]` only** (strict subset of the trio), **0 `sorryAx`**. Lexical hygiene: 0 `sorry`/`admit`/`axiom`/`native_decide` constants; sole import `FrontierTranslation95` (in-repo). **KERNEL GRADE MET.**

## Anti-alias compliance (papers/recheck_26_102.md)

Every one of the 50 candidate `def`s in `lean/FrontierKernelSweep101_b09.lean` is field-native, authored from its real counterpart's own mechanism: exact rational/list/int closed forms, exact finite record counts, ternary minimax game-tree value lists, exact stoichiometric mole excess, unnormalized Poisson null weights, β-normal-form redex counts, lumped first-order cooling steps, Hoare loop-invariant digests, Scott-domain least-fixed-point orders, Fitch character-state tree lists, and finite 7-class Baltimore decision tables. **Zero** candidate `def` is an alias of `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, or `SAT ∈ P encCNF`. Reduction theorems (`_imp_*`, `_refuted_by_hAbs`) are proved separately. The 14 shared kernel helpers are inherited unchanged from the certified b02 receipt.

## Verdict counts and face ledger (50 candidates; 4 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 3 | 3 |
| `UNCONDITIONALLY-INHABITED` | 46 | 0 |
| `UNCONDITIONALLY-REFUTED` | 0 | 0 |
| `NEW-ATOM-CANDIDATE` | 1 | 1 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 1, `hPP` = 3, `neither` = 46, `both` = 0. Criterion (identical to b02): `hAbs` = proved reduction to `SharpPSubsetFP40` (whose negation is `hAbs`) or a proved Theorem 58.2-floor refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or the hPP-facing `EQMemP48`; `neither` = inert own-currency triviality. Every `PPEqP43` reduction also bears on `hAbs` via `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (paper-level observation, not separately receipted here).

### Substantive kernel-checked receipts (all currency-preserving candidates)

| Candidate | Field-native def | Verdict / kernel-checked target | Mechanism |
|---|---|---|---|
| `MyBond92_Functional_programming_01` | `BetaNormalFormUniqueness101 (k : ℕ)` | `REDUCED-TO-NAMED-ATOM` — SharpPSubsetFP40; hAbs refutes at every k | Church-Rosser confluence yielding unique β-normal form with exact finite redex/leaf count |
| `MyBond92_Heat_transfer_02` | `LumpedBiotCoolingThreshold101 (k : ℕ)` | `REDUCED-TO-NAMED-ATOM` — PPEqP43 -> hPP via TieCert at exact half | exact rational lumped first-order cooling step 1 − hA·dt/(ρVc_p) + integer thermal excess sign |
| `MyBond92_Imperative_programming_01` | `HoareLoopInvariantDigest101 (k : ℕ)` | `NEW-ATOM-CANDIDATE` — EQMemP48 (conditional hPP-facing); hPP | canonical Hoare loop-invariant + termination-variant verification digest |
| `MyBond92_Programming_language_semantics_01` | `DenotationalLFPOrder101 (k : ℕ)` | `REDUCED-TO-NAMED-ATOM` — PPEqP43 -> hPP via orderComparator101; EQMemP48 | Scott-domain least-fixed-point denotation ordered by exact semantic magnitude |

### Every `NEW-ATOM-CANDIDATE` in B09

- **`MyBond92_Imperative_programming_01`** — `HoareLoopInvariantDigest101 (k : ℕ)`: field-native canonical scalar invariant whose equality is exactly `SharpSAT` equality on uniform CNF, with polynomial degree bound and zero slack. Proved `→ EQMemP48` via `fingerprint101_imp_eqMemP48` (trio-only receipt), and **not** equivalent to any named atom: `EQMemP48` gives only a pairwise equality decider, while `SharpPSubsetFP40` is sufficient but not necessary for an injective non-monotone invariant. Missing kernel obligation (never inhabited): `HoareLoopInvariantDigest101_unpaid_reverse : EQMemP48 → ∃ k, HoareLoopInvariantDigest101 k`. `faces_touched = hPP` (conditional); [C] unbundle: any compound residue splits into the canonicalization move and the equality-decider move, proved separately here.

### Single-face reductions (first-class findings)

- **`MyBond92_Functional_programming_01`** — `BetaNormalFormUniqueness101 (k : ℕ)` → `SharpPSubsetFP40; hAbs refutes at every k`. Field-native mechanism: Church-Rosser confluence yielding unique β-normal form with exact finite redex/leaf count. Single face only; no converse reduction to the candidate def is claimed or proved.
- **`MyBond92_Heat_transfer_02`** — `LumpedBiotCoolingThreshold101 (k : ℕ)` → `PPEqP43 -> hPP via TieCert at exact half`. Field-native mechanism: exact rational lumped first-order cooling step 1 − hA·dt/(ρVc_p) + integer thermal excess sign. Single face only; no converse reduction to the candidate def is claimed or proved.
- **`MyBond92_Programming_language_semantics_01`** — `DenotationalLFPOrder101 (k : ℕ)` → `PPEqP43 -> hPP via orderComparator101; EQMemP48`. Field-native mechanism: Scott-domain least-fixed-point denotation ordered by exact semantic magnitude. Single face only; no converse reduction to the candidate def is claimed or proved.

### `escape_circumstance` and `constraint_signature` (all 50 candidates)

Every row in `papers/kernel_sweep_101_b08_b09_b10.json` carries `faces_touched`, `currency`, `constraint_signature`, and `escape_circumstance`. The 4 currency-preserving rows do **not** escape (lifted to uniform CNF with exact integer/rational currency and proved toward a named atom); the 46 non-currency-preserving rows escape because each is an exact finite closed form on its own declared idealized/empirical domain with no `C14 CodeLevelNonBlackBox` transform to `SharpSAT`, so neither `hAbs` nor `hPP` is ever posed. Escape-marker census (multiple markers per row): `(none recorded)` = 17, `assum` = 8, `idealiz` = 7, `empiric` = 6, `calibrat` = 4, `random` = 4, `probabil` = 2, `approximat` = 2, `statistical` = 1, `toleranc` = 1, `noisy` = 1.

| Escape marker | Meaning in this batch | Why hAbs/hPP is not needed |
|---|---|---|
| `empiric`, `calibrat`, `statistical`, `probabil`, `random`, `noisy`, `monte carlo` | Empirical parameters, calibration standards or sampling fluctuations | [B] fractional coverage is search only; no exact code-level count sign at `2^(n-1)` (`C1`, `C2`, `C14` fail) |
| `assum`, `idealiz`, `toleranc`, `continuous`, `weaken`, `partial synchrony` | Declared model assumptions, idealizations or fixed tolerance | [A] tolerance fixed in advance, not re-widened; [D] closure declared per room |
| `heuristic`, `approximat`, `schema` | Heuristic optimization / approximate or schema-level abstraction | [C] unbundle-vs-import: approximation error and missing code-level transform are two independent named errors |

## CROSS-COMPARISON (opposite-face pool)

Four-world shadow profile (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both faces fail / oracle-separated). No world is claimed to hold inside `closure(Γ105)`.

| Face pool (this batch) | Compatible shadow worlds | Exact missing ingredient the opposite face would need |
|---|---|---|
| `hAbs` (1): `BetaNormalFormUniqueness101` — Church-Rosser unique β-normal-form exact count recovery; `C1,C4,C7,C9,C14,C58.2` | W2, W3, W4; excludes W1 if an `hPP` inhabitant is also present | To reach `hPP`, one needs `PEqNP40` or `PP = P`; `#P = FP` does not yield `hPP`. Exact shortlist counterpart in the opposite (`hPP`) pool: `DenotationalLFPOrder101` — same pure/typed λ-calculus and domain-theoretic substrate (`C1,C7,C9,C14`), preserving only *order* rather than exact count. |
| `hPP` (3): `LumpedBiotCoolingThreshold101` + `DenotationalLFPOrder101` (direct `PPEqP43`) and `HoareLoopInvariantDigest101` (`EQMemP48` NEW-ATOM); `C1,C2,C4,C7,C9,C13,C14` | Direct comparators: W1, W3 (W2 incompatible via Lemma 17.7 ⇒ ¬hAbs). Digest fingerprint: W3, W4. | Opposite (`hAbs`) face shares `C1 SignExact`, `C14 CodeLevelNonBlackBox` and uniform CNF. Direct `PPEqP43` comparators already refute `hAbs` conditionally via Lemma 17.7; the Hoare digest needs a monotone count-recovery (or full integral threshold decider) instead of equality-only canonicalization. |
| `neither` (46 own-currency trivialities) | All four worlds (no kernel content) | Each needs an explicit `C14 CodeLevelNonBlackBox` transform to `SharpSAT` — the exact failing term recorded per row in `papers/kernel_sweep_101_b08_b09_b10.json`. |

Cross-batch completion note (b08+b09+b10 = 125 candidates, 9 currency-preserving): the `hAbs` pool is `{AlphaBetaMinimaxDeterminacy101, BetaNormalFormUniqueness101, FitchParsimonyStepCount101}` (exact count recovery, `C1,C2,C4,C14,C58.2`); the `hPP` pool is `{TitrationEquivalenceThreshold101, LumpedBiotCoolingThreshold101, DenotationalLFPOrder101}` (direct `PPEqP43`) plus `{LuriaDelbruckVarianceSignature101, HoareLoopInvariantDigest101, BaltimoreTaxonomySignature101}` (`EQMemP48` NEW-ATOM). All 9 share `C1 SignExact` and `C14 CodeLevelNonBlackBox` on uniform CNF. Exact missing ingredients: (i) from `hAbs` to `hPP`, `PEqNP40` or an independent `PP = P` collapse, since `SharpPSubsetFP40` alone does not give `hPP`; (ii) from `hPP` direct comparators to `hAbs`, only `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (already a conditional `hAbs` refutation); (iii) from the 3 NEW-ATOM fingerprints to `hPP`, a monotone count-recovery inversion or a full integral threshold decider feeding `TieCert` (neither `hAbs` nor `hPP` is assumed).

## Ledger

`closureGamma10109`, all 14 shared kernel helpers, all 50 field-native candidate definitions, and all verdict theorems are kernel-receipted (`EXIT=0` attempt 1/3, 64/64 axiom prints within the trio, 0 `sorryAx`). `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; `refusal_runtime_budget_105_b09` NOT booked. No unconditional P=NP or P≠NP claim.
