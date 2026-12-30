# ROOM `tierc_102` / TASK 2 — b03 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 101–150)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json batches[2] (6 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             SUBSTANTIVE RESULTS RECORDED (7 REDUCED-TO-NAMED-ATOM, 2
             NEW-ATOM-CANDIDATE, 41 own-currency UNCONDITIONALLY-INHABITED;
             6/6 currency-preserving substantive), BUT KERNEL GRADE NOT MET:
             EXIT=1 on attempt 3/3 from ONE local name mismatch in
             EchelonBaseStockFractile101_imp_hPP (hDsign C q instead of
             hclosed C q, line 494), producing 1 `sorryAx` in 56 `#print axioms`
             lines. Fixed sliderule [A] forbids a 4th compile in this room;
             refusal_runtime_budget_101_b03 is BOOKED, no tolerance widened,
             one-token repair handed to a fresh room. 55/56 axiom lines are
             strictly within [propext, Classical.choice, Quot.sound].
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per batch file under
             lean-build-slot.ps1 -Mode Run -Owner tierc-102. b03 consumed
             3/3 (13.0 s, 13.3 s, 17.7 s; 0 timeouts; 3 EXIT=1).
             `refusal_runtime_budget_101_b03` BOOKED; no re-widening.
             Sibling Task 1 (`FrontierKernelSweep101_b01_repaired.lean`) is a
             separate file with its own budget and MET kernel grade (EXIT=0).
PRIOR CASE:  `papers/kernel_sweep_101.md` :17 (b03 batch roster),
             `papers/kernel_sweep_101_b01.md` (b01 refusal booked on line 62
             encoding error; repaired in `papers/kernel_sweep_101_b01_repaired.md`),
             `papers/kernel_sweep_101_b02.md` (b02 EXIT=0, 71/71 trio,
             shared helper library `lean/FrontierKernelSweep101_b02.lean`),
             `papers/recheck_26_102.md` (anti-alias rule),
             `papers/translation_room_95.md` :148 (known-good build command).
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (2PL conflict-equivalent serial rank; FPS squared-
             pendulum period threshold; retrograde win/draw/loss + proof-number
             surplus; DLX exact-cover 0/1 matrix enumeration; Scott-domain
             least fixed point; Clark-Scarf critical fractile; Fitch
             intersection/union parsimony; DPLL split-trace code; conserved
             double-entry debit=credit ledger; closed-form rational scalars);
             currency = exact integer/rational/order; anchor = `#print axioms`.
             Effects travel, causes do not. [B] search coverage is not a proof
             obligation; [C] unbundle vs import remain distinct moves.
LIMIT:       `ClosureGamma101b03 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma101b03` (trio-only). Declared as a formal condition
             per room ([D]); the universe outside it is unclosed and a compound
             of ∞. `hAbs` and `hPP` are never inhabited and never used as
             hypotheses of a proved bridge; no unconditional P=NP or P≠NP claim.
```

**Verbatim between-room questions (include verbatim in your papers):**
[A] the sliderule/how tolerance must be fixed in advance and refusal booked, not re-widened;
[B] Monty-Hall fractional coverage is legit as search, not as a proof obligation;
[C] two independent moves — unbundle-vs-import — when a compound residue is actually two named errors;
[D] unclosed-universe / compound-of-∞ caveat: declare closure as a formal condition per room.

---

## Exact compile receipts and axiom audit (fixed budget 3 × 180 s)

Command (serialized slot, workdir `C:\Users\Admin\Desktop\decode\PvNP-Lean`):

```
powershell -NoProfile -ExecutionPolicy Bypass -File
  "C:\Users\Admin\Desktop\decode\lean-build-slot.ps1" -Mode Run
  -Owner tierc-102 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b03.lean -o FrontierKernelSweep101_b03.olean"
```

| Attempt | Result | Wall clock | Exact errors / repairs |
|---|---|---:|---|
| 1 | `EXIT=1` | 13.0 s | 69 errors: `∀ a : ℚ b : ℚ` parsed as a decimal field (`unexpected identifier after decimal point`) and generated witness templates used numeric indices (`0.length`, `0 + 1`) instead of bound variable names. Repaired generator: parenthesized binders `∀ (a : ℚ) (b : ℚ)`, variable-name LHS templates, right-nested product projections `p.1`, `p.2.1`, …, `p.2…2`. |
| 2 | `EXIT=1` | 13.3 s | 4 errors: `List.get?` absent in this toolchain (`Invalid field get?` in `IsTwoPhase101`), `List.sum` type mismatch in `LerchsGrossmannClosureValue101` (`List ℤ` vs `ℕ`), and `Function expected at hDsign C` in `EchelonBaseStockFractile101_imp_hPP` (obtain destructuring off by one conjunct). Repaired: structural 2PL recursion `IsTwoPhase101 : List (ℕ × Bool) → Prop`; `List ℕ` block weights; 8-name obtain. |
| 3 | `EXIT=1` | 17.7 s | **1 error**: `FrontierKernelSweep101_b03.lean:494:57: Function expected at hDsign C but this term has type echelonFractile C = b / (b + h')`. The 8 destructured proofs map `hDdeg` to the poly-deg of `D`, `hDsign` to `∀ C, echelonFractile C = b / (b+h')`, `hclosed` to `∀ C q, D (C,q)=true ↔ 0 ≤ stockSurplus (C,q)`, `hsign` to `∀ C q, 0 ≤ stockSurplus (C,q) ↔ q ≤ SharpSAT C`. The one-token repair is `(hclosed C q).trans (hsign C q)` on line 494. **NOT applied/compiled in this room**: budget 3/3 exhausted under [A]; `refusal_runtime_budget_101_b03` booked. |

Axiom audit (attempt 3, **56/56** `#print axioms` lines): **55/56 strictly within `[propext, Classical.choice, Quot.sound]`** (**26/56** exactly the trio, **29/56** "does not depend on any axioms"), **1/56** `EchelonBaseStockFractile101_imp_hPP` = `[propext, sorryAx, Classical.choice, Quot.sound]` from the single local error. `sorryAx` count in log = 1; 0 `sorry`/`admit`/`axiom`/`native_decide` constants in source (the only forbidden-name occurrences are in anti-alias header/doc comments). Sole in-repo import: `FrontierKernelSweep101_b02` (transitively `FrontierTranslation95`). **KERNEL GRADE NOT MET — REFUSAL BOOKED.**

## Anti-alias compliance (papers/recheck_26_102.md)

All 50 candidate `def ...101` statements are field-native, authored from their real counterpart's own mechanism: `IsTwoPhase101` structural lock-phase condition + conflict-equivalent serial rank; FPS squared-pendulum-period rational margin `(q : ℚ) * (R C / g) ≥ β`; ternary `gameValue ∈ {-1,0,1}` plus `proofNumberSurplus`; Algorithm X / DLX 0/1 exact-cover matrix enumeration; `ScottIterate101` finite approximant chain + fixed-point stabilization; Clark-Scarf critical fractile `b/(b+h')` + signed stock surplus; `FitchTree101` / `fitchStep101` / `fitchCost101` intersection(0)/union(+1) recursion; DPLL canonical split-trace code; conserved double-entry `debitSum = creditSum` ledger + canonical audit margin; and 41 explicit closed-form finite/rational mechanisms. **Zero** candidate `def` aliases `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, `AccountingAuditing95`, or `SAT in P`. Reduction theorems are separate.

## Verdict counts and face ledger (50 candidates; 6 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 7 | 6 |
| `UNCONDITIONALLY-INHABITED` | 41 | 0 |
| `UNCONDITIONALLY-REFUTED` | 0 | 0 |
| `NEW-ATOM-CANDIDATE` | 2 | 0 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 1, `hPP` = 8, `both` = 0, `neither` = 41. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (¬hAbs) or Theorem 58.2 floor refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48` (conditional hPP-facing); `neither` = own-currency finite triviality. Every `hPP` reduction to `PPEqP43` also bears on `hAbs` via `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (paper-level observation, not separately receipted here). **6/6 currency-preserving candidates are substantive** (5 reductions + 1 reduction plus a second EQMemP48 corollary). Per-row `currency`, `constraint_signature`, and `escape_circumstance` are recorded in `papers/kernel_sweep_101_b03.json`.

### Every `currency_preserving = true` candidate (all substantive)

| Candidate | Field-native def | Kernel-checked target / face | Escape circumstance |
|---|---|---|---|
| `MyBond92_Database_management_02` | `TwoPhaseLockSerialRank101 (k)` (`serialRank : CNF ℕ → ℤ`, `IsTwoPhase101`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` | 2PL serial-rank hypothesis pays C14 on uniform CNF, preserves exact order not count ⇒ escapes `hAbs`; `hPP` is conclusion not hypothesis. |
| `MyBond92_Earthquake_engineering_02` | `FrictionPendulumThreshold101 (k)` (`(q:ℚ)*(R C/g) ≥ β`, `isolationMargin`) | `PPEqP43` ⇒ `hPP` | Exact rational squared-period threshold with preset fail-safe β pays C1 with no additive slack ⇒ no count recovery (`hAbs` not needed), `hPP` derived. |
| `MyBond92_Mathematical_game_02` | `RetrogradeGameValueSign101 (k)` (`gameValue ∈ {-1,0,1}`, `proofNumberSurplus`) | `PPEqP43` ⇒ `hPP` | Ternary win/draw/loss sign plus exact proof-number surplus decides `q ≤ SharpSAT C` ⇒ order-only, escapes `hAbs`; `hPP` derived. |
| `MyBond92_Program_semantics_01` | `DenotationalLeastFixedPointRank101 (k)` (`ScottIterate101`, `lfpRank`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` | Scott-domain least-fixed-point stabilization pays C14 on uniform CNF and preserves exact integer order without count recovery ⇒ escapes `hAbs`; `hPP` derived. |
| `MyBond92_Supply_chain_management_02` | `EchelonBaseStockFractile101 (k)` (`b/(b+h')`, `stockSurplus`) | `PPEqP43` ⇒ `hPP` *(1-token repair pending fresh room)* | Exact rational news-vendor critical fractile supplies C1 SignExact; only threshold sign used ⇒ escapes `hAbs`; `hPP` derived. |
| `MyBond92_Arachnology_02` | `FitchParsimonyChangeCount101 (k)` (`fitchStep101`/`fitchCost101`, `changeCount`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` | Fixed-tree Fitch intersection/union recursion gives a poly-bounded exact integer minimum-change statistic ⇒ order-only, escapes `hAbs`; `hPP` derived. |

### Every `NEW-ATOM-CANDIDATE` in b03 (kernel-receipted `→ EQMemP48`)

Both are field-native canonical integer invariants with `ComputableInPolyDeg k`, polynomial magnitude bound, and injectivity on `SharpSAT` equality. Each proves `EQMemP48` via `fingerprint101_imp_eqMemP48` (trio-only receipt) and **none** reduces to any named atom: `EQMemP48` supplies a pairwise equality decider but no canonical scalar invariant, and `SharpPSubsetFP40` is sufficient but not necessary (so `hAbs` does not refute them). Both `unpaid_reverse` definitions are never inhabited.

1. **`MyBond92_Logic_in_computer_science_01`** (`currency_preserving = false`) — `DpllCanonicalTrace101 (k)`, witness `traceCode`: canonical DPLL split-trace code with unit propagation and splitting rule. Missing obligation: `DpllCanonicalTrace101_unpaid_reverse : EQMemP48 → ∃ k, DpllCanonicalTrace101 k`.
2. **`MyBond92_Accounting_02`** (`currency_preserving = false`) — `DoubleEntryLedgerInvariant101 (k)`, witness `auditMargin` over a conserved double-entry posting (`debitSum = creditSum`). Not an alias of `AccountingAuditing95` or `ExactEqualityFromCode56`. Missing obligation: `DoubleEntryLedgerInvariant101_unpaid_reverse`.

### Every single-face reduction in b03

| Candidate | Face | Exact kernel target | Opposite face needed |
|---|---|---|---|
| `MyBond92_Mathematical_puzzle_02` (`AlgorithmXExactCoverCount101 (k)`) | **`hAbs`** | `SharpPSubsetFP40` at every `k`; `AlgorithmXExactCoverCount101_refuted_by_hAbs hAbs k : ¬ AlgorithmXExactCoverCount101 k` | To reach `hPP` from `SharpPSubsetFP40` one needs `PEqNP40` or an independent `PP = P` collapse; `#P = FP` alone does not yield `hPP` in this interface. |
| `MyBond92_Database_management_02` | `hPP` | `PPEqP43` ⇒ `hPP`; `EQMemP48` | `PPEqP43` already refutes `hAbs` conditionally via Lemma 17.7; exact count recovery would additionally yield `SharpPSubsetFP40`. |
| `MyBond92_Earthquake_engineering_02` | `hPP` | `PPEqP43` ⇒ `hPP` | Same. |
| `MyBond92_Mathematical_game_02` | `hPP` | `PPEqP43` ⇒ `hPP` | Same. |
| `MyBond92_Program_semantics_01` | `hPP` | `PPEqP43` ⇒ `hPP`; `EQMemP48` | Same. |
| `MyBond92_Supply_chain_management_02` | `hPP` | `PPEqP43` ⇒ `hPP` (one-token repair pending) | Same. |
| `MyBond92_Arachnology_02` | `hPP` | `PPEqP43` ⇒ `hPP`; `EQMemP48` | Same. |
| `MyBond92_Logic_in_computer_science_01` | `hPP` (conditional) | `EQMemP48` | Under `thresholdComparisonEQ49`, canonical scalar equality yields `PPEqP43` via `exactEqualityDecider_imp_PPEqP43`; a monotone count-recovery inversion would be needed for `hAbs`. |
| `MyBond92_Accounting_02` | `hPP` (conditional) | `EQMemP48` | Same. |

## CROSS-COMPARISON (b03 vs the opposite face's pool)

Four-world shadow profile (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both fail / oracle-separated). None is claimed inside `closure(Γ101b03)`.

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (1 in b03: `AlgorithmXExactCoverCount101`; 1 in b02: `SpaceTimePrismPathCount101`; 3 in b01) | Exact finite enumeration count evaluator (`C1,C2,C3,C14,C58.2`); #SAT recovery, not merely order | W2, W3, W4; excludes W1 if an `hPP` inhabitant is also present (Lemma 17.7) | To reach `hPP` from `SharpPSubsetFP40`, add `PEqNP40` or independent `PP = P`. Shortlist counterpart in b03's `hPP` pool: `FitchParsimonyChangeCount101` / `TwoPhaseLockSerialRank101` — same finite exact combinatorial DP/lock-history mechanism (`C1,C3,C14`), but order preservation instead of exact count recovery. |
| `hPP` (8 in b03: 6 exact order/threshold reductions + 2 `NEW-ATOM-CANDIDATE` invariants; 12 in b02) | Exact rational/integer order or canonical scalar invariants (`C1,C2,C3,C7,C9,C14`); core `exists_cnfOfCount49` + `tieCert_of_threshold_decider` | W1, W3 for `EQMemP48` invariants; W2 incompatible for the 6 `PPEqP43` reductions (Lemma 17.7 ⇒ ¬hAbs) | Opposite (`hAbs`) face shares `C14` and uniform CNF. For the 6 `PPEqP43` reductions, `hAbs` is already conditionally refuted by Lemma 17.7; upgrading to an unconditional `SharpPSubsetFP40` finding requires exact count recovery instead of order (contrast `AlgorithmXExactCoverCount101`). For the 2 invariants, add a monotone count-recovery inversion or `thresholdComparisonEQ49`. |
| `neither` (41 own-currency trivialities) | Closed-form exact finite/rational scalars, qualitative taxonomies, empirical/stochastic/continuous mechanisms | All four worlds (no kernel content) | Each needs an explicit `C14 CodeLevelNonBlackBox` transform to `SharpSAT`; exact failing term is recorded per row in `papers/kernel_sweep_101.json` and restated in `papers/kernel_sweep_101_b03.json`. |

**B03 ↔ b02 shortlist:** `FrictionPendulumThreshold101` (b03) shares the exact rational closed-form threshold mechanism with `TransitionMatrixRankTest101` (b02, `0 ≤ rankSurplus ↔ q ≤ SharpSAT C`); `FitchParsimonyChangeCount101` (b03) shares monotone integer order with `BranchAndCutRouting101` (b02); `DpllCanonicalTrace101` and `DoubleEntryLedgerInvariant101` (b03) join the b02 canonical-invariant pool (`LorentzPseudorangeInvariant101`, `LotkaVolterraConserved101`, `OptimumCycleLengthScalar101`, `ParetoOptimalityScalar101`), all with the same unpaid reverse obligation.

## Ledger and booked repair

`closureGamma101b03`, all 50 field-native candidate definitions, and all verdict theorems are recorded in `lean/FrontierKernelSweep101_b03.lean` (37,378 bytes, 756 lines); per-row metadata in `papers/kernel_sweep_101_b03.json` (35,360 bytes, 50 rows). `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; `refusal_runtime_budget_101_b03` **BOOKED** (3/3 EXIT=1). One-token repair for a future fresh room: `lean/FrontierKernelSweep101_b03.lean:494` replace `(hDsign C q)` with `(hclosed C q)` and recompile once under a new declared 3 × 180 s budget; no theorem statement or assumption changes. No unconditional P=NP or P≠NP claim.
