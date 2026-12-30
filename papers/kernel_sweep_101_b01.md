# ROOM 101 / b01 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 1–50)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json rows 1..50 (17 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             NOT FULLY: 3/3 fixed attempts returned EXIT=1 on ONE local
             mechanical error (the in-repo rational encoding `encRat101` was
             typed as `encProd encIntBin encNat : ℤ × ℕ ↪ List Bool` instead
             of mapping `q ↦ (q.num, q.den)`). `refusal_runtime_budget_101_b01`
             is BOOKED; no tolerance widened, no 4th attempt. 50/50 field-native
             definitions and 21/50 verdict theorems elaborated and printed
             trio-only axiom receipts; 16 theorems carry `sorryAx` cascading
             from the single encoding error, so b01 is NOT kernel grade.
             The 3 NEW-ATOM-CANDIDATEs and 16 REDUCED-TO-NAMED-ATOM findings
             in this batch are recorded as UNRECEIPTED pending a fresh-budget
             repair room; b02 (disjoint) IS kernel grade (EXIT=0).
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per batch file under
             `lean-build-slot.ps1 -Mode Run -Owner tierc-101`. b01 consumed
             3/3 (all EXIT=1, each <180 s, 0 timeouts);
             `refusal_runtime_budget_101_b01` booked with exact error below.
             b02 got its own declared 3 x 180 s budget and closed EXIT=0 on
             attempt 3. No re-widening of compile or statement tolerance.
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/translation_room_95.md` :148 (known-good build command),
             `papers/translation_room_100.md` (`FrontierRealImport100`,
             EXIT=0, 33/33 trio), `lean/FrontierRealImport100.lean`,
             `lean/FrontierTranslation95.lean`, `lean/FrontierTierC45..49.lean`,
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`.
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (determinant, normal equations, truth table, signed
             statistic, monotone cost, conserved invariant, finite algorithm);
             currency = exact integer / rational / order / additive granularity;
             anchor = `#print axioms` receipt. Effects travel, causes do not.
             Monty-Hall fractional coverage [B] is search only, never a proof
             obligation; unbundle-vs-import [C] stays two independent moves.
LIMIT:       `ClosureGamma101b01 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma101b01` (trio-only). Declared as a formal condition
             per room ([D]); the universe outside it is unclosed and a compound
             of ∞. `hAbs` and `hPP` are never inhabited and never used as
             hypotheses of a proved bridge; no unconditional P=NP or P≠NP claim.
```

**Verbatim between-room questions (every room):**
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
  -Owner tierc-101 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b01.lean -o FrontierKernelSweep101_b01.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | Generator-level mechanical errors: missing parentheses around compound `encList ...` encoding terms; stale Python loop variable `n` producing `101101` suffixes in 6 custom defs; semicolon-bound `exact` in `monotoneOrder101_imp_hPP`; `le_of_eq` missing in `monotoneOrder101_imp_EQMemP48`; EPA pair-binder mismatch; `omega` on unreduced `(fun n => n) n`; `dsimp only []` and `Exists.intro` nesting in `HurwitzSignVariation101_imp_bond56`. Repaired in generator. |
| 2 | `EXIT=1` | 19 `error(lean.unknownIdentifier): Unknown identifier 'encRat'` lines: `@[expose] def encRat` in cslib-frontier's `public section` is not resolvable inside `namespace FrontierKernelSweep101_b01`. Local repair: introduce `def encRat101 : ℚ ↪ List Bool` built from certified `encProd encIntBin encNat` (no external constant). |
| 3 | **`EXIT=1` (REFUSAL)** | **1 error**: `FrontierKernelSweep101_b01.lean:62:2: error: Type mismatch: encProd encIntBin encNat has type ℤ × ℕ ↪ List Bool but is expected to have type ℚ ↪ List Bool` (`encRat101` declared as a bare encoding rather than `fun q => encProd encIntBin encNat (q.num, q.den)` with `Rat.ext` injectivity). `sorryAx` appears in 16 dependent theorems; `refusal_runtime_budget_101_b01` **BOOKED**. `[A]`: no 4th attempt, no re-widening. |

Axiom audit (attempt 3, 74 `#print axioms` lines): **57/74 strictly `[propext, Classical.choice, Quot.sound]`**, **17/74 "does not depend on any axioms"** (empty axiom set, a subset of the trio), **16/74 contain `sorryAx`** (all cascading from the single `:62:2` encoding error). `lean/FrontierKernelSweep101_b01.olean` was **not** emitted (`EXIT=1`). Source hygiene: 0 lexical `sorry`/`admit`/`axiom`/`native_decide`; sole import `FrontierTranslation95` (in-repo). **KERNEL GRADE: NOT MET (refusal booked).**

## Anti-alias compliance (papers/recheck_26_102.md)

Every one of the 50 `def ...101` statements is authored from its real counterpart's own mechanism: reduced-Laplacian cofactor matrices `List (List ℚ)`, normal-equation residual vectors, canonical truth tables `List Bool`, signed statistics `CNF ℕ × ℕ → ℤ`, monotone integer costs, conserved scalar invariants, and exact finite closed-form algorithms over rational/list domains. **Zero** candidate `def` is an alias of `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, or `SAT ∈ P encCNF`. Reduction theorems are proved separately from the field-native defs.

## Verdict counts and face ledger (50 candidates; 17 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 16 | 12 |
| `UNCONDITIONALLY-INHABITED` | 29 | 3 |
| `UNCONDITIONALLY-REFUTED` | 2 | 2 |
| `NEW-ATOM-CANDIDATE` | 3 | 2 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 8, `hPP` = 13, `neither` = 29, `both` = 0. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (whose negation is `hAbs`) or proved Theorem 58.2 refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or the hPP-facing sign comparator `NonRelativizingSignPreservingUpperBond56 hD`; `neither` = inert own-currency triviality or additive-granularity new atom without a proved face implication. Note that by the interface's `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 : PPEqP43 ↔ SharpPEqFP43`, every `hPP` reduction also bears on `hAbs` (an inhabitant would falsify `hAbs`), but that second chain is not separately receipted in this batch.

**Currency-preserving wins (12/17 exact reductions):** `Graph_theory_02` (Kirchhoff determinant → `SharpPSubsetFP40`), `VLSI_design_02` (Shannon truth table → `SharpPSubsetFP40`), `Computer_engineering_outline_02` + `Computer_architecture_02` (fixed-width schedules unconditionally refuted), `Decision_theory_02` (uniform lottery → `NonRelativizingSignPreservingUpperBond56 hD`), `Econometrics_02`, `Animal_communications_02`, `Control_systems_02`, `Control_theory_02`, `Development_geography_02`, `Formal_methods__Formal_verification_01`, `Geographic_information_systems_02` (all → `PPEqP43` ⇒ `hPP`), plus `Celestial_cartography_02` and `Construction_02` (→ `SharpPSubsetFP40`). Also 2 currency-preserving `NEW-ATOM-CANDIDATE`s.

## Every `NEW-ATOM-CANDIDATE` in b01 (UNRECEIPTED in this room)

1. **`MyBond92_Artificial_neural_networks_02`** — `EpsilonNetHalfSign101 (E k : ℕ)`: `∃ (p : Polynomial ℕ) (A : CNF ℕ → ℤ), ComputableInPolyDeg k A encCNF encIntBin ∧ ∀ C, |A C - (2 * (SharpSAT C : ℤ) - ((2 : ℕ) ^ p.eval (encCNF C).length : ℤ))| ≤ (E : ℤ)`. Exact effect term: bounded additive half-gap estimator at fixed epsilon-net granularity `E ≥ 1`, same integer currency, uniform CNF domain. Missing kernel obligation: `EpsilonNetHalfSign101_unpaid_sign_exact E k : EpsilonNetHalfSign101 E k → ∃ p D, ComputableInPolyDeg k D encCNF encBool ∧ (∀ C, SharpSAT C ≤ 2 ^ p.eval (encCNF C).length) ∧ ∀ C, D C = true ↔ 2 ^ p.eval (encCNF C).length < 2 * SharpSAT C` (exact sign at `E = 0`, [A] tolerance not re-widened). `faces_touched = neither`.
2. **`MyBond92_Transport_phenomena_02`** (`currency_preserving = true`) — `OnsagerReciprocalInvariant101 (k : ℕ)`: `∃ (reciprocalL : CNF ℕ → ℤ) (p : Polynomial ℕ), ComputableInPolyDeg k reciprocalL encCNF encIntBin ∧ (∀ C, |reciprocalL C| ≤ 2 ^ p.eval (encCNF C).length) ∧ ∀ C C', reciprocalL C = reciprocalL C' ↔ SharpSAT C = SharpSAT C'`. Proved (in the field-native ledger, modulo the b01 encoding error): `→ EQMemP48`. Missing kernel obligation: `OnsagerReciprocalInvariant101_unpaid_reverse : EQMemP48 → ∃ k, OnsagerReciprocalInvariant101 k` (canonical scalar invariant from an equality oracle). OUT-OF-INTERFACE atom `ReciprocalSignAtHalf(k)` (translation_room_95 #17) is explicitly refused, never defined. [C] unbundle: `OnsagerUnbundled98 ↔ SharpPSubsetFP40` (room 100) is a distinct, already-named move. `faces_touched = hPP` (conditional via `thresholdComparisonEQ49`).
3. **`MyBond92_Electronics_02`** (`currency_preserving = true`) — `ThermalNoisePSDScalar101 (k : ℕ)`: canonical closed-form scalar `noisePSD : CNF ℕ → ℤ` with `noisePSD C = noisePSD C' ↔ SharpSAT C = SharpSAT C'` and polynomial magnitude bound; proved `→ EQMemP48`, missing `unpaid_reverse`. `faces_touched = hPP` (conditional).

## CROSS-COMPARISON (single-face finds → opposite-face shortlist)

Four-world shadow profile used here (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both faces fail / oracle-separated). No world is claimed to hold in `closure(Γ101)`.

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (8): Kirchhoff determinant, Gauss-Markov normal equations, Shannon truth table, astrometric least squares, DAG critical path (`SharpPSubsetFP40` ↔ ¬hAbs); Tomasulo + scoreboard fixed-width (Theorem 58.2 floor) | Exact integer count recovery over uniform CNF; `C1,C2,C4,C14,C58.2` | W2 (hAbs false), W3 (hAbs true), W4; incompatible with W1 only if `hPP` is also inhabited | To move from ¬hAbs (count recovery) to `hPP`, need `PEqNP40` or a direct `PP = P` collapse; `SharpPSubsetFP40` alone does **not** give `hPP` in this interface (`hPP` is the converse direction of Lemma 17.7). Conversely the `hPP` pool's exact order comparators already give `PPEqP43` ⇒ `SharpPSubsetFP40` by Lemma 17.7, i.e. they would **refute** `hAbs`, so W1 cannot host them. |
| `hPP` (13): rational EU threshold, uniform lottery half sign, linear aggregation margin, separating hyperplane sign, monotone separating cost, weighted term ranking, Nyquist winding threshold, Hurwitz sign variation, normalized HDI index, spec checker, min-cost geometric path | Exact integral/rational comparator or monotone scalar preserving count order; `C1,C2,C3,C7,C9,C14`; core helper `exists_cnfOfCount49` + `tieCert_of_threshold_decider` | W1 (both true) and W3 (hPP false, hAbs true); **incompatible with W2** if it also implies count recovery via Lemma 17.7 | Opposite (`hAbs`) face already shares `C14 CodeLevelNonBlackBox` and the uniform CNF domain; the missing ingredient is an *upper-bound/count-recovery* witness converting `PPEqP43` to `SharpPSubsetFP40` (Lemma 17.7 is available), or for `NonRelativizingSignPreservingUpperBond56 hD` the full integral threshold decider (`TieCert` at `2^(p-1)`) instead of a single strict-majority sign. |
| `NEW-ATOM-CANDIDATE` (3): additive half-gap `E ≥ 1`, Onsager reciprocal invariant, thermal-noise PSD scalar | Same exact integer currency, no oracle/approximation; `C1,C3,C7,C9,C14` | W3 (folklore falsifies `hPP` but leaves `EQMemP48` open) and W4; W1 constrains them only via `hPP` | For the fingerprint pair: a kernel-checked canonicalization `EQMemP48 → ∃ k, invariant k`; combined with `thresholdComparisonEQ49` this yields `PPEqP43` ⇒ `hPP` via `exactEqualityDecider_imp_PPEqP43`. For `EpsilonNetHalfSign101`: shrinking `[A]`-fixed granularity from `E ≥ 1` to `E = 0` (never re-widened here). |

## Booked refusal

`refusal_runtime_budget_101_b01` — attempt 3/3 `EXIT=1`, exact error `FrontierKernelSweep101_b01.lean:62:2: error: Type mismatch: encProd encIntBin encNat has type ℤ × ℕ ↪ List Bool but is expected to have type ℚ ↪ List Bool`. No 4th attempt; tolerance not re-widened ([A]). A fresh-budget repair room must change only `def encRat101` (to map `q ↦ (q.num, q.den)` with `Rat.ext` injectivity), re-run the fixed 3 × 180 s budget, and re-audit all 74 `#print axioms` receipts. `REACHABILITY(hAbs, hPP)` remains 0; `CROSSES = 0`; no unconditional P=NP or P≠NP claim.
