# ROOM 101 / b02 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 51–100)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json rows 51..100 (10 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             YES — 9 substantive field-native REDUCED-TO-NAMED-ATOM receipts
             (8 to PPEqP43 => hPP, 1 to SharpPSubsetFP40 / hAbs), 4 genuine
             NEW-ATOM-CANDIDATEs (canonical conserved/closed-form scalar
             invariants implying EQMemP48, with the reverse obligation booked),
             37 own-currency UNCONDITIONALLY-INHABITED trivialities, 0 refuted,
             0 OUT-OF-INTERFACE. 10/10 currency-preserving candidates are
             substantive (9 reductions + 1 new atom). EXIT=0 on attempt 3/3;
             71/71 `#print axioms` lines strictly within
             [propext, Classical.choice, Quot.sound], 0 `sorryAx`, 0 warnings.
             Neither hAbs nor hPP is inhabited; REACHABILITY = 0, CROSSES = 0.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per batch file under
             `lean-build-slot.ps1 -Mode Run -Owner tierc-101`. b02 consumed
             3/3 (attempts 1 and 2 EXIT=1 on local mechanical type errors,
             attempt 3 EXIT=0, 0 timeouts); `refusal_runtime_budget_101_b02`
             is NOT booked, no tolerance widened. Separate room papers and
             disjoint files for b01 (refusal booked) and b02 (kernel grade).
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/translation_room_95.md` :148 (known-good build command),
             `papers/translation_room_100.md` (`FrontierRealImport100`,
             EXIT=0, 33/33 trio), `lean/FrontierRealImport100.lean`,
             `lean/FrontierTranslation95.lean`, `lean/FrontierTierC45..49.lean`,
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`.
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (LP/branch-and-cut cost, Lorentz pseudorange root,
             rank surplus, conserved ODE quantity, soil decision-key score,
             min-cost commodity flow, routing hop cost, prism path value,
             capacity margin, Westgard rule score, Huffman prefix cost, finite
             closed-form algorithms); currency = exact integer/rational/order;
             anchor = `#print axioms` receipt. Effects travel, causes do not.
             [B] search coverage is not a proof obligation; [C] unbundle vs
             import remain distinct moves.
LIMIT:       `ClosureGamma101b02 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma101b02` (trio-only). Declared as a formal condition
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
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b02.lean -o FrontierKernelSweep101_b02.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | 7 errors: `HPow ℚ ℚ` (rational exponent) in `InverseDistanceDecay101` and `PowerLawApproximation101`; nested-pair projection mismatch `p.2.2.1` vs `p.2.2` in `InputOutputFlowBalance101_inhabited`. |
| 2 | `EXIT=1` | 4 `error(lean.invalidField): Invalid field 'natAbs' ... Rat.natAbs` in the same two finite-rational power-law statements; repaired to `β.num.natAbs` / `h.num.natAbs` (`Int.natAbs`). |
| 3 | **`EXIT=0`** | 0 errors, 0 warnings; `lean/FrontierKernelSweep101_b02.olean` = 358,048 bytes, `lean/FrontierKernelSweep101_b02.lean` = 53,799 bytes (52,140 bytes at attempt 3 before final JSON-only regeneration). |

Axiom audit (attempt 3, **71/71** `#print axioms` lines): **53/71 strictly `[propext, Classical.choice, Quot.sound]`**, **18/71 "does not depend on any axioms"** (empty axiom set, a strict subset of the approved trio), **0 `sorryAx`**, 0 `sorry`/`admit`/`axiom`/`native_decide` constants, sole import `FrontierTranslation95` (in-repo). **KERNEL GRADE MET.**

## Anti-alias compliance (papers/recheck_26_102.md)

All 50 `def ...101` statements are field-native: explicit finite closed-form rational mechanisms (`TwoStageAccessibilityRatio`, `PIDQuarterDecayLaw`, `LuceMarketShare`, `SedimentBalanceClosedForm`, `LanchesterAttritionInvariant`, `LyapunovConvergenceCertificate`, `PontryaginHamiltonianMaximum`, …), explicit signed statistics (`TransitionMatrixRankTest101` `rankSurplus`, `ShannonCapacityThreshold101` `capacityMargin`), explicit monotone scalar costs (`BranchAndCutRouting101` `routeCost`, `SoilDecisionKey101` `soilKeyScore`, `MinCostCommodityFlow101` `flowCost`, `StoreForwardRouting101` `hopCost`, `WestgardControlRule101` `controlRuleScore`, `HuffmanPrefixCost101` `prefixCost`), explicit canonical invariants (`LorentzPseudorangeInvariant101`, `LotkaVolterraConserved101`, `OptimumCycleLengthScalar101`, `ParetoOptimalityScalar101`), and an explicit arc-list critical-path count evaluator (`SpaceTimePrismPathCount101`). **Zero** candidate `def` aliases a named interface atom; reduction theorems are separate.

## Verdict counts and face ledger (50 candidates; 10 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 9 | 9 |
| `UNCONDITIONALLY-INHABITED` | 37 | 0 |
| `UNCONDITIONALLY-REFUTED` | 0 | 0 |
| `NEW-ATOM-CANDIDATE` | 4 | 1 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 1, `hPP` = 12, `neither` = 37, `both` = 0. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (¬hAbs) or Theorem 58.2 floor refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48` (conditional hPP-facing); `neither` = own-currency finite triviality. Every `hPP` reduction to `PPEqP43` also bears on `hAbs` via `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (paper-level observation, not separately receipted here).

**Substantive kernel-checked reductions (all 10 currency-preserving candidates):**

| Candidate | Field-native def | Kernel-checked target / face |
|---|---|---|
| `Logistics_02` | `BranchAndCutRouting101` (`routeCost : CNF ℕ → ℤ`, exact monotone order) | `PPEqP43` ⇒ `hPP`, `EQMemP48` |
| `Mathematical_system_theory_02` | `TransitionMatrixRankTest101` (`rankSurplus : CNF ℕ × ℕ → ℤ`, `0 ≤ rankSurplus ↔ q ≤ SharpSAT C`) | `PPEqP43` ⇒ `hPP` |
| `Soil_geography_02` | `SoilDecisionKey101` (`soilKeyScore`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` |
| `Space_logistics_02` | `MinCostCommodityFlow101` (`flowCost`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` |
| `Telecommunications_engineering_02` | `StoreForwardRouting101` (`hopCost`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` |
| `Time_geography_02` | `SpaceTimePrismPathCount101` (arc-list critical path) | `SharpPSubsetFP40` (`hAbs` refutes at every `k`) |
| `Wireless_computing_Mobile_computing_02` | `ShannonCapacityThreshold101` (`capacityMargin`) | `PPEqP43` ⇒ `hPP` |
| `Clinical_pathology_02` | `WestgardControlRule101` (`controlRuleScore`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` |
| `Communication_physics_02` | `HuffmanPrefixCost101` (`prefixCost`) | `PPEqP43` ⇒ `hPP`, `EQMemP48` |
| `Mathematical_geography_02` | `LorentzPseudorangeInvariant101` (`pseudorangeRoot`) | **`NEW-ATOM-CANDIDATE`** → `EQMemP48` |

The exact failing terms spent by the real counterparts are recorded per row in `papers/kernel_sweep_101_b01_b02.json` (e.g. `Wireless_computing_Mobile_computing_02`: asymptotic blocklength / arbitrarily small rather than zero error, `C1 SignExact`, `C14`, `C4 UniformCircuitDomain`; `Soil_geography_02`: fixed pedological thresholds, `C1`, `C4`).

## Every `NEW-ATOM-CANDIDATE` in b02 (kernel-receipted `→ EQMemP48`)

All four are **canonical scalar invariants**: `∃ (inv : CNF ℕ → ℤ) (p : Polynomial ℕ), ComputableInPolyDeg k inv encCNF encIntBin ∧ (∀ C, |inv C| ≤ 2 ^ p.eval (encCNF C).length) ∧ ∀ C C', inv C = inv C' ↔ SharpSAT C = SharpSAT C'`. Each is field-native, same exact integer equality currency, uniform CNF domain, zero slack, no oracle/approximation; each proves `EQMemP48` via `fingerprint101_imp_eqMemP48` (trio-only receipt), and **none** reduces to any named atom: `EQMemP48` supplies a pairwise equality decider but no canonical scalar fingerprint, and `SharpPSubsetFP40` is sufficient but not necessary for such an injective non-monotone invariant (hence `hAbs` does not refute it).

1. **`MyBond92_Mathematical_geography_02`** (`currency_preserving = true`) — `LorentzPseudorangeInvariant101 (k : ℕ)`, witness `pseudorangeRoot`: exact closed-form inversion of a 4×4 Lorentz-metric system with a unique pseudorange-consistent root. Missing kernel obligation: `LorentzPseudorangeInvariant101_unpaid_reverse : EQMemP48 → ∃ k, LorentzPseudorangeInvariant101 k`.
2. **`MyBond92_Population_biology_02`** — `LotkaVolterraConserved101 (k : ℕ)`, witness `conservedH`: exact conserved equality certifying closed periodic orbits in a two-species ODE model. Missing obligation: `LotkaVolterraConserved101_unpaid_reverse`.
3. **`MyBond92_Transportation_engineering_02`** — `OptimumCycleLengthScalar101 (k : ℕ)`, witness `cycleLength`: exact closed-form algebraic equality for the optimum cycle length in a simplified random-arrival intersection model. Missing obligation: `OptimumCycleLengthScalar101_unpaid_reverse`.
4. **`MyBond92_Accounting_scholarship_02`** — `ParetoOptimalityScalar101 (k : ℕ)`, witness `paretoMargin`: exact Pareto-optimality condition in a finite principal-agent model. Missing obligation: `ParetoOptimalityScalar101_unpaid_reverse`.

## CROSS-COMPARISON (single-face finds → opposite-face shortlist)

Four-world shadow profile (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both faces fail / oracle-separated). None is claimed inside `closure(Γ101)`.

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (1): `SpaceTimePrismPathCount101` (`SharpPSubsetFP40`; hAbs refutes at every `k`) | Exact arc-list critical-path integer count evaluator; `C1,C2,C3,C14,C58.2` | W2, W3, W4; excludes W1 if an `hPP` inhabitant is also present (Lemma 17.7 would contradict `hAbs`) | To reach `hPP` from `SharpPSubsetFP40`, one needs `PEqNP40` (`P = NP`) or an independent `PP = P` collapse; `#P = FP` does **not** yield `hPP` in this interface. Shortlist counterpart in the opposite (`hPP`) pool: `BranchAndCutRouting101` / `MinCostCommodityFlow101` — same exact DAG/flow optimization mechanism (`C1,C3,C14`), but only *order* preservation instead of exact count recovery. |
| `hPP` (12): 8 monotone-order / signed-statistic reductions to `PPEqP43`, plus 4 `NEW-ATOM-CANDIDATE` invariants to `EQMemP48` | Exact order/equality of integer scalar statistics; `C1,C2,C3,C7,C9,C14`; core `exists_cnfOfCount49` + `tieCert_of_threshold_decider` | W1, W3 (W2 incompatible for the 8 `PPEqP43` reductions via Lemma 17.7 ⇒ ¬hAbs; W3 compatible with `EQMemP48` invariants) | Opposite (`hAbs`) face shares `C14` and uniform CNF; the missing ingredient for the 8 `PPEqP43` reductions to become `hAbs` findings is only the interface's `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (they already refute `hAbs` conditionally). For the 4 invariants, the missing ingredient is a *count-recovery* (monotone inversion) obligation rather than scalar equality; under `thresholdComparisonEQ49` they instead yield `PPEqP43` ⇒ `hPP` via `exactEqualityDecider_imp_PPEqP43`. |
| `neither` (37 own-currency trivialities) | Finite exact rational/list closed forms, continuous/statistical/empirical/heuristic currencies | All four worlds (no kernel content) | To enter either face, each needs an explicit `C14 CodeLevelNonBlackBox` transform to `SharpSAT` — the exact failing term recorded in `papers/kernel_sweep_101_b01_b02.json`. |

## Ledger

`closureGamma101b02`, all 14 shared kernel helpers, all 50 field-native candidate definitions, and all verdict theorems are kernel-receipted (`EXIT=0`, trio-only / axiom-free, 0 `sorryAx`). `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; `refusal_runtime_budget_101_b02` NOT booked. No unconditional P=NP or P≠NP claim. The sibling batch `b01` (candidates 1–50) booked `refusal_runtime_budget_101_b01` on 3/3 `EXIT=1` (single local rational-encoding error) and awaits a fresh-budget repair room.
