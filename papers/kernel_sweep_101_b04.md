# ROOM 103 / b04 — EXHAUSTIVE KERNEL REDUCTION SWEEP (CANDIDATES 101–150)

```
DECIDES:     Can 50 field-native Lean statements, one per candidate from
             papers/kernel_sweep_101.json rows 101..150 (3 currency-preserving),
             authored independently of every named interface atom and tested
             against the certified in-repo interface, produce a kernel-grade
             receipt toward hAbs : ValiantReceiptAbsence36 or
             hPP : PEqNP40 -> PPEqP43, or a genuine NEW-ATOM-CANDIDATE?
             YES — 2 substantive field-native REDUCED-TO-NAMED-ATOM receipts
             (1 to PPEqP43 => hPP from the exact h-index monotone rank fixed
             point; 1 to SharpPSubsetFP40 / hAbs from the exact additive
             Hamming-ball binomial volume count), 1 genuine NEW-ATOM-CANDIDATE
             (canonical conserved KCL/KVL conductance scalar invariant implying
             EQMemP48, reverse obligation booked), 47 own-currency
             UNCONDITIONALLY-INHABITED trivialities, 0 refuted,
             0 OUT-OF-INTERFACE. 3/3 currency-preserving candidates are
             substantive. EXIT=0 on attempt 2/3; 53/53 `#print axioms` lines
             strictly within [propext, Classical.choice, Quot.sound], 0
             `sorryAx`, 0 errors, 0 warnings. Neither hAbs nor hPP is
             inhabited; REACHABILITY = 0, CROSSES = 0.
HOURS:       Fixed sliderule [A] declared BEFORE attempt 1: 3 compile
             attempts x 180 s wall-clock per batch file under
             `lean-build-slot.ps1 -Mode Run -Owner tierc-103`. b04 consumed
             2/3 (attempt 1 EXIT=1 on 2 local mechanical errors; attempt 2
             EXIT=0, 0 timeouts); `refusal_runtime_budget_103_b04` is NOT
             booked, no tolerance widened. Separate room papers and disjoint
             files for b05 (also EXIT=0).
PRIOR CASE:  `papers/recheck_26_102.md` (11 of 26 previous tests were
             definitional aliases; only 10 substantive field-native),
             `papers/translation_room_95.md` :148 (known-good build command),
             `papers/kernel_sweep_101.md`, `papers/kernel_sweep_101.json`,
             `papers/currency_preserving_screen_101.json`,
             `papers/kernel_sweep_101_b01.md`, `papers/kernel_sweep_101_b02.md`
             (b02 kernel-grade template and shared receipt helpers).
ANALOGUE:    Import inspection desk (Fig 6 :30): actors = 50 field-native
             mechanisms (h-index monotone rank fixed point, additive Hamming
             ball volume, KCL/KVL conductance balance, Michaelis-Menten rate,
             GapP difference, Euler characteristic, Bellman-Ford relaxation,
             Mann-Whitney rank statistic, Kalman innovation gain); currency =
             exact integer / rational / additive / order; anchor =
             `#print axioms` receipt. Effects travel, causes do not.
             [B] fractional coverage is search only, never a proof obligation;
             [C] unbundle-vs-import remain two independent moves.
LIMIT:       `ClosureGamma101B04 := FrontierTierC49.ClosureGamma49`, witnessed
             by `closureGamma101B04` (trio-only). Declared as a formal condition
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
  -Owner tierc-103 -Command
  "cd lean; Set-Item env:LEAN_PATH .; lake env lean -R . FrontierKernelSweep101_b04.lean -o FrontierKernelSweep101_b04.olean"
```

| Attempt | Result | Exact errors / repairs |
|---|---|---|
| 1 | `EXIT=1` | 2 errors + 1 cascade: `:303:2` `Type mismatch` — `thresholdDecider101_imp_PPEqP43 D hkD …` left the implicit `{α : Type}` of `PPEqP43` unresolved (`∀ (enc : ?m.328 ↪ List Bool), PP enc = P enc` vs `PPEqP43`); repaired by explicit `: PPEqP43` type ascription. `:778:68` `error(lean.synthInstanceFailed): failed to synthesize instance of type class HMul ℕ ℕ ℚ` in `GiniSimpsonDiversity101` (expected-type propagation forced `x * x` to ℚ); repaired by annotating `fun x => (x * x : ℕ)`. `:782:8` `No goals to be solved` cascaded from the `:778` failure. |
| 2 | **`EXIT=0`** | 0 errors, 0 warnings; `lean/FrontierKernelSweep101_b04.olean` = 330,696 bytes, `lean/FrontierKernelSweep101_b04.lean` = 52,221 bytes. |

Axiom audit (attempt 2, **53/53** `#print axioms` lines): **25/53 strictly `[propext, Classical.choice, Quot.sound]`**, **1/53 `[propext]`** (strict subset of the trio), **27/53 "does not depend on any axioms"** (empty set, strict subset of the trio), **0 `sorryAx`**, 0 `sorry`/`admit`/`axiom`/`native_decide` constants, sole import `FrontierTranslation95` (in-repo). **KERNEL GRADE MET.**

## Anti-alias compliance (papers/recheck_26_102.md)

All 50 candidate `def`s in `lean/FrontierKernelSweep101_b04.lean` are field-native and built from their real counterpart's mechanism: `HIndexRankFixedPoint101` (exact finite monotone citation-rank fixed point `h = max { r : at least r entries ≥ r }` on `List ℕ`, with exact integral threshold decider), `HammingBallVolumeCount101` (exact additive binomial volume `∑_{i≤t} choose(n,i)` of disjoint radius-t Hamming balls), `KirchhoffConductanceInvariant101` (exact rational conductance matrix `G` with `kclKvlSatisfied101 G x b := G.map (row·x) = b` and conserved integer node-potential scalar), plus 47 exact rational/list closed forms (`MichaelisMentenRate101`, `GapPIntegerDifference101`, `NoFreeLunchAverage101`, `MannWhitneyAUCCount101`, `EulerPolyhedronCharacteristic101`, `ChangRobertsWorstCaseMessages101`, `BellmanFordRelaxationCount101`, `GiniSimpsonDiversity101`, `KalmanInnovationGain101`, `EnterpriseArchitectureGrid101`, …). **Zero** candidate `def` aliases `NonRelativizingSignPreservingUpperBond56`, `HalfCertShape k`, `PPEqP43`, `SharpPSubsetFP40`, `ExactEqualityFromCode56`, `CountLevelNegation67`, `thresholdComparisonEQ49`, `ExactEqualityDecider k`, or `SAT ∈ P encCNF`. Reduction theorems are proved separately via shared kernel helpers.

## Verdict counts and face ledger (50 candidates; 3 `currency_preserving = true`)

| Verdict | Count | `currency_preserving = true` |
|---|---:|---:|
| `REDUCED-TO-NAMED-ATOM` | 2 | 2 |
| `UNCONDITIONALLY-INHABITED` | 47 | 0 |
| `UNCONDITIONALLY-REFUTED` | 0 | 0 |
| `NEW-ATOM-CANDIDATE` | 1 | 1 |
| `OUT-OF-INTERFACE` | 0 | 0 |

`faces_touched`: `hAbs` = 1, `hPP` = 2, `both` = 0, `neither` = 47. Criterion: `hAbs` = proved reduction to `SharpPSubsetFP40` (whose negation is `hAbs`) or `hAbs`-refutation; `hPP` = proved implication to `PPEqP43`, `hPP`, or `EQMemP48` (conditional hPP-facing); `neither` = own-currency finite triviality. By the interface's `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45 : PPEqP43 ↔ SharpPEqFP43`, the `HIndexRankFixedPoint101` reduction also bears conditionally on `hAbs`, but that chain is not separately receipted here.

**Every currency-preserving / substantive kernel-checked finding:**

| Candidate | Field-native def | Kernel-checked target / face |
|---|---|---|
| `MyBond92_Bibliometrics_02` | `HIndexRankFixedPoint101` (`hIndexFixedPoint101` exact monotone rank fixed point on citation counts; `HIndexCitationDecider101`) | `PPEqP43` ⇒ `hPP` (`thresholdDecider101_imp_PPEqP43`, `TieCert` at the exact half), `EQMemP48` |
| `MyBond92_Coding_theory_02` | `HammingBallVolumeCount101` (`hammingBallVolume101` additive binomial ball count) | `SharpPSubsetFP40` (`hAbs` refutes at every `k`; `countMap101_refuted_by_hAbs`) |
| `MyBond92_Electricity_01` | `KirchhoffConductanceInvariant101` (`kclKvlSatisfied101`, `nodePotentialSum`) | **`NEW-ATOM-CANDIDATE`** → `EQMemP48` (`fingerprint101_imp_eqMemP48`) |

The exact failing terms spent by the real counterparts are recorded per row in `papers/kernel_sweep_101_b04_b05.json` (e.g. `Bibliometrics_02`: `C1 SignExact` rank threshold at `h` rather than additive `<1` at `2^(n-1)`, `C14 CodeLevelNonBlackBox`, `C2 q1/q2` database coverage and self-citation bias; `Coding_theory_02`: fixed code parameters `n,k,t,q`, `C4 UniformCircuitDomain`; `Electricity_01`: conserved linear equalities over real/complex values, `C4` lumped linear element model).

## Every `NEW-ATOM-CANDIDATE` in b04 (kernel-receipted `→ EQMemP48`)

1. **`MyBond92_Electricity_01`** (`currency_preserving = true`) — `KirchhoffConductanceInvariant101 (k : ℕ)`: `∃ (circuitMatrix : CNF ℕ → List (List ℚ)) (sourceVector : CNF ℕ → List ℚ) (nodePotentialSum : CNF ℕ → ℤ) (p : Polynomial ℕ), ComputableInPolyDeg k circuitMatrix encCNF (encList (encList encRat101)) ∧ ComputableInPolyDeg k sourceVector encCNF (encList encRat101) ∧ ComputableInPolyDeg k nodePotentialSum encCNF encIntBin ∧ (∀ C, ∃ x, kclKvlSatisfied101 (circuitMatrix C) x (sourceVector C)) ∧ (∀ C, |nodePotentialSum C| ≤ 2 ^ p.eval (encCNF C).length) ∧ ∀ C C', nodePotentialSum C = nodePotentialSum C' ↔ SharpSAT C = SharpSAT C'`. Same exact integer equality currency, uniform CNF domain, zero slack, no oracle/approximation; proved `→ EQMemP48` via `fingerprint101_imp_eqMemP48` (trio-only receipt), and **does not reduce** to any named atom: `EQMemP48` gives only a pairwise equality decider, while `SharpPSubsetFP40` is sufficient but not necessary for a canonical conserved non-monotone injective invariant. Missing kernel obligation: `KirchhoffConductanceInvariant101_unpaid_reverse : EQMemP48 → ∃ k, KirchhoffConductanceInvariant101 k` (never inhabited). `faces_touched = hPP` (conditional).

## CROSS-COMPARISON (single-face finds → opposite-face shortlist)

Four-world shadow profile (per room convention): **W1** Beigel 1994 (`hAbs` and `hPP` both true ⇒ `P encCNF ≠ NP encCNF` via `p_vs_NP_conditional45`); **W2** PSPACE world (falsifies `hAbs`); **W3** folklore oracle `P^A = NP^A, PP^A ≠ P^A` (falsifies `hPP`); **W4** Green/Rothe fourth world (both faces fail / oracle-separated). None is claimed inside `closure(Γ101B04)`.

| Face pool | Shared mechanism & constraint signature | Compatible shadow worlds | Exact additional ingredient the opposite face would need |
|---|---|---|---|
| `hAbs` (1): `HammingBallVolumeCount101` (`SharpPSubsetFP40`; `hAbs` refutes at every `k`) | Exact additive integer count recovery from disjoint finite Hamming balls; `C1,C2,C3,C4,C14,C58.2`; core `exists_cnfOfCount49` + `exactCertShape_iff_sharpPSubsetFP40` | W2, W3, W4; excludes W1 if an `hPP` inhabitant is also present (Lemma 17.7 would contradict `hAbs`) | To reach `hPP` from `SharpPSubsetFP40`, one needs `PEqNP40` or an independent `PP = P` collapse; `#P = FP` does **not** yield `hPP` in this interface. Shortlist counterpart in the opposite (`hPP`) pool: `HIndexRankFixedPoint101` — same exact integer rank/threshold arithmetic (`C1,C3,C14`), but only an integral threshold decider instead of count recovery; also b02's `SpaceTimePrismPathCount101` (`hAbs`) vs `BranchAndCutRouting101` (`hPP`). |
| `hPP` (2): `HIndexRankFixedPoint101` → `PPEqP43`; `KirchhoffConductanceInvariant101` → `EQMemP48` | Exact monotone rank threshold / canonical conserved scalar; `C1,C2,C3,C4,C7,C9,C14`; core `tieCert_of_threshold_decider` + `halfCertShape_iff_PPEqP43` | W1, W3 (W2 incompatible with the `PPEqP43` reduction via Lemma 17.7 ⇒ ¬`hAbs`; W3 compatible with the `EQMemP48` invariant) | Opposite (`hAbs`) face shares `C4` uniform CNF and `C14` code-level transform; the missing ingredient for `HIndexRankFixedPoint101` to become an `hAbs` find is only `lemma17_7_pp_eq_p_iff_sharpP_eq_FP45` (it already conditionally refutes `hAbs`). For `KirchhoffConductanceInvariant101`, the missing ingredient is a *monotone count-recovery* obligation rather than scalar equality; under `thresholdComparisonEQ49` it would yield `PPEqP43` ⇒ `hPP` via `exactEqualityDecider_imp_PPEqP43`. |
| `neither` (47 own-currency trivialities) | Exact rational/list finite closed forms, empirical/qualitative/heuristic currencies; signatures derived from each `blocking_term` in the JSON | All four worlds (no kernel content) | To enter either face, each needs an explicit `C14 CodeLevelNonBlackBox` transform to `SharpSAT` — the exact failing term recorded per row in `papers/kernel_sweep_101_b04_b05.json`. |

## Escape circumstances and ledger

Every candidate's `escape_circumstance` is recorded in `papers/kernel_sweep_101_b04_b05.json`: the 47 own-currency trivialities escape needing `hAbs`/`hPP` because their exact finite/rational closed forms are inhabited with no CNF/`SharpSAT` term; `HammingBallVolumeCount101` escapes `hPP` because count recovery yields no half-threshold `TieCert`; `HIndexRankFixedPoint101` escapes `hAbs` because a rank threshold decider yields no count-recovery witness; `KirchhoffConductanceInvariant101` escapes both a proved `hAbs` and a proved `hPP` implication because `EQMemP48` is strictly between count recovery and threshold comparison.

`ClosureGamma101B04`, `closureGamma101B04`, all 14 shared kernel helpers, all 50 field-native candidate definitions, and all 53 audited verdict/closure theorems are kernel-receipted (`EXIT=0`, trio-only / axiom-free, 0 `sorryAx`). `REACHABILITY(hAbs, hPP)` = 0; `CROSSES` = 0; `refusal_runtime_budget_103_b04` NOT booked; no unconditional P=NP or P≠NP claim.
