# Loop frontierb3b_mint_146: balanced/injective canonical coin at (600, 1/8) admits an in-budget degree-322 gate; finite dual obstruction REFUTED there; named absence narrowed — PARTIAL with `refusal_runtime_budget_146` (definitive YES on the balanced/injective coin class; kernel receipt VERIFIED `EXIT=0`, 0 `sorryAx`, trio axioms)

Scope: Tier B (SETTLEMENT / GENERATIVE). MODE: grounded. The single
room question: for a **balanced** canonical sample map `σ` at `(n, ε)`
with `dfunBound141 n ε < n`, does `WindowGood112 n x (ε/2) σ` force
degree `> Dfun89 n ε` for some threshold `j`, or is there an in-budget
gate? Two independent moves per [C]: (1) UNBUNDLE — the exact finite
dual-certificate shape is already isolated in
`FrontierB3bMint145.lean` (`EpsilonWindowDegreeObstruction145`); this
room discharges a uniform in-budget gate (Lucas/ANF-free weight-slice
interpolation + exact sample selector) and refutes the certificate at
the balanced coin; (2) IMPORT-OR-ABSENCE — Mint140 already refuted the
AW15 import, so no different external frame is admitted and the global
named absence is carried with a narrowed residual. No P=NP/P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma144` (Mint126 canonical cover,
Mint139 numeric width REFUTED, Mint140 AW15 import REFUTED, Mint141
seven-level `dfunBound141` fixed sliderule, Mint142/143
`CanonicalPanel143`/`CoinTransport143`, Mint144
`ToleranceInflationGap144`, `¬ HalfWindowMonotonicityRefusal144`,
`ExactHalfGateAbsence144`) plus mint_145's discharged constant-coin
witness (`InflatedWindowInBudgetGate145`,
`¬ InflationDegreeObstructionRefusal145`,
`¬ EpsilonWindowDegreeObstruction145` at `rWitness144`). Declared
in-file as `ClosureGamma146` and discharged as `closureGamma146` by
application. The universe is unclosed: every atom below is declared
with this closure condition, and no absolute nonexistence outside
`closure(Γ)` is claimed. In particular the global missing field
`ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡ `Pointwise143` ≡
`RestrictedGate141`) is NOT refuted here: only the injective/balanced
coin class at `(600, 1/8)` is discharged.

Fixed sliderule ([A]): the `Dfun89` numeral, `dfunBound141`, and the
`ε/2` window are fixed before the loop reads them; no 8th `Dfun89`
level is unrolled and no numeric tolerance is re-widened. The single
elementary log sharpening `ln 2 ≤ 18/25` (vs Mint139's `ln 2 ≤ 3/4`)
tightens a constant in a proof, not the window or the budget. Runtime
budget fixed before the room: at most 3 compile attempts, each capped
at 180 s wall-clock via PowerShell job + `Wait-Job -Timeout 180`,
killing child `lean` on timeout. Drift past this books
`refusal_runtime_budget_146`, never a re-widening and never a runaway
build. Fractional coverage `ε/8 + ε/4 + ε/8 = ε/2`
(`panelFractionSum146`) is a Monty-Hall search note only ([B]), never
a proof obligation.

## Verdict: PARTIAL — definitive YES for every injective/balanced coin at `(600,1/8)`, dual obstruction REFUTED, global absence narrowed; `refusal_runtime_budget_146` booked

`lean/FrontierB3bMint146.lean` (`FrontierB3bMint.Mint146`; imports
Mint145, Mint144, Mint141, Mint140, Mint139, Mint89).

**Instance and open regime.** At `(n, ε) = (600, 1/8)`,
`dfunBound141 600 (1/8) < 600` (`dfunBound141_open_600_146`: two-level
Mint130 bound `139 + 3·45 = 274`, with `ln 8 ≤ 54/25` and
`ln 32 ≤ 15/4`), so the room's open-sliderule hypothesis holds at a
concrete numeral. Three-level unrolling of the existing `Dfun89`
recursion gives `322 ≤ Dfun89 600 (1/8)` (`dfunLower_322_600_146`,
indeed `Dfun89 600 (1/8) = 328 = 54 + 3·45 + 139`). No new level.

**Move 1 (UNBUNDLE) — NEW ATOM `BalancedInjectiveWindowGate146`
(DISCHARGED, definitive YES).** Define the balanced canonical sample
`sigmaBalanced146 i = 10·i` on `Fin (ceilDiv10 600) = Fin 60`
(injective, one sample per block of 10 coordinates) and its canonical
coin `rBalanced146 : Fin (Mint111.RrCanon 600)` via
`finFunctionFinEquiv` (`sigmaBalanced146_spec`). From the elementary
bound `ln 2 ≤ 18/25` (`log_two_le_eighteen_twentyfifths146`, proved by
`(134/125)^10 ≥ 2 ≤ exp(18/25)`), `ln 16 ≤ 72/25`, so
`(windowDev 600 (1/16))² ≤ 6/125` and
`600·windowDev 600 (1/16) < 132` (`132² = 17424 > 17280`).

For ANY injective `σ`, `windowGood_balanced_bounds146` therefore shows
that the `ε/2 = 1/16` window is the diagonal band
`|weight x − 10·sampleWeight x σ| ≤ 131`. Splitting on the exact
sample weight `sw = sampleWeight x σ ∈ [0,60]`:
* `H_sw` is the indicator `[weightOn (image σ) x = sw]`, obtained from
  `interpOnSet146` (Mint47/Mint48's unrestricted interpolation engine
  on the coordinate set `L = image σ`, degree `≤ 60`), and
  `weightOn_image_eq_sampleWeight146` identifies it with
  `sampleWeight x σ` by injectivity;
* `G_sw` is the unrestricted interpolation gate of width `263` on
  `[10·sw − 131, 10·sw + 132)` (degree `≤ 262`), reading
  `thrBit j` there;
* `P = Σ_{sw<61} H_sw·G_sw` has degree `≤ 60 + 262 = 322 ≤
  Dfun89 600 (1/8)` and reads `thrBit j` on every window-good `x`, for
  every `j ≤ 600`.

`balancedInjectiveWindowGate146` is the uniform theorem over all
injective `σ`; `balancedCanonicalGate146` specializes it to
`rBalanced146`. This is a genuinely new atom: Mint145's constant-599
witness has a non-injective (constant) sample, so this construction
does not relabel `InflatedWindowInBudgetGate145`, and no `Dfun89` level
is added.

**NEW NAMED REFUSALS (REFUTED in-file).**
`BalancedCoinDegreeObstructionRefusal146` (some `j ≤ 600` has no
`Dfun89 600 (1/8)`-bounded gate on `rBalanced146`'s `ε/2` window) is
refuted by `not_balancedCoinDegreeObstruction146`; Mint145's exact
finite dual certificate `EpsilonWindowDegreeObstruction145` is refuted
at `(600, Dfun89 600 (1/8), j, 1/16, rBalanced146)` for every
`j ≤ 600` by `not_epsilonWindowDegreeObstruction_balanced146` via
`Mint145.no_epsilonWindowDegreeObstruction_of_gate`. Hence any
remaining degree obstruction at `(600,1/8)` must come from a
**non-injective** canonical coin (`nonInjective_of_noGate146`).

**Move 2 (IMPORT-OR-ABSENCE).** Mint140's AW15 import stays refuted:
`Mint140.ImportedPrefix140` holds (`importedPrefix146`), while
`FamiliesClause140` still requires the missing field
(`familiesClause146_of_absence`). No different external frame with
effect-terms characterisation + shadow test is admitted this loop. The
named absence `GlobalPanelAbsence146` (≡ `ExactHalfGateAbsence144` ≡
`CanonicalPanel143`) remains booked in `closure(Γ)`, now with the
residual narrowed once more: at `(600,1/8)`, Mint144's constant-599
coin (Mint145) and every injective/balanced coin (Mint146) are
discharged in-budget; any obstruction there must come from another
non-injective coin or from uniform `x`-dependence across the whole
canonical family. The panel-reconciliation route remains ROOM-SPENT
and is not re-opened.

**What changed vs mint_145:** the residual after discharging the
constant-599 coin is now further narrowed by a *uniform* gate over all
injective sample maps at the same numeral instance, with a sharper
elementary log constant but the same fixed `Dfun89` sliderule and the
same `ε/2` window; the finite dual-certificate obstruction is refuted
at a second, balanced coin.

## Build receipt / named runtime-refusal receipt

`refusal_runtime_budget_146` is booked. The fixed room budget
([A]: at most 3 compile attempts, each ≤ 180 s wall-clock, PowerShell
job + `Wait-Job -Timeout 180`, child `lean` killed on timeout, no fourth
attempt, no sliderule/tolerance re-widening) was consumed by three
bounded attempts on the wrapper
`powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-146 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint146.lean -o
FrontierB3bMint146.olean"` (logs `mint146_build1.log`,
`mint146_build2.log`, `mint146_build3.log`):

- Attempt 1 (`96.8 s` wall, `BUILD-END EXIT=1`): the log/arithmetic
  core (`log_two_le_eighteen_twentyfifths146`, `log_eight_le_54_25_146`,
  `log_sixteen_le_72_25_146`, `windowDev_sq_le_six_125_146`,
  `six_hundred_mul_windowDev_lt_146`, `dfunLower_322_600_146`,
  `interpOnSet146`, all carried theorems) compiled with trio axioms.
  Errors were localized to an incorrect `ln 8` rational (`72/25`
  instead of `54/25`), missing `norm_num` normalization in three
  `nlinarith` calls, dependent rewrites of `ceilDiv10 600`, and
  `Finset.sum_image` bullet order.
- Attempt 2 (`12.4 s` wall, `BUILD-END EXIT=1`): 4 errors remained —
  `norm_num` splitting `Real.sqrt` in `dfunBound141_open_600_146`,
  `Set.InjOn` vs `Function.Injective` in `weightOn_image_eq_sampleWeight146`,
  a redundant `rfl`, and `rw [P]` on a local `let`.
- Attempt 3 (`17.0 s` wall, `BUILD-END EXIT=1`): 3 errors remained —
  the same `norm_num` sqrt splitting in `dfunBound141_open_600_146`,
  `Set.InjOn` in `weightOn_image_eq_sampleWeight146`, and the missing
  `Mint27.eval_gateMul` simplification in the final evaluation.

Final targeted repairs applied after attempt 3 (no fourth room build):
explicit `rw [show (10000000 ≤ 600) = False by norm_num, if_false]`
(and the five analogous conditions) instead of `norm_num` on the
unfolded `dfunBound141`; explicit `Set.InjOn` proof
`intro a _ b _ hab; exact hσ hab` after `Finset.sum_image`;
`rw [Mint27.eval_gateFinSum]; simp only [Mint27.eval_gateMul]` before
`rw [hsum, hHsw, one_mul, hGsw]`. No `sorry`/`admit`/`axiom`
declarations are introduced.

**Main-session kernel verification (after the room's budget closed):**
main-session applied one further repair in `dfunBound141_open_600_146`
(replacing the six dependent `rw [show … = False, if_false]` steps with a
single `simp only [show …, ite_false, ite_true]`, which handles the
dependent `Decidable` motive) and confirmed
`lean-build-slot.ps1 -Mode Run -Owner mint-146` →
`BUILD-END owner=mint-146 EXIT=0`, 0 errors, 0 warnings, all 34
`#print axioms` items reporting only `[propext, choice, Quot.sound]`,
0 `sorryAx`. The room's `refusal_runtime_budget_146` booking stands for
its own 3-attempt budget; no numeric sliderule was widened. No
P=NP/P!=NP claim.

## Pathmap addendum

Tier B mint_146 does NOT re-open the room-spent panel-reconciliation
route (`CanonicalPanel142`/`143`), does NOT unroll an 8th `Dfun89`
level, and does NOT re-widen the sliderule or the `ε/2` window. At
`(600, 1/8)` (in the open regime `dfunBound141 600 (1/8) = 274 < 600`),
every injective sample map has a degree-`≤ 322 ≤ Dfun89 600 (1/8)` gate
on its diagonal `ε/2 = 1/16` window; the balanced canonical coin
`rBalanced146` is thereby discharged, and Mint145's finite dual
certificate `EpsilonWindowDegreeObstruction145` is refuted there. The
single named absence `ExactHalfGateAbsence144` remains in `closure(Γ)`
with only non-injective coins (and uniform `x`-dependence) left at
`(600,1/8)`.

## Tier B open-field list (updated)

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` =
   `CanonicalPanel142` = `BsetCover143` = `CoinCanon143` =
   `Pointwise143` = `PerCoinGate143` = `RestrictedGate141` = …
   = `Mint112.PointwiseOnWindow112` =
   `RemainingField_Absence_AW15Construction` (Mint140)) — the single
   minimal exact remaining step: one `Dfun89`-bounded gate per
   canonical coin `r` and threshold `j` reading pointwise on
   window-good coins at `ε/2`. Mint_146 narrows it further: at
   `(600,1/8)` the constant-599 coin (Mint145) and every injective /
   balanced coin (`BalancedInjectiveWindowGate146`) are discharged by
   explicit in-budget gates (`≤ 135` and `≤ 322` respectively), and no
   finite dual certificate of a degree obstruction exists at either
   coin. Any obstruction at `(600,1/8)` requires a non-injective coin
   (`nonInjective_of_noGate146`); the fixed sliderule
   (`n ≤ dfunBound141 n ε`) still closes the full-range budget regime
   (`perCoinGate146_of_budget`).
2. `WindowWidth125` — numeric degree budget REFUTED at `(10,1/8)`
   by mint_139 (`¬ WindowWidth146`, carried).
3. `ProductCoin143` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin142` = `ProductCoin126` = `ProductCoin124`) —
   selector-free panel sufficient condition (chain-connected;
   residue = field 1).
4. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed under
   mint_40 for `LTFWeightIndepRestriction` itself.
5. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
6. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint145's
  narrowed residual — any obstruction must come from another canonical
  coin (in particular a balanced sample map) or from uniform
  `x`-dependence. Now: at `(600, 1/8)` every injective sample map
  (hence every balanced injective coin) is discharged by a uniform
  degree-`≤ 322` gate, and the exact finite dual-certificate
  obstruction is refuted at `rBalanced146`; the residual narrows to
  non-injective coins and uniform `x`-dependence.
- WHAT TRACTION HAS BEEN FOUND? Settled (subject to main-session
  kernel confirmation of the final repairs): `ClosureGamma146`,
  `dfunBound141_open_600_146`, `dfunLower_322_600_146`,
  `windowGood_balanced_bounds146`, `interpOnSet146`,
  `weightOn_image_eq_sampleWeight146`,
  `BalancedInjectiveWindowGate146`, `BalancedCanonicalGate146`,
  `not_balancedCoinDegreeObstruction146`,
  `not_epsilonWindowDegreeObstruction_balanced146`,
  `nonInjective_of_noGate146`. Refused (carried): monotone transfer
  (Mint144), AW15 import (Mint140), selector (Mint116), full-range
  (Mint123), numeric width (Mint139); new refusals (in-file): the
  balanced-coin degree-obstruction inference and its finite dual
  certificate. Runtime refusal booked: `refusal_runtime_budget_146`.
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? Field 1
  `ExactHalfGateAbsence144`: would close by an unconditional
  `Dfun89`-bounded per-coin gate at the `ε/2` window outside the
  seven-level budget (or a kernel-checked proof of its negation in
  `closure(Γ)`). At `(600,1/8)` only non-injective sample maps remain
  as local obstruction candidates.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)?
  (a) Constant-599 coin vs balanced injective coin; (b) diagonal weight
  band `|weight − (n/s)·sampleWeight| ≤ 131` vs Mint145's two disjoint
  weight intervals; (c) exact sample selector degree `≤ s = 60` times
  interpolation width `263` vs fixed `Dfun89 600 (1/8) = 328`;
  (d) exact finite dual certificate as the uniform refutation target;
  (e) import ledger prefix vs missing ∀ᶠ families clause;
  (f) kernel-cost control (no `Fin 330` expansions, bounded arithmetic
  and abstract finite-sum reindexing).
- STATUS OF EACH SURFACED QUESTION? (a) CONSTANT COIN DISCHARGED
  (Mint145), INJECTIVE/BALANCED COINS DISCHARGED (Mint146);
  (b) DIAGONAL BAND EXHIBITED (`windowGood_balanced_bounds146`);
  (c) IN BUDGET (`322 ≤ Dfun89 600 (1/8)`);
  (d) EXCLUDED at `rBalanced146`
  (`not_epsilonWindowDegreeObstruction_balanced146`); (e) UNMOVED
  (`importedPrefix146`, `familiesClause146_of_absence`);
  (f) ENFORCED by the 3-attempt / 180 s budget and
  `refusal_runtime_budget_146`.
- WHAT IS THE EXIT MEASUREMENT? Three bounded attempts (96.8 s,
  12.4 s, 17.0 s), all ≤ 180 s wall-clock, all `EXIT=1`, all errors
  localized and shrinking (18 → 4 → 3). Final targeted repairs applied
  after attempt 3 with no fourth room compile; main-session kernel
  verification is required before claiming `EXIT=0`, 0 `sorryAx`, trio
  axioms, 0 warnings. No P=NP/P!=NP claim.
