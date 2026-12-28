# Loop frontierb3b_mint_148: parametric `(n, ε)` parity-exact pullback gate under the explicit cost condition — CLOSED (conditional gate, kernel-verified `EXIT=0`, 0 `sorryAx`, trio axioms); PARTIAL overall with `ParametricCostAbsence148` booked

Scope: Tier B (SETTLEMENT / GENERATIVE). MODE: grounded. The single room
question: for `10 ≤ n`, `0 < ε < 1/4`, `dfunBound141 n ε < n`, under the
explicit cost condition `ceilDiv10 n + 2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε`,
does EVERY `σ : Fin (ceilDiv10 n) → Fin n` and EVERY `j ≤ n` admit a gate
of degree `≤ Dfun89 n ε` agreeing with `thrBit j` on the `ε/2` window —
by generalizing `pullback147` and Mint146's diagonal-band interpolation?
Two independent moves per [C]: (1) UNBUNDLE — the parametric gate plus its
exact cost inequality (the kernel-checked `n ≥ 14,151` frontier threshold at
`ε = 1/8` is NOT claimed: see named refusal below); (2) IMPORT-OR-ABSENCE —
Mint140 already refuted AW15 import, so no different external frame is
admitted and the global absence is booked for the uncovered ranges.
No P=NP/P!=NP claim.

## Before-room closure declaration ([D])

`closure(Γ)` = declared `ClosureGamma147` plus Mint147's all-coins gate at
`(600, 1/8)`, Mint140 AW15 import REFUTED, Mint139 numeric REFUTED,
Mint141 seven-level `dfunBound141` fixed sliderule. Declared in-file as
`ClosureGamma148` and discharged as `closureGamma148` by application. The
universe is unclosed: every atom below is declared with this closure
condition, and no absolute nonexistence outside `closure(Γ)` is claimed.
In particular `ExactHalfGateAbsence144` (= `CanonicalPanel143` ≡
`Pointwise143` ≡ `RestrictedGate141`) remains booked in `closure(Γ)` for
other `(n, ε)` instances.

Fixed sliderule ([A]): the `Dfun89` numeral, `dfunBound141`, and the `ε/2`
window are fixed before the room reads them; no 8th `Dfun89` level is
unrolled and no tolerance is re-widened. Runtime budget fixed before the
room: at most 3 compile attempts, each ≤ 180 s wall-clock via PowerShell job
+ `Wait-Job -Timeout 180`, killing child `lean` on timeout. Two attempts
were consumed (attempt 1: 4 small errors + 1 unused-variable warning;
attempt 2: `EXIT=0`); no runtime refusal is booked. Fractional coverage
`ε/8 + ε/4 + ε/8 = ε/2` (`panelFractionSum148`) is a Monty-Hall search note
only ([B]), never a proof obligation.

## Verdict: CLOSED for the conditional parametric gate; PARTIAL overall with `ParametricCostAbsence148` and carried `GlobalPanelAbsence148`

`lean/FrontierB3bMint148.lean` (`FrontierB3bMint.Mint148`; imports
Mint147, Mint146, Mint145, Mint144, Mint141, Mint140, Mint112, Mint89,
Mint78, Mint73, Mint65, Mint57, Mint48, Mint47, Mint27).

**Kernel status:** attempt 2 via the serialized wrapper
(`owner=mint-148`, `FrontierB3bMint148.olean`) returned `BUILD-END
owner=mint-148 EXIT=0`, 0 errors, 0 warnings, all 19 `#print axioms` items
reporting only `[propext, choice, Quot.sound]`, 0 `sorryAx`.

**Move 1 (UNBUNDLE) — NEW ATOM `ParametricWindowGate148` (DISCHARGED).**

* `sampleInterpCoeffs148 (s sw)` / `sampleInterpCoeffs148_spec`: Mint48's
  det-1 binomial interpolation coefficients for `[sw' = sw]` on
  `sw' ∈ [0, s+1)` at arbitrary sample count `s` (no `s = 60` literal).
* `sampleWeightSelector148 n σ sw`: Mint47's degree-`≤ s` window gate on
  the `s = ceilDiv10 n` DISTINCT sample slots pulled back along
  `(i, b) ↦ (σ i, b)` by `Mint147.pullback147` — already polymorphic in
  `(ι, κ)`, reused verbatim with exact `ZMod 2` fibre parity and no
  `2^(ceilDiv10 n)` Fintype enumeration. `deg_sampleWeightSelector148`
  (degree `≤ ceilDiv10 n`) and `eval_sampleWeightSelector148`
  (`[sampleWeight x σ = sw]` for ANY `σ`, injective or not) are discharged.
* `windowGood_band148` (DISCHARGED): let `s = ceilDiv10 n`,
  `d = windowDev n (ε/2)`, `B = ⌈n·d⌉`, `c_sw = (n : ℝ)·sw / (s : ℝ)`,
  `C_sw = ⌈c_sw⌉`, `k_sw = C_sw − B` (truncated subtraction). From
  `WindowGoodSigma146 n x (ε/2) σ` (i.e. `¬ SampleBad73 ∧ ¬ UpperBad112`),
  multiplying `w/n − d < sw/s` and `sw/s < w/n + d` by `n > 0` gives
  `w − B < c_sw < w + B`; with `c_sw ≤ C_sw < c_sw + 1`, a two-case
  split on `B ≤ C_sw` yields the uniform integer band
  `k_sw ≤ w < k_sw + (2B + 1)` for every window-good `x` of sample weight
  `sw`. No divisibility `10 ∣ n`, no `n/s = 10`, no injectivity of `σ`.
* `parametricWindowGate148`: `H_sw = sampleWeightSelector148 n σ sw`
  (degree `≤ s`), `G_sw` = `Mint146.interpOnSet146` unrestricted
  width-`(2B+1)` interpolation on `[k_sw, k_sw + 2B + 1)` (degree `≤ 2B`),
  `P = Σ_{sw<s+1} H_sw·G_sw` of degree `≤ s + 2B ≤ Dfun89 n ε` by the
  explicit cost condition. The `Finset.sum_eq_single` collapse at
  `sw = sampleWeight x σ` gives `P.eval (oneHotVec x) = thrBit j x`.
* Corollaries (DISCHARGED): `canonicalWindowGate148` (since
  `WindowGood112 n x (ε/2) r` is definitionally
  `WindowGoodSigma146 n x (ε/2) (σOfCanon n r)`),
  `not_epsilonWindowDegreeObstruction_instance148` (Mint145's exact finite
  dual certificate refuted at every canonical coin in the cost regime),
  `no_gate_obstruction_at_instance148`, and `mint148_verdict`.
* Consistency at the previously settled instance (DISCHARGED):
  `cost_condition_600_148` (`60 + 2·⌈600·windowDev 600 (1/16)⌉ ≤ 324 ≤ 328`
  from Mint146's `600·windowDev 600 (1/16) < 132`),
  `dfunLower_328_600_148` (three-level `Dfun89` unrolling with
  `45 ≤ ⌈√(60·(log 32+30))⌉`), and `instance_cost_600_148`.  This confirms
  the symbolic theorem specializes at `(600, 1/8)` without disturbing
  Mint147's sharper degree-`≤ 322` all-coins gate.
* NAMED REFUSAL ON FRONTIER ARITHMETIC (kernel-checked threshold NOT
  claimed): the Python sweep reports `ε = 1/8` fits `100 ≤ n ≤ 14150` and
  first fails at `n = 14151` (cruder kernel-proved bound first fails at
  `13,775`), with `65 ≤ n ≤ 99` uncovered.  A kernel proof of the universal
  inequality `∀ n ≥ 14151, s + 2⌈n·windowDev(n,1/16)⌉ > Dfun89 n (1/8)`
  requires a general upper bound on `Dfun89` beyond the fixed seven-level
  sliderule, which is deliberately not unrolled further ([A]).  We
  therefore book `refusal_frontier_threshold_148`: the frontier threshold
  is SEARCH ONLY ([B]) and is NOT a kernel-verified theorem of this mint.

**Move 2 (IMPORT-OR-ABSENCE).** Mint140's AW15 import stays REFUTED:
`Mint140.ImportedPrefix140` holds (`importedPrefix148`), while
`FamiliesClause140` still requires the missing field
(`familiesClause148_of_absence`). No different external frame with
effect-terms characterisation + shadow test is admitted this loop. We BOOK
`ParametricCostAbsence148` — the explicit cost condition is not proved
uniformly in `(n, ε)`, and outside it this construction gives no gate,
with NO claim of absolute nonexistence — and carry
`GlobalPanelAbsence148` (≡ `Mint147.GlobalPanelAbsence147` ≡
`ExactHalfGateAbsence144`) relative to `closure(Γ)` only, now narrowed to
the uncovered `(n, ε)` ranges (e.g. `ε = 1/8`, `n ≥ 14151` or
`65 ≤ n ≤ 99`, where search says the cost condition fails, and all other
`(n, ε)` where it is not verified). The panel-reconciliation route remains
ROOM-SPENT.

## Build receipt

Fixed wrapper:
`powershell -ExecutionPolicy Bypass -File
C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run
-Owner mint-148 -Command "cd lean; Set-Item env:LEAN_PATH .;
lake env lean -R . FrontierB3bMint148.lean -o
FrontierB3bMint148.olean"`, wrapped in a PowerShell job with
`Wait-Job -Timeout 180` and child-`lean` kill on timeout; logs
`mint148_build1.log`, `mint148_build2.log` (workdir
`C:\Users\Admin\Desktop\decode\PvNP-Lean`).

- Attempt 1 (`mint148_build1.log`): `BUILD-END owner=mint-148 EXIT=1`;
  4 errors (`⊢ 0 ≤ w` in the `C < B` case, `exact_mod_cast` mismatch
  `w < 2*B+1` vs `w < 0 + (2*B+1)`, and `instance_cost_600_148` used as a
  Prop in `mint148_verdict`) + 1 unused-variable warning (`hs`).
- Attempt 2 (`mint148_build2.log`): `BUILD-END owner=mint-148 EXIT=0`,
  0 errors, 0 warnings. All 19 `#print axioms` items report only
  `[propext, choice, Quot.sound]`, 0 `sorryAx`:
  `closureGamma148`, `sampleInterpCoeffs148_spec`,
  `deg_sampleWeightSelector148`, `eval_sampleWeightSelector148`,
  `windowGood_band148`, `parametricWindowGate148`,
  `canonicalWindowGate148`, `not_epsilonWindowDegreeObstruction_instance148`,
  `no_gate_obstruction_at_instance148`, `cost_condition_600_148`,
  `dfunLower_328_600_148`, `instance_cost_600_148`, `importedPrefix148`,
  `globalPanelAbsence148_iff`, `familiesClause148_of_absence`,
  `dfunLower148`, `panelFractionSum148`, `carriedRefutations148`,
  `mint148_verdict`.

Attempt budget 2/3 consumed; no runtime refusal booked. No `sorry`,
`admit`, or `axiom` introduced. No P=NP/P!=NP claim.

## Pathmap addendum

Tier B mint_148 does NOT re-open the room-spent panel-reconciliation route
(`CanonicalPanel142`/`143`), does NOT unroll an 8th `Dfun89` level, does NOT
re-litigate `(600, 1/8)` coins, and does NOT re-widen the sliderule or the
`ε/2` window. It generalizes `pullback147` (reused verbatim, already
polymorphic in its index types) and Mint146's diagonal-band interpolation
from `n = 600`, `ε = 1/8`, `n/s = 10` to symbolic `(n, ε)` with rational
band centre `⌈n·sw/s⌉`, proving `ParametricWindowGate148` under the explicit
cost condition `ceilDiv10 n + 2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε`.
Kernel receipt: `EXIT=0`, 0 `sorryAx`, trio axioms. The single named
absence `ExactHalfGateAbsence144` remains in `closure(Γ)` for the ranges
outside the cost condition; `ParametricCostAbsence148` is booked for the
cost condition itself. See also `papers/pathmap_addendum_mint_148.md`.

## Tier B open-field list (updated)

1. `ExactHalfGateAbsence144` (= `CanonicalPanel143` =
   `CanonicalPanel142` = `BsetCover143` = `CoinCanon143` =
   `Pointwise143` = `PerCoinGate143` = `RestrictedGate141` = …
   = `Mint112.PointwiseOnWindow112` =
   `RemainingField_Absence_AW15Construction` (Mint140)) — the single
   minimal exact remaining step: one `Dfun89`-bounded gate per canonical
   coin `r` and threshold `j` reading pointwise on window-good coins at
   `ε/2`. Kernel-verified `(600, 1/8)` instance is fully discharged
   (Mint145/146/147); mint_148 discharges every `(n, ε)` satisfying the
   explicit cost condition (`ParametricWindowGate148`). Remaining residue:
   `(n, ε)` outside the cost condition (search: `ε = 1/8`, `n ≥ 14151` or
   `65 ≤ n ≤ 99`) or uniform `x`-dependence across the canonical family.
   No finite dual certificate exists where the cost condition holds
   (`not_epsilonWindowDegreeObstruction_instance148`). The fixed sliderule
   (`n ≤ dfunBound141 n ε`) still closes the full-range budget regime
   (`Mint147.perCoinGate147_of_budget`).
2. `ParametricCostAbsence148` (NEW, BOOKED) — no uniform proof that
   `ceilDiv10 n + 2⌈n·windowDev(n, ε/2)⌉ ≤ Dfun89 n ε` holds throughout
   the open sliderule regime `dfunBound141 n ε < n`; the frontier threshold
   (`n = 14151` at `ε = 1/8`) is search-only
   (`refusal_frontier_threshold_148`). A new bond or a finite dual
   certificate is needed for the large-n regime.
3. `WindowWidth125` — numeric degree budget REFUTED at `(10,1/8)`
   by mint_139 (`¬ WindowWidth147`, carried).
4. `ProductCoin143` (= `Mint75.ProductCoin75 Dfun89` =
   `ProductCoin142` = `ProductCoin126` = `ProductCoin124`) —
   selector-free panel sufficient condition (chain-connected;
   residue = field 1).
5. `MissingLemma_SpectralLO_restriction` /
   `LocalLimitLO_restriction` — named; restriction side closed under
   mint_40 for `LTFWeightIndepRestriction` itself.
6. `CorrectedPointwise`/`ChargedPointwise` (universal-W0 /
   charged size) — mint_31.
7. `Tc0OpenHyp` — Tier C carried blocker (8-way wall).

## Between-loop aggregate diagnostics (canonical eight-step formula)

- WHERE DID YOU START, AND HOW FAR HAVE YOU COME? Start: Mint147's
  kernel-verified degree-`≤ 322` gate at `(600, 1/8)` for every sample
  map, with `GlobalPanelAbsence147` booked for other `(n, ε)`. Now: the
  construction is symbolic in `(n, ε)` and discharged under the explicit
  cost condition (`ParametricWindowGate148`, `EXIT=0`, trio axioms), with
  canonical-coin and finite-dual-corollary specializations.
- WHAT TRACTION HAS BEEN FOUND? Discharged (kernel-verified):
  `ClosureGamma148`, `sampleInterpCoeffs148_spec`,
  `deg_sampleWeightSelector148`, `eval_sampleWeightSelector148`,
  `windowGood_band148`, `parametricWindowGate148`,
  `canonicalWindowGate148`, `not_epsilonWindowDegreeObstruction_instance148`,
  `no_gate_obstruction_at_instance148`, `cost_condition_600_148`,
  `dfunLower_328_600_148`, `instance_cost_600_148`, `mint148_verdict`.
  Carried refutations: AW15 import (Mint140), monotone transfer
  (Mint144), selector (Mint116), full-range (Mint123), numeric width
  (Mint139). Booked: `ParametricCostAbsence148`,
  `refusal_frontier_threshold_148` (search-only frontier arithmetic).
- WHAT IS STILL OPEN, AND WHAT WOULD CLOSE IT? Field 1
  `ExactHalfGateAbsence144` restricted to `(n, ε)` outside the cost
  condition: would close by a new bond (tighter selector/interpolation
  degree than `s + 2B`) or a kernel-checked finite dual certificate at a
  concrete uncovered `(n, ε)` instance. Kernel-checking the search frontier
  `n ≥ 14151` would need a general `Dfun89` upper bound beyond the fixed
  seven-level sliderule.
- WHAT DID THE AGGREGATE SURFACED (unbundled, one per line)?
  (a) `pullback147`'s index-type polymorphism vs its `(600,1/8)`
  specialization; (b) rational band centre `n·sw/s` vs integer
  `10·sw` (`10 ∣ n`); (c) `Nat.ceil` vs `Nat.floor` band endpoints
  (ceil gives strict upper inclusion with width `2B+1`); (d) truncated
  subtraction `C − B` as a uniform clip-free band start; (e) unrestricted
  `interpOnSet146` (no `k + r ≤ n`) as the overshoot firewall for
  arbitrary `n, ε`; (f) `WindowGood112` vs `WindowGoodSigma146`
  definitional equivalence; (g) exact finite dual certificate as the
  uniform refutation target; (h) kernel-cost control (no
  `2^(ceilDiv10 n)` enumeration, no 8th `Dfun89` level).
- STATUS OF EACH SURFACED QUESTION? (a) REUSED VERBATIM at symbolic
  `(n, σ)`; (b) GENERALIZED via `k_sw = ⌈n·sw/s⌉ − B`; (c) RESOLVED with
  `Nat.ceil` + two-case `B ≤ C`; (d) DISCHARGED; (e) REUSED (Mint88/146);
  (f) CONFIRMED DEFINITIONALLY EQUAL; (g) PROVED ABSENT in the cost
  regime; (h) ENFORCED by the 3-attempt / 180 s budget (2 attempts used).
- WHAT IS THE EXIT MEASUREMENT? Two bounded attempts under the fixed
  wrapper (attempt 1 `EXIT=1`, 4 errors + 1 warning; attempt 2 `EXIT=0`,
  0 errors, 0 warnings, 19 trio-axiom `#print axioms` items, 0 `sorryAx`),
  no runtime refusal, no sliderule or tolerance widened, no P=NP/P!=NP
  claim. Verdict: CLOSED for the conditional parametric gate; PARTIAL
  overall with `ParametricCostAbsence148` and `GlobalPanelAbsence148`
  booked in `closure(Γ)`.
