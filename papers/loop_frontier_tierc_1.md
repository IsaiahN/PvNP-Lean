# Loop frontier_tierc_1: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm: Mint56's `ExactCountingIsHardField` refuted as stated (un-gated), repaired gated field isolated, inclusion-exclusion/conjunction-decomposition estimator + error/cost bounds discharged, gated trichotomy wired

DECIDES: whether Mint56's `ExactCountingIsHardField adm` — the exact
arm of the `DetAddOpen` trichotomy (`Trichotomy = ExactCountingIsHardField
∧ RAND_ADD_COUNT ε ∧ DET_ADD_COUNT adm K`) — can stand as the exact-
counting hardness statement, and what the honest exact arm (with its
inclusion-exclusion / `CnfCountingReductionChain` counter instance)
is, as kernel-checked Lean.
HOURS: one separate Lean file (`lean/FrontierTierC1.lean`, namespace
`FrontierTierC.TierC1`, importing only in-repo `FrontierB3bMint56` →
`FrontierB3bMint45` — no cslib-frontier imports) via the serialized slot
(owner tierc-1).
PRIOR CASE: mint_56 (`Tc0OpenHyp` replaced by `DetAddOpen`;
`CnfCountingReductionChain` + `ExactCountingIsHardField` named in the
EXACT arm; RANDOMIZED arm discharged modulo cited
`HoeffdingBoundedIndependent`), mint_45 (`capp_approx_depth3_of_polyBond`,
`cube_lt_two_pow`, `singletonCert_not_polyBond`).
ANALOGUE: the same critique Mint56 ran on `Tc0OpenHyp` (inhabitable
trivially) runs again on Mint56's exact field (false when consumed).
LIMIT: no P=NP, no P!=NP claim. The gated arbitrary-(c,K) hardness is
one named remaining field; the Maj-padding inversion is cited via
Mint56's `CnfCountingReductionChain`, never inhabited.

## Result: EXACT ARM REPAIRED (un-gated field refuted; gated field isolated; estimator/cost instance + trichotomy wiring discharged)

### 1. Mint56's `ExactCountingIsHardField` is false as stated (discharged refutation)

Mint56's field is `∀ est, (∃ K, ∃ _ : True, ∀ n, est n = adm n) → False`
— no cost gate. The witness `est := adm, K := 0` satisfies the antecedent
for every `adm`, so the field is false for every `adm`:
`mint56_exactField_refuted : ¬ ExactCountingIsHardField adm`. Corollary
`mint56_trichotomy_uninhabitable`: the un-gated Mint56 `Trichotomy` is
uninhabitable because its exact arm is false. The exact arm as Mint56
wrote it is ill-posed, parallel to `Tc0OpenHyp` in Mint56's own critique.

### 2. The estimator/cost instance (discharged)

* `ieCount n C = bruteAccept C` — the conjunction-decomposition count
  (sum of per-point indicators over the cube = inclusion-exclusion
  over the cube); `ieEst n C = ieCount n C / 2^n` = `accProb n C`
  (`ieEst_eq_accProb`).
* ERROR: `ie_error_zero` — exact error 0, hence `≤ epsPoly K n`.
* COST: `ie_cost_eq` — `ieCost n = 2^n`; `ie_cost_defeats_poly3` —
  for `n ≥ 16` the exhibited cost defeats the poly bound `(n+1)^3`
  (Mint45 `cube_lt_two_pow`). Scope: (K=3, c=1, n≥16) witness scale;
  arbitrary (c,K) is the named field in §3.
* Extremal witnesses: `bruteAccept_allTrue` (`= 2^n`), `ieEst_allTrue`
  (`= 1`), `bruteAccept_allFalse` (`= 0`), `ieEst_allFalse` (`= 0`).

### 3. The repaired gated field (the one named remaining step)

`ExactPolyCount adm K` adds the missing gate (cost `≤ c·(n+1)^K`);
`ExactCountingHardCore adm K := ¬ ExactPolyCount adm K` is the honest
exact hardness; `RemainingField_ExactDepth3Hardness adm K` names it as
the **sole open step of the exact arm**. The estimator in §2 is exact
everywhere but its cost defeats the poly bound on the witness scale;
generalizing that defeat to arbitrary (c,K) is exactly the remaining
field. Maj-padding inversion: Mint56's `CnfCountingReductionChain`
reused as the cited chain (`exactArm_consume_chain` is its consumption
site); no instance claimed.

### 4. Trichotomy wiring (discharged)

`TrichotomyGated adm K ε := ExactCountingHardCore adm K ∧
RAND_ADD_COUNT ε ∧ DET_ADD_COUNT adm K`; `trichotomy_tierc1` discharges
the wiring from `(RemainingField_ExactDepth3Hardness, RAND_ADD_COUNT,
DET_ADD_COUNT)`; `randArm_of_hoeffding` imports the randomized arm from
Mint56 (`rand_add_count_of_hoeffding`, Monte Carlo + cited Hoeffding).
The DET-ADD conjunct stays the open `DetAddOpen` hypothesis.

## Build receipt

* Dependency oleans built first via wrapper (only in-repo Mint files):
  `... -Mode Run -Owner tierc-1 -Command "cd lean; lake env lean -R . -o
  .lake/build/lib/lean/FrontierB3bMint45.olean FrontierB3bMint45.lean"`
  → `BUILD-END EXIT=0` (deprecation/unused-simp warnings from Mint45
  itself only); then `FrontierB3bMint56.olean` → `BUILD-END EXIT=0`
  (2 unused-variable warnings from Mint56 itself).
* `... -Mode Run -Owner tierc-1 -Command "cd lean; lake env lean -R .
  FrontierTierC1.lean"` (run from `PvNP-Lean/`) → `BUILD-END owner=tierc-1
  EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 9 items (`ie_error_zero` …
  `exactArm_consume_chain`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

PARTIAL with named sub-field (Tier C exact arm):
`Mint56.ExactCountingIsHardField` is **REFUTED as stated**
(`mint56_exactField_refuted`; hence Mint56's un-gated `Trichotomy` is
uninhabitable, `mint56_trichotomy_uninhabitable`), and **repaired** as
the gated `ExactCountingHardCore`. Everything else in the exact arm is
discharged: the inclusion-exclusion/conjunction-decomposition estimator
and cost instance (`ieCount/ieEst/ieCost`, error 0, cost `2^n` defeating
`(n+1)^3` for `n ≥ 16`), extremal witnesses, and the gated trichotomy
wiring (`trichotomy_tierc1`). The one named remaining sub-field is
`RemainingField_ExactDepth3Hardness adm K` (gated arbitrary-(c,K)
hardness); Maj-padding inversion stays cited via
`CnfCountingReductionChain`. No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — **REFUTED as stated
  (tierc-1)**: `mint56_exactField_refuted`; Mint56 `Trichotomy`
  uninhabitable (`mint56_trichotomy_uninhabitable`).
* `RemainingField_ExactDepth3Hardness adm K` (= gated
  `ExactCountingHardCore`: no poly-cost deterministic counter computes
  `adm` exactly) — **OPEN (tierc-1, isolated)**: the sole remaining step
  of the exact arm. Witness-scale defeat (`ie_cost_defeats_poly3`,
  K=3/c=1/n≥16) discharged; arbitrary (c,K) open. Chain inversion cited:
  `CnfCountingReductionChain` (Mint56, never inhabited).
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n))
  — still OPEN (mint_56; untouched here, third conjunct of
  `TrichotomyGated`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed via
  `randArm_of_hoeffding` into the gated trichotomy).

Pathmap addendum (this room): Tier C's exact arm does not type as
**CITED/HARD** in Mint56's un-gated form — it types as **REFUTED
(as stated) / repaired-gated**: the field is false for every `adm`
because its antecedent is satisfied by the identity estimator, so the
hardness content must carry the cost gate. With the gate added, the
estimator exhibit (exact, cost `2^n`) and the trichotomy wiring are
kernel-checked, and the genuine open leaf is the single named gated
field `RemainingField_ExactDepth3Hardness` (arbitrary-(c,K) impossibility
of poly-cost exact counting for the depth-3 class), with Maj-padding
inversion cited through `CnfCountingReductionChain`. No P=NP/P!=NP claim.
