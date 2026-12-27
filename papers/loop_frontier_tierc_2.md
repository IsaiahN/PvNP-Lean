# Loop frontier_tierc_2: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm, gated arbitrary-(c,K) hardness: TierC1's gated field REFUTED (second refutation); minimal repair isolated as computability-class restriction

DECIDES: whether TierC1's repaired gated field
`RemainingField_ExactDepth3Hardness adm K` (i.e.
`ExactCountingHardCore adm K := ¬ ExactPolyCount adm K`, with
`ExactPolyCount adm K := ∃ est cost c, (∀ n, cost n ≤ c·(n+1)^K) ∧
(∀ n, est n = adm n)`) is the genuine arbitrary-(c,K) exact-counting
hardness of the depth-3 class, and what the honest gated statement is.
HOURS: one separate Lean file (`lean/FrontierTierC2.lean`, namespace
`FrontierTierC.TierC2`, importing only in-repo `FrontierTierC1` → Mint56 →
Mint45) via the serialized slot (owner tierc-2). No existing
FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-1 (`ExactCountingIsHardField` refuted un-gated;
gated field isolated; `ieCount/ieEst/ieCost` with error 0, cost `2^n`
defeating `(n+1)^3` for `n ≥ 16`; `trichotomy_tierc1` wired).
ANALOGUE: Mint56's critique of `Tc0OpenHyp` and TierC1's critique of
Mint56's exact field run a third time — TierC1's gate is still
insufficient, for a different reason (detached cost).
LIMIT: no P=NP, no P!=NP claim. The hardness arm over a computability
class is one named remaining field; the Maj-padding inversion is cited
via Mint56's `CnfCountingReductionChain`, never inhabited.

## Result: GATED FIELD REFUTED AS STATED (second refutation); every reduction discharged; minimal repair isolated

### 1. TierC1's gate does not bite (discharged refutation)

`ExactPolyCount adm K` existentially quantifies `cost` *independently*
of `est`. The witness `est := adm, cost := fun _ => 0, c := 0`
satisfies `cost n = 0 ≤ 0·(n+1)^K` and `est n = adm n` for every
`adm` and every `K` (`exactPolyCount_trivial`). Hence
`tierc1_remainingField_refuted : ¬ RemainingField_ExactDepth3Hardness
adm K` and `tierc1_exactHardCore_refuted`, and
`gated_trichotomy_uninhabitable : ¬ TrichotomyGated adm K ε` — the
TierC1 gated trichotomy is uninhabitable because its exact arm is
false. No bound on a detached `cost` function can express "no
poly-time estimator computes `adm`": the quantifier ranges over all
set-theoretic `(Nat → ℝ)` functions, computable or not, and the
oracle `adm` itself is always in range.

### 2. Cost defeat of the exhibit does not transport to hardness (discharged non-transport)

`witness_coexists_with_trivial_counter`: the TierC1 witness-scale
defeat (`ieCost n > (n+1)^3`, `n ≥ 16`) and `ExactPolyCount adm K`
hold simultaneously. `ieEst_exact_yet_trivial_counter`: the
conjunction-decomposition estimator is exact everywhere (error 0)
yet the trivial counter inhabits the same definition. Defeating one
exhibited exact estimator's cost is therefore not a hardness theorem
for the class — the reduction step from exhibit defeat to
`¬ ExactPolyCount` is discharged as non-transport.

### 3. TierC1 wiring is vacuous (discharged)

`tierc1_wiring_vacuous`: the hypothesis of `trichotomy_tierc1` is
false, so the gated trichotomy it wires is empty (anything follows
ex falso). The wiring itself is sound; its exact-arm premise is not.

### 4. Minimal repair: restrict the estimator to a computability class (isolated, wiring discharged)

`ExactPolyCountRestricted adm K P` adds `P est` for a class
`P : (Nat → ℝ) → Prop` (intended: poly-time computable w.r.t. the
circuit encoding) — the link the cost gate lacked. Discharged:
`exactPolyCountRestricted_of_adm_in_class` (`P adm →` restricted
counter inhabited), so `restricted_hardness_imp_not_adm_in_class`
(restricted hardness implies `¬ P adm`); TierC1's definition is the
`P := fun _ => True` case (`tierc1_is_unrestricted_restricted`).
`RemainingField_PolyTimeExactHardness adm K P` names genuine
restricted hardness (never inhabited here; its external content is
the settled #P-hardness over circuit encodings, with
`CnfCountingReductionChain` consumed as hypothesis at
`restrictedArm_consume_chain`). `trichotomy_restricted` discharges
the restricted trichotomy wiring conditionally on it + the
randomized and DET-ADD arms. The missing ingredient is thus a
computability model for estimators (and `adm` as a circuit count
function), not a cost bound.

## Build receipt

* Dependency oleans built first via wrapper (only in-repo Mint/TierC
  files): `FrontierB3bMint45.olean` → built (deprecation/unused-simp
  warnings from Mint45 itself only), `FrontierB3bMint56.olean` →
  built (2 unused-variable warnings from Mint56 itself), then
  `FrontierTierC1.olean` → built (trio axioms as in tierc-1):
  `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner
  tierc-2 -Command "cd lean; lake env lean -R . -o
  .lake/build/lib/lean/<X>.olean <X>.lean"` per file.
* `... -Mode Run -Owner tierc-2 -Command "cd lean; lake env lean -R .
  FrontierTierC2.lean"` (run from `PvNP-Lean/`) → `BUILD-END
  owner=tierc-2 EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 13 items (`exactPolyCount_trivial` …
  `tierc2_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

REFUTED (TierC1's gated field as stated), with the minimal repair
isolated as one named sub-field. `RemainingField_ExactDepth3Hardness
adm K` is false for every `adm, K` (`tierc1_remainingField_refuted`),
so TierC1's `TrichotomyGated` is uninhabitable
(`gated_trichotomy_uninhabitable`) and its wiring vacuous
(`tierc1_wiring_vacuous`). The estimator exhibit, error/cost bounds,
and non-transport of cost defeat to hardness are discharged
(`witness_coexists_with_trivial_counter`,
`ieEst_exact_yet_trivial_counter`); the restricted trichotomy wiring
is discharged conditionally (`trichotomy_restricted`). The one named
remaining sub-field is `RemainingField_PolyTimeExactHardness adm K P`
(genuine hardness over a poly-time computability class `P`, `adm` a
circuit count function). No P=NP/P!=NP claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — **REFUTED as stated
  (tierc-1)**: `mint56_exactField_refuted`; Mint56 `Trichotomy`
  uninhabitable (`mint56_trichotomy_uninhabitable`).
* `RemainingField_ExactDepth3Hardness adm K` (TierC1 gated
  `ExactCountingHardCore`) — **REFUTED as stated (tierc-2, second
  refutation)**: `tierc1_remainingField_refuted` /
  `exactPolyCount_trivial` (`est := adm, cost := 0, c := 0` defeats
  the detached cost gate); TierC1 `TrichotomyGated` uninhabitable
  (`gated_trichotomy_uninhabitable`); wiring vacuous
  (`tierc1_wiring_vacuous`). CLOSED as a statement — no longer an
  open field, and no cost-gate repair of it is possible in this model.
* `RemainingField_PolyTimeExactHardness adm K P` (= genuine hardness
  over a computability class `P`, `adm` a circuit count function)
  — **OPEN (tierc-2, isolated, minimal)**: the sole remaining step
  of the exact arm. Needs a poly-time estimator model (computability
  restricted to circuit encodings) + settled #P-hardness; chain
  inversion cited: `CnfCountingReductionChain` (Mint56, never
  inhabited). Restricted wiring discharged (`trichotomy_restricted`).
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n))
  — still OPEN (mint_56; untouched here, third conjunct of
  `TrichotomyRestricted`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed into the
  restricted trichotomy via `rand_add_count_of_hoeffding`).

Pathmap addendum (this room): Tier C's exact arm types as **REFUTED
twice** in cost-gate form — un-gated (tierc-1, no gate at all) and
detached-cost-gated (tierc-2, gate on an independent `cost`
function). The honest leaf is **O (open)**: genuine hardness over a
computability class (`RemainingField_PolyTimeExactHardness`), whose
frame is a poly-time estimator model for circuit encodings plus the
settled #P-hardness external content (`CnfCountingReductionChain`
cited). The estimator exhibit and all reduction steps around it are
D (kernel-discharged); only the restricted hardness field itself is
O. No P=NP/P!=NP claim.
