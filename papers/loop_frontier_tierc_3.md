# Loop frontier_tierc_3: SETTLEMENT / FRONTIER-LINK — Tier C EXACT arm, cost tied to the estimator: PARTIAL with one named sub-field; detached-cost non-transport discharged (the tie bites)

DECIDES: whether the minimal remaining step of TierC2,
`RemainingField_PolyTimeExactHardness adm K P` (genuine hardness over a
poly-time computability class `P`, `adm` a circuit count function),
becomes dischargeable once the computability model ties the cost to the
estimator — and what the honest gated statement is.
HOURS: one separate Lean file (`lean/FrontierTierC3.lean`, namespace
`FrontierTierC.TierC3`, importing only in-repo `FrontierTierC2` →
TierC1 → Mint56 → Mint45) via the serialized slot (owner tierc-3). No
existing FrontierB3bMint*.lean file edited.
PRIOR CASE: tierc-2 (TierC1's detached-cost gated field refuted a second
time; restricted hardness over a class `P` isolated; restricted wiring
discharged). TierC2's model still quantifies `est` as an arbitrary
set-theoretic `(Nat → ℝ)` function with a detached `cost` function —
its own `exactPolyCountRestricted_of_adm_in_class` uses
`cost := fun _ => 0` even for admissible `est`, so the cost conjunct is
still doing no work.
ANALOGUE: Mint56's critique of `Tc0OpenHyp` and TierC1's/TierC2's
critiques of the exact field run a fourth time — TierC2's class
restriction is still insufficient while the cost stays detached.
LIMIT: no P=NP, no P!=NP claim. The genuine circuit-count hardness is
one named remaining sub-field; the Maj-padding inversion is cited via
Mint56's `CnfCountingReductionChain`, never inhabited.

## Result: PARTIAL (model + all reductions discharged; genuine circuit-count field named)

### 1. The tied-cost computability model (discharged)

`TiedCost := (Nat → ℝ) → Nat → Nat` (a cost *functional*),
`ExactPolyCountTied adm K tiedCost := ∃ est c, (∀ n, tiedCost est n ≤
c·(n+1)^K) ∧ (∀ n, est n = adm n)`, `TiedExactHardness` its negation,
and the derived poly-time class `PolyTimeClass tiedCost K` (estimators
whose tied cost is poly-bounded). No separate `cost` witness is ever
existentially quantified: the witness's cost is computed from the
witness. Reductions, all discharged: tied → detached
(`tied_imp_detached`), tied → TierC2-restricted (`tied_imp_restricted`),
tied hardness ⟺ TierC2 restricted hardness over the derived class
(`tied_hardness_iff_restricted`), hence tied hardness implies
`¬ PolyTimeClass tiedCost K adm`
(`tied_hardness_imp_not_adm_in_class`). TierC2's `P` is recovered with
cost semantics: `P := PolyTimeClass tiedCost K`. Chain consumption at
`tiedArm_consume_chain` (Mint56 `CnfCountingReductionChain` as
hypothesis). Domination lemma discharged:
`exists_pow_gt_mul : ∀ K c, ∃ n, c·(n+1)^K < 2^n` (Mathlib
`isLittleO_pow_const_const_pow_of_one_lt` at `n+1`).

### 2. The tie bites: detached-cost non-transport (discharged)

Toy model: `toyCost est n = ⌊est n⌋₊` (cost = output magnitude),
`admAll n = 2^n` (all-accept count; `admAll_eq_bruteAccept_allTrue` —
the TierC1 all-true witness count). The TierC2 trivial counter still
inhabits the detached definition for `admAll` (`toy_tied_nontransport`
first conjunct), but tied hardness holds for the same `admAll`: exactness
forces `est = admAll` pointwise (`funext`), so the tied cost is forced
to `2^n` — exactly `ieCost n` (`toyCost_admAll_eq_ieCost`) — defeating
every `c·(n+1)^K` by `exists_pow_gt_mul`. The conjunction "detached
count ∧ tied hardness" is inhabited (`toy_tied_nontransport`): detaching
the cost is precisely what made TierC1/TierC2's fields false; tying it
is what makes hardness expressible at all. (TierC2's cost-defeat
non-transport is the mirror image: defeating `ieEst`'s cost does not
imply detached hardness, because the detached definition admits the
trivial counter.)

### 3. Honesty + composition (discharged; field isolated)

`TiedCostHonest tiedCost := ∀ est n, ⌊est n⌋₊ ≤ 2^(tiedCost est n)`
(tied cost pays for the output bit-length), discharged for `toyCost`
(`toyCost_honest`, via `nat_lt_two_pow_self`).
`RemainingField_PolyTimeExactHardness adm K tiedCost := TiedCostHonest
tiedCost ∧ TiedExactHardness adm K tiedCost` (TierC3's own name in this
namespace) ⟺ honest cost + TierC2's field over the derived class
(`remaining_eq_tierc2`). Restricted trichotomy wiring discharged from
it (`trichotomy_tied`), instantiated at the toy model
(`toy_trichotomy`); toy field instance discharged
(`toy_field_instance`, `toy_circuitCount_instance`). The minimal named
sub-field is `CircuitCountTiedHardness adm K := ∃ tiedCost,
RemainingField_PolyTimeExactHardness adm K tiedCost` — never inhabited
here for a circuit count `adm`. The toy instance does NOT discharge its
genuine content: `toyCost` charges output magnitude (unary-output
scale), so toy hardness is a model-logic artifact (the tie bites), not
a circuit-count theorem. The genuine instance needs (a) an honest
tied-cost functional modeling binary poly-time runtime and (b) settled
#P-hardness of circuit count functions — consumed as named hypotheses.

## Build receipt

* Dependency olean built first via wrapper (only in-repo TierC files):
  `FrontierTierC2.olean` → built (trio axioms as in tierc-2), then
  `FrontierTierC3.olean` → built:
  `powershell -ExecutionPolicy Bypass -File
  C:\Users\Admin\Desktop\decode\lean-build-slot.ps1 -Mode Run -Owner
  tierc-3 -Command "cd lean; lake env lean -R . -o
  .lake/build/lib/lean/<X>.olean <X>.lean"` per file.
* `... -Mode Run -Owner tierc-3 -Command "cd lean; lake env lean -R .
  FrontierTierC3.lean"` (run from `PvNP-Lean/`) → `BUILD-END
  owner=tierc-3 EXIT=0`, 0 errors, 0 warnings, 0 `sorryAx`.
* `#print axioms` for all 18 items (`exists_pow_gt_mul` …
  `tierc3_verdict`) all `[propext, Classical.choice, Quot.sound]`
  (trio). No `sorryAx` anywhere.

## Verdict

PARTIAL, with one named sub-field. The tied-cost computability model is
exhibited and all reductions around it are discharged
(`tied_imp_detached`, `tied_imp_restricted`,
`tied_hardness_iff_restricted`, `tiedArm_consume_chain`,
`trichotomy_tied`); the tie provably bites against TierC2's trivial
counter (`toy_tied_nontransport`: detached count ∧ tied hardness, same
`admAll`); honesty is formalized and discharged for the toy functional
(`toyCost_honest`). The one named remaining sub-field is
`CircuitCountTiedHardness adm K` (some honest tied-cost functional
witnesses hardness for the circuit count `adm`) — its genuine instance
needs a binary-honest runtime model plus settled #P-hardness
(`CnfCountingReductionChain` cited, never inhabited). No P=NP/P!=NP
claim.

Updated Tier C open-field list:

* `Tc0OpenHyp` — REPLACED (mint_56): trivial; open object is `DetAddOpen`.
* `ExactCountingIsHardField` (Mint56, un-gated) — **REFUTED as stated
  (tierc-1)**: `mint56_exactField_refuted`; Mint56 `Trichotomy`
  uninhabitable (`mint56_trichotomy_uninhabitable`).
* `RemainingField_ExactDepth3Hardness adm K` (TierC1 gated
  `ExactCountingHardCore`) — **REFUTED as stated (tierc-2, second
  refutation)**: `tierc1_remainingField_refuted` /
  `exactPolyCount_trivial`; TierC1 `TrichotomyGated` uninhabitable;
  wiring vacuous. CLOSED as a statement.
* `RemainingField_PolyTimeExactHardness adm K P` (TierC2 restricted
  hardness over a class `P`) — **SUPERSEDED (tierc-3)**: the model is
  now the tied-cost model (`TiedExactHardness` ⟺ restricted hardness
  over `PolyTimeClass`); the residual field is TierC3's
  `RemainingField_PolyTimeExactHardness adm K tiedCost` (honest cost ∧
  tied hardness), ⟺ honest cost + TierC2's field over the derived class
  (`remaining_eq_tierc2`).
* `CircuitCountTiedHardness adm K` (some honest tied-cost functional
  witnesses hardness for circuit count `adm`) — **OPEN (tierc-3,
  isolated, minimal)**: the sole remaining step of the exact arm.
  Needs a binary-honest poly-time runtime model + settled #P-hardness;
  chain inversion cited: `CnfCountingReductionChain` (Mint56, never
  inhabited). Inhabited only at the toy instance (`admAll`, unary-scale
  cost — model logic, not a circuit-count theorem).
* `DetAddOpen` (DET-ADD deterministic additive counting at 1/poly(n))
  — still OPEN (mint_56; untouched here, third conjunct of
  `TrichotomyRestricted`).
* `HoeffdingBoundedIndependent` — cited (mint_56; consumed into the
  restricted trichotomy via `rand_add_count_of_hoeffding`).

Pathmap addendum (this room): Tier C's exact arm types as **REFUTED
twice** in detached-cost form (un-gated tierc-1; detached-cost-gated
tierc-2) and **PARTIAL** in tied-cost form (tierc-3): the computability
model, the domination lemma, every reduction and the trichotomy
composition are D (kernel-discharged); only the genuine circuit-count
hardness over an honest runtime model is O (`CircuitCountTiedHardness`).
The leaf's frame is now well-posed: cost is computed from the estimator
witness, so "no poly-time exact estimator" has content. No P=NP/P!=NP
claim.
