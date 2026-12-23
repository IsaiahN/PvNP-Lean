import FrontierB3bShadow

/-!
# Tier B transfer pre-instantiation skeleton (room transfer-tierb-prep_01)

PREP-ONLY, CONDITIONAL-ONLY. This file proves NO circuit lower
bound, constructs NO unconditional CAPP algorithm, and claims
nothing about P vs NP. It makes the post-mint_19 instantiation
mechanical: the exact field map from the mint bundles
(`FrontierB3bMint.MintHypF3` / `MintHypF4`, sister-owned, NOT
edited here) to the read-only target `CappThrThr12Hyp`
(`FrontierB3bShadow`, imported by name; its olean is present in
`lean/.lake/build/lib/lean/`), plus the conditional assembly
theorems whose hypotheses are exactly the remaining named
fields, verbatim.

Import decision (checked this room): `FrontierB3bMint` imports
`FrontierB3bShadow` (its line 1), but no `FrontierB3bMint.olean`
is present and the mint_19 segment is uncommitted sister WIP,
so this file does NOT import `FrontierB3bMint`. Instead it
mirrors, below, the exact field statements of `MintHypF3`
(Mint lines 9727-9745), `MintHypF4` (Mint lines 11621-11639,
mint_19 working copy), the `MintHypD` projections they use
(Mint lines 2336-2354), and `FastEstimateHyp.lemma53_saving`
(Mint lines 1506-1509), on the imported Shadow datatype.
Mirrored predicates are suffixed `T` and are definitionally the
Mint ones (`sizeOf` Mint:1236, `BoundedWidth` Mint:3683,
`BoundedWeight` Mint:3786, `partKSeq`/`sizeBoundSeq`/
`boundBSeq`/`suppMinSeq` Mint:5441-5454, `suppAll` Mint:5737,
`GateMarginOK` Mint:7463). Post-mint_19, replace `TierBMintProj`
by the landed `MintHypF3`/`MintHypF4` via the projections named
in the loop record; the assembly theorems below then apply
unchanged.

## FIELD MAP (summary; full table in papers/loop_transfer_tierb_prep_01.md)

Target `FrontierB3bShadow.CappThrThr12Hyp` (Shadow:174-183):
`estimate`, `err`, `runtime`, `err_tendsto_zero`, `accurate`,
`exponent_saving`.

- `estimate` <- `TierBMintProj.estimateFn`, the Mint averaging
  estimator at the `C`-dependent partition (`avgEstimate`,
  Mint:346, at `Hd.part C`). DISCHARGED as a defined function;
  its gated accuracy is `gated_accuracy_of_fastD` (Mint:2462).
- `err` <- `TierBMintProj.errBad` (`MintHypD.errBad`, Mint:2341).
- `runtime` <- `TierBMintProj.runtimeFast`
  (`FastEstimateHyp.runtime`, Mint:1501). NOTE the two-runtime
  mismatch: `MintHypD.runtime` (Mint:2342, target of
  `runtime_rel2`/`runtime_rel_scaled`) is a DIFFERENT function
  from `FastEstimateHyp.runtime` (target of `lemma53_saving`);
  `capp12_of_fast` (Mint:1544) likewise uses the fast runtime.
  `runtime_rel2` therefore does NOT feed `exponent_saving`
  (see below); no identification field is assumed.
- `err_tendsto_zero` <- `errBad_tendsto` (`MintHypD` field,
  Mint:2347). CONDITIONAL: a named field inside `MintHypD`
  (refuted at the trivial sensitivity bound, mint_05); the
  mint_18 actual-fraction tendsto
  (`mintHypF3_fraction_tendsto_paper`, Mint:11203) is a
  DISCHARGED theorem about the bad-spec fraction at paper
  sequences, a different (stronger-route) statement than this
  field.
- `accurate` <- gated form DISCHARGED
  (`gated_accuracy_of_fastD`, Mint:2462; bundled in
  `capp12_gated_of_mintHypF3`, Mint:9753): for
  `sizeOf C ≤ Hd.sizeBound n` only. The ungated target field
  (all `C`, no size gate) is MISSING: it is hypothesis
  `haccUngated` of `capp12_of_tierBProj` below, verbatim.
- `exponent_saving` <- `FastEstimateHyp.lemma53_saving`
  (Mint:1506-1509) verbatim, via the DISCHARGED conditional
  `exponent_saving_of_fast` (Mint:1513). Quantifier check:
  Capp (Shadow:181-183), `MintHyp.exponent_saving`
  (Mint:381-383) and `lemma53_saving` (Mint:1506-1509) are
  character-identical in shape: `∀ ε, 0 < ε → ε < 1 →
  ∃ δ c₀ M, ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧ ∀ n, runtime n ≤
  M * 2^(n - c₀ * n^δ) + M`. MATCH, no mismatch.
  `runtime_rel2` (Mint:9743-9745) and `runtime_rel_scaled`
  (Mint:11637-11639) are Nat bounds `(2h)·n·2^(n+1)` /
  `(2h)·n²·2^(n+1)`, `h`-dependent and size-gated: NOT of the
  Capp per-eps form; they bound the partition-search runtime,
  not the fast-estimator runtime. MISMATCH NAMED: these two
  fields discharge nothing about `exponent_saving`.
  The field itself (`lemma53_saving`) remains NAMED at Mint
  level (Lemma 5.3 shared-evaluation mechanism unformalised);
  mint_19 (scaled per-step runtime discharged in the working
  copy, `greedyStepCost_scaled_le` Mint:11544) does not touch
  it. `hcountColor` (mint_18 per-block count field; mint_19
  working copy claims discharge by `card_filter_bit_cover`
  Mint:11699) feeds the probabilistic-composition route, not
  any Capp field directly.
-/

namespace TransferTierBShadow

open FrontierB3bShadow
open Filter

/-! ## Mirrored predicates (Mint definitions, suffixed `T`) -/

/-- Mirror of `FrontierB3bMint.sizeOf` (Mint:1236):
gate-count size `2h + 2`. -/
def sizeOfT {n h : Nat} (_C : XorThrThr2 n h) : Nat := 2 * h + 2

/-- Mirror of `FrontierB3bMint.BoundedWidth` (Mint:3683). -/
def BoundedWidthT (b : Nat) {n h : Nat} (_C : XorThrThr2 n h) :
    Prop :=
  h ≤ b

/-- Mirror of `FrontierB3bMint.BoundedWeight` (Mint:3786). -/
def BoundedWeightT (W0 : Nat) {n : Nat} (g : ThrGate n) : Prop :=
  ∀ j, (g.w j).natAbs ≤ W0

/-- Mirror of `FrontierB3bMint.partKSeq` (Mint:5441). -/
noncomputable def partKSeqT (ε : ℝ) (n : Nat) : Nat :=
  ⌊(n : ℝ) ^ (ε / 10)⌋₊

/-- Mirror of `FrontierB3bMint.sizeBoundSeq` (Mint:5445). -/
noncomputable def sizeBoundSeqT (ε : ℝ) (n : Nat) : Nat :=
  ⌈(n : ℝ) ^ (5 / 2 - ε)⌉₊

/-- Mirror of `FrontierB3bMint.boundBSeq` (Mint:5449). -/
noncomputable def boundBSeqT (ε : ℝ) (n : Nat) : Nat :=
  ⌊(n : ℝ) ^ (2 - ε / 2)⌋₊

/-- Mirror of `FrontierB3bMint.suppMinSeq` (Mint:5453). -/
noncomputable def suppMinSeqT (n : Nat) : Nat :=
  ⌊(n : ℝ) / 2⌋₊

/-- Mirror of `FrontierB3bMint.suppAll` (Mint:5737). -/
def suppAllT {n : Nat} (g : ThrGate n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => g.w j ≠ 0)

/-- Mirror of `FrontierB3bMint.GateMarginOK` (Mint:7463). -/
def GateMarginOKT (ε : ℝ) {n h : Nat} (C : XorThrThr2 n h) :
    Prop :=
  ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, suppMinSeqT n + 2 * partKSeqT ε n ≤
      (suppAllT (D.hidden j)).card

/-! ## Mirrored MintHypF3/F4 projection bundle

`TierBMintProj` flattens `MintHypF3` (Mint:9727-9745) with its
`Hd : MintHypD` (Mint:2336-2354) and `Hf : FastEstimateHyp`
(Mint:1500-1509) projections that the Capp assembly touches.
Field types for `hW`, `runtime_rel2`, `runtime_rel_scaled`,
`lemma53_saving`, `errBad_tendsto` are verbatim Mint (with
`Hd.`/`Hf.` replaced by the flattened projections and `T`
predicates); `gated_accurate` is the conclusion shape of the
DISCHARGED `gated_accuracy_of_fastD` (Mint:2462), carried as a
field here only so this skeleton is self-contained post-mint_19
projection. `runtime_rel_scaled` is the mint_19 working-copy
`MintHypF4` field (Mint:11637-11639); it is carried for the
field map and used by no assembly theorem below. -/

structure TierBMintProj where
  ε : ℝ
  hε0 : 0 < ε
  hε1 : ε < 1
  -- `MintHypD` projections (Mint:2336-2354)
  sizeBound : Nat → Nat
  partK : Nat → Nat
  boundB : Nat → Nat
  errBad : Nat → ℝ
  runtimeD : Nat → Nat
  errBad_tendsto : Tendsto errBad atTop (nhds 0)
  errBad_nonneg : ∀ n : Nat, 0 ≤ errBad n
  -- `FastEstimateHyp` projections (Mint:1500-1509)
  runtimeFast : Nat → Nat
  lemma53_saving : ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
      ∀ n, (runtimeFast n : ℝ) ≤
        M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M
  -- `MintHypF3` fields (Mint:9727-9745)
  W0 : Nat
  suppMin : Nat → Nat
  hS : sizeBound = sizeBoundSeqT ε
  hk : partK = partKSeqT ε
  hB : boundB = boundBSeqT ε
  hm : suppMin = suppMinSeqT
  hW : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOfT C ≤ sizeBound n →
    ∀ (D : ThrThr2 n h), D = C.left ∨ D = C.right →
    ∀ j, BoundedWeightT W0 (D.hidden j)
  runtime_rel2 : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOfT C ≤ sizeBound n →
    runtimeD n ≤ (2 * h) * n * 2 ^ (n + 1)
  -- `MintHypF4` field (Mint:11637-11639, mint_19 working copy)
  runtime_rel_scaled : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOfT C ≤ sizeBound n →
    runtimeD n ≤ (2 * h) * n * n * 2 ^ (n + 1)
  -- Estimator + gated accuracy conclusion shape
  -- (`gated_accuracy_of_fastD`, Mint:2462, DISCHARGED at Mint)
  estimateFn : ∀ {n h : Nat}, XorThrThr2 n h → ℝ
  gated_accurate : ∀ {n h : Nat} (C : XorThrThr2 n h),
    sizeOfT C ≤ sizeBound n →
    |estimateFn C - C.acceptProb| ≤ errBad n

/-! ## Instantiation theorem (conditional; hypotheses = residues)

`capp12_of_tierBProj`: from `TierBMintProj` fields plus exactly
one remaining named hypothesis, the ungated accuracy field
`haccUngated` (verbatim Capp `accurate` shape at
`estimateFn`/`errBad`), assemble the real
`FrontierB3bShadow.CappThrThr12Hyp`. Nothing else is assumed:
`exponent_saving` is `lemma53_saving` (Mint:1506-1509, the
field behind DISCHARGED `exponent_saving_of_fast` Mint:1513),
quantifier-identical to the Capp field; `err_tendsto_zero` is
the `MintHypD.errBad_tendsto` field. No instance is claimed. -/

/-- CONDITIONAL assembly (transfer-tierb-prep_01): the
CappThrThr12Hyp instance from the mirrored MintHypF3/F4
projection plus the single remaining named field
`haccUngated` (ungated accuracy, verbatim). -/
noncomputable def capp12_of_tierBProj (H : TierBMintProj)
    (haccUngated : ∀ {n h : Nat} (C : XorThrThr2 n h),
      |H.estimateFn C - C.acceptProb| ≤ H.errBad n) :
    CappThrThr12Hyp where
  estimate := H.estimateFn
  err := H.errBad
  runtime := H.runtimeFast
  err_tendsto_zero := H.errBad_tendsto
  accurate := haccUngated
  exponent_saving := H.lemma53_saving

/-- CONDITIONAL: per-eps `exponent_saving` for the assembled
runtime, from `lemma53_saving` only (Mint
`exponent_saving_of_fast` route). -/
theorem exponent_saving_of_tierBProj (H : TierBMintProj) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.runtimeFast n : ℝ) ≤
          M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M :=
  H.lemma53_saving

/-- CONDITIONAL: `CappRuntimeShape` of the assembled runtime,
via the banked `cappRuntimeShape_of_12` (Shadow:188) applied
to `capp12_of_tierBProj`. -/
theorem cappRuntimeShape_of_tierBProj (H : TierBMintProj)
    (haccUngated : ∀ {n h : Nat} (C : XorThrThr2 n h),
      |H.estimateFn C - C.acceptProb| ≤ H.errBad n) :
    CappRuntimeShape H.runtimeFast :=
  cappRuntimeShape_of_12 (capp12_of_tierBProj H haccUngated)

/-! ## Scope (a): subclass scope (BoundedWidth + GateMarginOK)

The Tier B frontier theorem at subclass scope: on circuits with
`BoundedWidthT b C`, `GateMarginOKT H.ε C`, and the size gate
`sizeOfT C ≤ H.sizeBound n`, the estimator is accurate with
error `H.errBad n` (from the proj `gated_accurate` field, Mint
`gated_accuracy_of_fastD` conclusion), together with the
per-eps saving for `runtimeFast` and `errBad → 0`. This is NOT
a `CappThrThr12Hyp` (whose `accurate` is ungated) and yields NO
`NoThrThrSizeShape` conclusion: Lemma 3.8's transfer field is
stated for the ungated hypothesis. Labelled precisely:
subclass accuracy + saving + tendsto, conditional on
`TierBMintProj` fields only. -/

/-- CONDITIONAL (subclass scope): accuracy on
`BoundedWidthT` + `GateMarginOKT` + size-gated circuits, plus
per-eps saving and error tendsto, from `TierBMintProj` fields
only. No lower-bound conclusion at this scope. -/
theorem tierB_subclass_scope (H : TierBMintProj) (b : Nat) :
    (∀ {n h : Nat} (C : XorThrThr2 n h),
      BoundedWidthT b C → GateMarginOKT H.ε C →
      sizeOfT C ≤ H.sizeBound n →
      |H.estimateFn C - C.acceptProb| ≤ H.errBad n) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ (δ c₀ : ℝ) (M : Nat), ε < δ ∧ δ < 1 ∧ 0 < c₀ ∧
        ∀ n, (H.runtimeFast n : ℝ) ≤
          M * (2 : ℝ) ^ ((n : ℝ) - c₀ * (n : ℝ) ^ δ) + M) ∧
    Tendsto H.errBad atTop (nhds 0) :=
  ⟨fun C _hb _hm hgate => H.gated_accurate C hgate,
    exponent_saving_of_tierBProj H, H.errBad_tendsto⟩

/-! ## Scope (b): general gates scope + Lemma 3.8 instantiation

The Tier B frontier theorem at general scope: from
`TierBMintProj` fields plus the named ungated accuracy field
`haccUngated` (all circuits, no size/width/margin gate), the
assembled `CappThrThr12Hyp`; and from that plus the named
`Lemma38TransferHyp` field (Shadow:222, NOT inhabited),
`NoThrThrSizeShape s` by the banked `lemma38_conditional`
(Shadow:230), replayed by exact name. Conditional on exactly
`{TierBMintProj fields, haccUngated, Lemma38TransferHyp}`. -/

/-- CONDITIONAL (general scope): `NoThrThrSizeShape` from the
mirrored mint projection + named ungated accuracy + named
Lemma 3.8 transfer field, via banked `lemma38_conditional`. -/
theorem tierB_general_scope (H : TierBMintProj)
    (haccUngated : ∀ {n h : Nat} (C : XorThrThr2 n h),
      |H.estimateFn C - C.acceptProb| ≤ H.errBad n)
    (s : Nat → Nat)
    (Hl : Lemma38TransferHyp H.runtimeFast s) :
    NoThrThrSizeShape s :=
  lemma38_conditional (capp12_of_tierBProj H haccUngated) s Hl

/-- CONDITIONAL companion (general scope, contrapositive):
if the negated size shadow fails, the conjunction of the mint
projection, ungated accuracy, and transfer field is impossible.
Via banked `not_capp12_of_sizeShape` (Shadow:239). -/
theorem tierB_general_scope_contrapositive (H : TierBMintProj)
    (haccUngated : ∀ {n h : Nat} (C : XorThrThr2 n h),
      |H.estimateFn C - C.acceptProb| ≤ H.errBad n)
    {s : Nat → Nat}
    (Hl : Lemma38TransferHyp H.runtimeFast s)
    (hsize : ¬ NoThrThrSizeShape s) :
    False :=
  not_capp12_of_sizeShape (capp12_of_tierBProj H haccUngated) Hl hsize

#print axioms capp12_of_tierBProj
#print axioms exponent_saving_of_tierBProj
#print axioms cappRuntimeShape_of_tierBProj
#print axioms tierB_subclass_scope
#print axioms tierB_general_scope
#print axioms tierB_general_scope_contrapositive

end TransferTierBShadow
