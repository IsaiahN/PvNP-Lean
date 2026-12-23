# Loop transfer_tierb_prep_01: TierB transfer instantiation skeleton (field map + conditional assembly)

DECIDES: (1) exact field map MintHypF3/F4 -> CappThrThr12Hyp
with per-field disposition; (2) conditional instantiation
theorem CappThrThr12Hyp from mirrored mint fields + named
residues only; (3) two scope statements (subclass vs general).
HOURS: one staged Lean build via the serialized slot (owner
transfer-tierb-prep, queued politely behind frontierb3b-mint /
settlement-dial owners), this record, pathspec commits.
PRIOR CASE: mint_18 (29066197): actual fraction tendsto at
paper sequences, final-step cost, color family; mint_19
(scaled per-step runtime + hcountColor + probabilistic
composition) running sister-owned in working copy of
FrontierB3bMint.lean — NOT touched here.
ANALOGUE: n/a.
LIMIT: no P=NP claim, no P!=NP claim, no unconditional
lower bound, no unconditional fast-CAPP claim. Every
assembly below is conditional on named fields verbatim.

HEAD at room start: e88cc297, checked via git log. Sister
WIP present in working copy: FrontierB3bMint.lean (mint_19),
SettlementDialShadow.lean — both untouched, explicit
pathspec commits only.

## IMPORT DECISION

- `FrontierB3bMint` imports `FrontierB3bShadow` (Mint line 1);
  `FrontierB3bShadow.olean` IS present
  (`lean/.lake/build/lib/lean/`, untracked), so the new file
  imports `FrontierB3bShadow` by name and replays
  `CappThrThr12Hyp`, `Lemma38TransferHyp`,
  `lemma38_conditional`, `not_capp12_of_sizeShape`,
  `cappRuntimeShape_of_12` at their exact names.
- No `FrontierB3bMint.olean` is present and its mint_19
  segment is uncommitted sister WIP, so the mint bundles are
  mirrored (suffixed predicates `T`) with field statements
  quoted verbatim by Mint line number. Post-mint_19 landing,
  `TierBMintProj` is replaced by landed `MintHypF3`/`F4`
  projections; assembly theorems unchanged.

## FIELD MAP (MintHypF3/F4 -> CappThrThr12Hyp)

Target fields: FrontierB3bShadow:174-183 (`estimate`, `err`,
`runtime`, `err_tendsto_zero`, `accurate`, `exponent_saving`).

| Target field | Mint source (verbatim) | Disposition |
|---|---|---|
| `estimate` | `avgEstimate` at `Hd.part C` (Mint:346; `MintHypD.part` Mint:2343) | DISCHARGED as defined function; gated accuracy Mint `gated_accuracy_of_fastD` (2462), bundled `capp12_gated_of_mintHypF3` (9753) |
| `err` | `Hd.errBad` (MintHypD:2341) | data field of MintHypD (named at Mint level) |
| `runtime` | `Hf.runtime` (FastEstimateHyp:1501) | CONDITIONAL — see two-runtime mismatch below |
| `err_tendsto_zero` | `Hd.errBad_tendsto` (MintHypD:2347) | CONDITIONAL named field inside MintHypD (refuted at trivial sensitivity, mint_05); distinct from mint_18 DISCHARGED fraction tendsto `mintHypF3_fraction_tendsto_paper` (11203) |
| `accurate` (gated) | `gated_accuracy_of_fastD` conclusion (Mint:2462-2481) | DISCHARGED conditional on MintHypD fields + `claim611Hyp_proved` |
| `accurate` (ungated, target form) | — | MISSING: no banked theorem; ungated accuracy is false-shaped at faithful partitions (Mint:2485-2488 dichotomy note). Carried verbatim as hypothesis `haccUngated` |
| `exponent_saving` | `Hf.lemma53_saving` (1506-1509) via `exponent_saving_of_fast` (1513) | CONDITIONAL: field itself NAMED at Mint level (Lemma 5.3 sharing unformalised); mint_19 does not touch it |

### Exponent-saving quantifier check (MATCH, with named mismatch)

- Capp (Shadow:181-183), `MintHyp.exponent_saving`
  (Mint:381-383), `FastEstimateHyp.lemma53_saving`
  (Mint:1506-1509): character-identical shape
  `forall eps in (0,1), exists delta c0 M, eps < delta < 1,
  0 < c0, forall n, runtime n <= M * 2^(n - c0*n^delta) + M`.
  Per-eps quantifier MATCHES exactly; no mismatch.
- MISMATCH NAMED: `MintHypF3.runtime_rel2` (Mint:9743-9745,
  `Hd.runtime n <= (2h)*n*2^(n+1)`) and mint_19 working-copy
  `MintHypF4.runtime_rel_scaled` (Mint:11637-11639,
  `(2h)*n*n*2^(n+1)`) are Nat, `h`-dependent, size-gated
  bounds on `Hd.runtime` (partition-search runtime): NOT of
  Capp per-eps form, discharge nothing about
  `exponent_saving`. Mint_16 already dispositioned bare
  `MintHypD.runtime` defunct-drop (superseded by
  `runtime_rel2`).
- TWO-RUNTIME MISMATCH NAMED: Capp `runtime` must be one
  function carrying `exponent_saving`; the mint bundles carry
  two (`Hd.runtime` for `runtime_rel2`, `Hf.runtime` for
  `lemma53_saving`). Assembly follows banked `capp12_of_fast`
  (Mint:1544): Capp runtime := `Hf.runtime`. No identification
  `Hd.runtime = Hf.runtime` is assumed anywhere below.

### Other fields checked

- `MintHypF3.hW` (Mint:9739-9742, BoundedWeight on gated
  circuits), `hS/hk/hB/hm` identifications to paper sequences
  (Mint:5441-5454), `runtime_rel2`: carried verbatim in
  `TierBMintProj`; feed fraction/accuracy routes, not Capp
  fields directly.
- `hcountColor` (mint_18 remaining named field; mint_19
  working copy Stage 53 claims discharge of its content by
  `card_filter_bit_cover`, Mint:11699): feeds probabilistic
  composition only; no Capp field depends on it. Disposition
  at landing: pending mint_19 commit (working copy only now).

## INSTANTIATION THEOREMS (lean/TransferTierBShadow.lean)

All conditional; hypotheses exactly the named residues.

- `capp12_of_tierBProj (H : TierBMintProj) (haccUngated :
  forall {n h} (C : XorThrThr2 n h),
  |H.estimateFn C - C.acceptProb| <= H.errBad n) :
  CappThrThr12Hyp` — assembly; `exponent_saving :=
  H.lemma53_saving`, `runtime := H.runtimeFast`,
  `err_tendsto_zero := H.errBad_tendsto`. Single remaining
  hypothesis beyond proj fields: `haccUngated` verbatim.
- `exponent_saving_of_tierBProj`, `cappRuntimeShape_of_tierBProj`
  (via banked `cappRuntimeShape_of_12`).

### Scope statements

- (a) SUBCLASS — `tierB_subclass_scope`: on `BoundedWidthT b C`
  + `GateMarginOKT H.eps C` + `sizeOfT C <= H.sizeBound n`,
  accuracy `<= errBad n`, plus per-eps saving and
  `errBad -> 0`, from `TierBMintProj` fields only. NOT a
  CappThrThr12Hyp; NO `NoThrThrSizeShape` conclusion (Lemma
  3.8 transfer is stated for the ungated hypothesis).
- (b) GENERAL — `tierB_general_scope`: proj fields +
  `haccUngated` (all circuits) + named `Lemma38TransferHyp`
  (Shadow:222, not inhabited) => `NoThrThrSizeShape s`, via
  banked `lemma38_conditional` (Shadow:230) replayed by exact
  name; contrapositive `tierB_general_scope_contrapositive`
  via `not_capp12_of_sizeShape` (Shadow:239).

## REMAINING NAMED FIELDS (verbatim)

- `haccUngated : forall {n h : Nat} (C : XorThrThr2 n h),
  |H.estimateFn C - C.acceptProb| <= H.errBad n` (ungated
  accuracy; MISSING, false-shaped at faithful partitions per
  Mint:2485-2488).
- `lemma53_saving : forall eps, 0 < eps -> eps < 1 -> exists
  (delta c0 : Real) (M : Nat), eps < delta /\ delta < 1 /\
  0 < c0 /\ forall n, (runtimeFast n : Real) <= M * 2^(n -
  c0*n^delta) + M` (inside proj; Mint-named, Lemma 5.3
  sharing unformalised).
- `errBad_tendsto : Tendsto errBad atTop (nhds 0)` (inside
  proj, MintHypD field; refuted at trivial sensitivity).
- `Lemma38TransferHyp.transfer : CappRuntimeShape t ->
  NoThrThrSizeShape s` (Shadow:222-223, not inhabited).
- Post-mint_19 mechanical step: replace `TierBMintProj`
  projection by landed `MintHypF3`/`MintHypF4` fields;
  re-disposition `hcountColor` / `runtime_rel_scaled` per
  landed mint_19 record.

## DOPPLER FIELDS

- N_before (mint_18 after): 2 (runtime_rel all-steps +
  Thm 5.2 probabilistic correctness residues; mint_19
  pending).
- N_after: 2, sharpened to the transfer boundary: (a) the
  Mint->Capp field map is now exact — every Capp field has a
  named source or a named missing hypothesis, exponent-saving
  quantifiers verified character-identical, two-runtime and
  runtime_rel2 mismatches named; (b) assembly + both scope
  statements are kernel-checked conditional theorems whose
  hypotheses are verbatim the remaining fields above.
- net shift: 2 to 2 (residues moved to the exact transfer
  boundary; no unconditional closure).
- depth: text depth 0 (no new extraction; Mint/Shadow file
  text read verbatim this room).
- error_named: mirrored bundle is a projection, not the
  landed MintHypF3/F4 (post-mint_19 replacement required);
  `gated_accurate` carried as proj field is the conclusion
  shape of banked `gated_accuracy_of_fastD`, re-discharge at
  projection time; runtime_rel_scaled quoted from mint_19
  working copy (uncommitted at read time).

## COMMITS

- Lean skeleton commit (this room, explicit pathspec
  `lean/TransferTierBShadow.lean`; build EXIT=0 via wrapper,
  standard trio, 0 sorryAx — see below).
- This record commit. Explicit pathspecs only; sister WIP
  (FrontierB3bMint mint_19, SettlementDialShadow) untouched.
