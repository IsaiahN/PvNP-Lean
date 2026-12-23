# loop_frontierb3b_mint_28

Date: 2026-12-23
Room: frontierb3b_mint_28
Owner: mint-28
Tier: B — conditional assembly + transfer

## Summary

Mint28 assembles a conditional Tier B depth-2 THR∘THR CAPP algorithm under two named cited engines:

* `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` — Õ(√m) pointwise 1hotSUM engine, named in Mint27, degree `m^{1/2+γ}` consistent with Smolensky 1993 lower bound.
* `MissingLemma_LTFWeightIndepRestriction` — weight-independent random-restriction non-constancy bound for arbitrary-weight LTFs, named in Mint26.

Bounded-weight Thm 4.5 results are used unconditionally via Mint26's discharged universal-W0 theorems:
* `thm45AvgCoverageUniform_discharged`
* `thm45PartitionSelectionUniform_discharged`

The remaining unbounded-weight case is kept as the named hypothesis field `MissingLemma_LTFWeightIndepRestriction`. The unbounded-output-weight Alman-Williams pointwise engine is isolated as named field `MissingLemma_AlmanWilliamsPointwise`.

## Deliverables

* `lean/FrontierB3bMint28.lean` — namespace `FrontierB3bMint.Mint28`, imports `FrontierB3bMint25` and `FrontierB3bMint27`. Defines:
  * `CAPP_ThrThr_depth2_conditional` — conditional depth-2 CAPP proposition with the two engines as hypotheses.
  * `CAPP_ThrThr_depth2_of_engines` — conditional theorem with hypotheses exactly the two named lemmas.
  * `Transfer_ThrThr_to_frontier` — transfer shape from conditional CAPP to frontier-link statement.
  * `transfer_ThrThr_to_frontier` — conditional transfer theorem keeping the conditional nature explicit.
  * `MissingLemma_AlmanWilliamsPointwise_unbounded` — named remaining open field.

## Verdict

CONDITIONAL ASSEMBLY LANDED.

The depth-2 CAPP algorithm is assembled conditionally on the two named cited engines. No uncited external theorem is papered over; gaps are isolated as named fields:
* `MissingLemma_AlmanWilliams1hotSUMPointwiseTilde γ` (cited, Õ(√m) pointwise 1hotSUM)
* `MissingLemma_LTFWeightIndepRestriction` (cited, unbounded-weight Thm 4.5)
* `MissingLemma_AlmanWilliamsPointwise` (unbounded output weights, named)

Build receipt: see `lean-build-slot.ps1` run for owner `mint-28`. Kernel grade: EXIT=0, 0 sorryAx, trio axioms `[propext, Classical.choice, Quot.sound]`.

No P=NP / P!=NP claim.
