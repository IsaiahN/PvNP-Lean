# Clock-free Phi increment 18b: salvage BLOCKED — alloc failure is in Ψv5_lower_pow elaboration, not only its print

Status: BLOCKED-ON-BUILD (salvage attempt). Append preserved
uncommitted in `lean/ClockFreePhiShadow.lean` (diff vs
loop_17 green commit b10d3c8c: +107/−1, loop_18 section +
one print comment only; no theorem/proof touched).
No loop_19 content. Main session to re-queue in a later
slot window.

## Salvage step 1 (done): print removal

- Located: line 10429 `#print axioms Ψv5_lower_pow`.
- Commented out with disclosure comment (audit print
  removed: kernel GMP alloc failure at this print,
  loop_18 record ref; theorem unchanged).
- Prints removed: exactly 1 (line 10429, now two comment
  lines). No other print touched.

## Salvage step 2 (failed): wrapper build

Full-file wrapper build (owner clockfreephi, v4.37 pins
per task; repo lean-toolchain v4.36.0):

```
'ClockFreePhiShadow.telescope_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ClockFreePhiShadow.Ψv5_precqq_fuel_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
GNU MP: Cannot allocate memory (size=1741632)
```

prints=75, EXIT=1. The failure is unchanged after removing
the print: it occurs during `Ψv5_lower_pow` elaboration /
kernel checking itself (last warning in log is inside its
proof at 10365; the following prints telescope_sum_le /
Ψv5_precqq_fuel_mono flush from stdout buffering). So the
loop_18 root-cause hypothesis (crash only at the #print)
is refuted as sufficient: theorem elaboration now alloc-
fails deterministically at the same declaration that
elaborated green in loops_16a/17. Per protocol max-2-print
removals then STOP: no second removal attempted (a second
print removal cannot affect an elaboration-time crash).

Environmental note (recorded, not acted on): sole import
SlotIIAtom.lean received ports s37–s42 since loop_17
(git log 070c0b91…26faf1a3), enlarging the kernel
environment; current-form elaboration of the heavy
Ψv5_lower_pow proof (telescope/EBSumOfC/factorial terms
over the enlarged OEvalnQ simp set) crosses the alloc
limit deterministically (same size 1741632 in 5 of 6
failing attempts, at 46–48GB free RAM). Sister-owned file;
no change made there.

## R1/R2/R4 dispositions: UNVERIFIED (append never reached)

All three remain exactly as written in the preserved
append, pending a green build in a later slot window:
- R2 `sharp_sq0_cross_rep1` (+`sharp_sq0_cross_all`,
  `gadgetSq0form_le_sq1form`): corollary of banked
  `sharp_precTower4_crossing` ∀k + pointwise domination.
- R4 `sharp_crossCode_d7` (+`rank_crossCode_ge_seven`):
  Sharp ≥ (Env+3)^(rank+1) ≥ 28^8 > 5467 = altQ 7.
- R1 `phisubst_hPhiRecCrossRep_sharp`,
  `phisubst_prod_cross_d7_sharp`,
  `phisubst_prod_cross_odd_sharp_satCode`: Sharp-scope
  PhiSubst input shapes (defs verified identical in form
  loop_18); literal cross-file application inside
  read-only PhiSubstShadow remains the R1 boundary.
No native_decide added (append grep clean by construction;
full-file grep was 0 at loop_17).

Doppler: N (named residuals R1/R2/R4) = 3 before loop_18;
still 3 after 18b (append written but unbuilt; R2/R4
packaging proved only modulo a green build).

No claim beyond blocked status. Persistence UNKNOWN full
sense; minimum stays 7. No P=NP/P≠NP claim.
