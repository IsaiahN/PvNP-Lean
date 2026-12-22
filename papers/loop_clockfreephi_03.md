# Clock-free Phi increment 03: slice-3 prefix banked, product tail next

Slice outcome (serialized, pass-alone): PhiSlice3.lean (3683 lines:
slice-2 prefix plus the Phi minimum definition with
eval_empty_le_Phi/tmCost_empty_le_Phi soundness, depth-measure
size lemmas, spine_depth_guard_sq, the precTower/LB lower-bound
machinery, precTower_eval_zero and precTower_succ_components,
sq_cross_precTower4 with sq1_cross/sq0_cross gadget crossings,
and the rfindNest PhiPsi/Bnd squared-clock closed-component
crossings) builds EXIT=0 standalone against the rebuilt
SlotIIAtom olean (warnings only). The same bytes are now banked
as lean/ClockFreePhiShadow.lean.

Crash-region update: with slices 1-3 green serialized, the
unverified tail is only the product-clock section
(pair_ge_add, LB_mono_d_succ, crossCode/sqCode2, prod_cross_d7)
and the persistence tail (straight-line persistence in both
clocks, PhiRec_precChain_zero, rfindNest product closed-component
crossings, print axioms), lines 3684-3997 of the pre-salvage
file. PhiSlice4 (through prod_cross_d7) is the next slice,
built only in a quiet window (no competing lake/lean builds),
per the serialized-build protocol recorded in
loop_clockfreephi_02 (memory contention diagnosis).

No claim change: clock-free Phi unification remains open until
the Phi statement and both substitutions are proved; persistence
UNKNOWN both clocks from the banked prefix alone (the sq1/sq0
crossing theorems inside slice 3 show this Phi bound-form still
crosses the squared gadgets on precTower 4, with actual empty
tmCost 0 there); minimum stays 7. No filler claim, no P=NP or
P-neq-NP claim.
