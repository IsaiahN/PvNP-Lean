# Clock-free Phi increment 06: slice-6 tail banked, salvage file fully resumed

Slice outcome (serialized, pass-alone): PhiSlice6.lean (4035 lines:
banked slice-5 prefix plus psi_rfindNest_prod_cross and
bnd_rfindNest_prod_cross — the rfindNest product-clock
closed-component crossings `altQ d < PhiPsi (3d+4) (rfindNest (3d+3)) 0`
and `altQ d < Bnd (rfindNest (3d+3)) (3d+4)` for d >= 1, against
`Phi_rfindNest_le : Phi F (rfindNest d) x <= 1` — and the axiom
prints) builds EXIT=0 standalone. The same bytes are now banked
as lean/ClockFreePhiShadow.lean, completing the resumed salvage:
every declaration of the pre-salvage crashed file is now banked
(slice-4 segment restructured per loop_clockfreephi_04; the rest
verbatim), and the whole banked file rebuilds EXIT=0 serialized.

Axiom prints (from the build log): eval_empty_le_Phi,
tmCost_empty_le_Phi, sq1_cross, sq0_cross, prod_cross_d7,
sq1_straight_persistence, prod_straight_persistence each depend
only on [propext, Classical.choice, Quot.sound] (standard trio,
0 sorryAx).

Phi status: the clock-free invariant Phi (min of PhiRec/PhiPsi/
Bnd) is sound (eval_empty_le_Phi / tmCost_empty_le_Phi), crosses
the squared gadgets (sq1_cross/sq0_cross on precTower 4,
psi/bnd_rfindNest_sq_cross), crosses at the product clock point
d = 7 (prod_cross_d7, PhiRec component via LB 7 9, all three
components > altQ 7 at fuel 25 with tmCost (25,0)), has
straight-line persistence in both squared clocks and the product
clock, and Phi <= 1 on precChain/rfindNest while its closed
components PhiPsi/Bnd cross altQ on the rfindNest family at the
product clock. What remains open is the full clock-free
unification statement beyond these named fragments (uniform
product-clock crossing family in the PhiRec component beyond
d = 7, and persistence beyond the straight-line fragment);
persistence remains UNKNOWN in that full sense. Minimum stays 7.

No claim change: no filler claim, no P=NP or P-neq-NP claim.
