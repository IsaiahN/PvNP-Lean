# Clock-free Phi increment 05: slice-5 persistence half-tail banked

Slice outcome (serialized, pass-alone): PhiSlice5.lean (3961 lines:
banked slice-4 prefix plus three_d_add_four_le_altQ,
sq1_straight_persistence, sq0_straight_persistence,
prod_straight_persistence, precChain with
PhiRec_precChain_zero / Phi_precChain_zero_le, and
Phi_rfindNest_le) builds EXIT=0 standalone. The same bytes are
now banked as lean/ClockFreePhiShadow.lean.

Content: straight-line persistence in both squared clocks
(sq1: Phi (k*k) c x <= (k-2)(k-1)/2 + 1 at k = codeSize c + x + 1;
sq0: Phi (k*k) c x <= (k-3)(k-2)/2 + 1 at k = codeSize c + x) and
in the product clock (Phi (codeSize c * (x+1)) c x <= altQ d when
codeSize c * (x+1) = 3d+4), all via Phi_le_PhiRec +
PhiRec_straight_le; plus the precChain/rfindNest Phi <= 1 facts.

Remaining unverified tail: psi_rfindNest_prod_cross and
bnd_rfindNest_prod_cross (rfindNest product closed-component
crossings) and the axiom prints (PhiSlice6 candidate, prepped on
this prefix).

No claim change: persistence statements above are the
depth-bounded straight-line fragment only; clock-free Phi
unification (Phi crosses in all three components at the product
clock on rfindNest family points, persistence in both clocks)
remains open until Slice6 is banked; persistence UNKNOWN in
the full sense from the banked prefix alone; minimum stays 7.
No filler claim, no P=NP or P-neq-NP claim.
