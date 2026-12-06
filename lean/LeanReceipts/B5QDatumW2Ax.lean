import LeanReceipts.B5QDatumW2Run
import LeanReceipts.B5QWL62Main

/-!
# B5QDatumW2Ax — THE AXIOM AUDIT for the w = 2 campaign

#print axioms on EVERY new theorem. The target: the STRICT norm
[propext, Quot.sound] (the W3 probe's norm) or the campaign's certified norm
[propext, Classical.choice, Quot.sound]; anything beyond is named. The
projection route (B5QW2Gate62 / B5QDatumW2Run) is expected STRICT; the
transfer route (B5QWL62*) carries the extract machinery's choice via
B5QS2PortA's banked lemmas, expected at the certified norm.
-/

namespace B5Q

open B5F B5J B5L Step

-- the projection route
#print axioms gate62_off
#print axioms datumW2_all_rungs
#print axioms datumW2
#print axioms falsifierW2_refuted
#print axioms routeB_win6_s2_uncond
#print axioms trackInvAC0_win6_s2_uncond
#print axioms w2_levels_agree
#print axioms widthBoundary62

-- the transfer route
#print axioms gateSig6_complete
#print axioms restSigCov62
#print axioms pairSig62_transfer
#print axioms datumW2_via_transfer

/-- The campaign's verdict as one named term: the w = 2 fragment gate HOLDS
(twice over — two independent routes), the w = 3 fragment gate is REFUTED
(the banked counterexhibit), and both levels agree at w = 2. -/
theorem w2_campaign_verdict :
    DatumW2 ∧ ¬ ProbeW3 ∧
    (ProdDodgeFree cert6s2 2 p6 censusClass6 restClass6s2 ∧ DatumW2) ∧
    MisclassAtPF cert6s2 2 2 6 p6 :=
  ⟨datumW2, probeW3_refuted, w2_levels_agree, datumW2_via_transfer⟩

#print axioms w2_campaign_verdict

end B5Q
