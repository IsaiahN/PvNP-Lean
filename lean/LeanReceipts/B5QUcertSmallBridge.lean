import LeanReceipts.B5QCensusBoundary
import LeanReceipts.B5QUcertSplit

/- B5QUcertSmallBridge: the boundary-term equality (the UCert_small
branch's term-level receipt). B5QUcertSplit.CensusBoundaryRef and
B5QCensusBoundary.CensusBoundary are the SAME term: both unfold to
`ProdDodgeFree cert s p heads restClass` (the banked ProdDodgeFree at the
window's own census and rest class). This file banks the equality at the
term level (the WATSON prescription's "term-level equality beats the
syntactic match").

THE IMPORT HAZARD (banked, named): this file's import closure
(B5QCensusBoundary, which transitively pulls B5QS2Scan8s3) and
B5QS2Scan6s3Full's closure CAN be united as of Run 732 - the clash was
CLEARED by renaming B5QS2Scan8s3's specialized copy to getD_append_ge8s3
(the general polymorphic form stays in B5QS2Scan6s3Full; the rename was
rebuilt clean and all five downstream modules re-verified). The bridge
file therefore carries ONLY the
'B5Q.getD_append_ge'". The bridge file therefore carries ONLY the
term-level equality; the small branch's window instances (which consume
B5QS2Scan6s3Full's prodDodgeFree6s3_eval) live in B5QUcertSmall and state
the boundary through CensusBoundaryRef, which is definitionally the landed
boundary term. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- **THE BOUNDARY-TERM EQUALITY (PROVEN, rfl):** the split's boundary
reference IS the landed boundary term - pointwise, at every window. -/
theorem censusBoundaryRef_eq_censusBoundary
    (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) :
    CensusBoundaryRef cert n s heads restClass p = CensusBoundary cert n s heads restClass p :=
  rfl

end B5Q

/- The axiom audit (the discipline: every new theorem audited). -/

#print axioms B5Q.censusBoundaryRef_eq_censusBoundary
