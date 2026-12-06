import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Coverage6s3
import LeanReceipts.B5QS2Coverage8s3
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s3
import LeanReceipts.Block5q

/- B5QCensusBoundary: THE BOUNDARY TERM (the WATSON's prescribed mint,
Run 719's validated shape). The first-class definition: the census
family's generated closure at the window (n, s) is DODGER-FREE — no
cert-correct member errs-free at the entering point. Stated on the
family's own members, not on the parameter's magnitude. The certified
instances: holds at (6,2) [kernel-checked via the port]; holds at (6,3)
[the scan truth]; fails at (8,2) [the vacuity + the corrected scan];
fails at (8,3) [the dodging pairs exist — kernel-checked].
NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- THE BOUNDARY TERM: the census family's generated closure at the
window (n, s) is DODGER-FREE — the ProdDodgeFree datum at that window's
own census and rest class (the family's own members, not the
parameter's magnitude). -/
def CensusBoundary (cert : List (List Bool)) (n : Nat) (s : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  ProdDodgeFree cert s p heads restClass

end B5Q
