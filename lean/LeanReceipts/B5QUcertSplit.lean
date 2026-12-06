import LeanReceipts.Block5q
import LeanReceipts.B5QUcertPrep

/- B5QUcertSplit: the U_CERT SPLIT's prep (the WATSON prescription, Runs
718-719) - the two branches' shapes written down as ordinary terms (the
B5QUcertPrep pattern: make the sought-for shape an ordinary term, bind it,
let it accrue residual). The split is at the census boundary: UCert_small
carries the dichotomy via AllErrAtP (the certified padding descent + the
small-n scan method); UCert_large carries it via HasDodgingPair (the
explicit dodging-pair construction lifted to a forall). NOTHING here is
proven. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- THE BOUNDARY REFERENCE (the shape-alias for the split's statement; the
census boundary at a window: the census family's generated closure at that
window is dodger-free). Refined to B5QCensusBoundary.CensusBoundary's
definitional form once that module lands - the term-level equality beats
the syntactic match. -/
def CensusBoundaryRef (cert : List (List Bool)) (n : Nat) (s : Nat)
    (heads : List MidRich) (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  ProdDodgeFree cert s p heads restClass

/-- THE SMALL BRANCH (the parameterized method's shape): at a
boundary-holding window, the dichotomy resolves via AllErrAtP - the
certified padding descent + the small-n scan method carry it. -/
def UCertSmall : Prop :=
  forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool),
    (forall a, List.Mem a cert -> Eq a.length n) ->
    Eq p.length n ->
    Eq (satOfBits p) false ->
    CensusBoundaryRef cert n s heads restClass p ->
    AllErrAtP cert n heads restClass p

/-- THE LARGE BRANCH (the parameterized method's shape): at a window past
the boundary, the dichotomy resolves via HasDodgingPair - the explicit
dodging-pair construction lifted to a forall (the kernel-checked witnesses
at (8,2) [vacuous: the cert-correct class empty] and (8,3) [genuine] as
the seeds). -/
def UCertLarge : Prop :=
  forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool),
    (forall a, List.Mem a cert -> Eq a.length n) ->
    Eq p.length n ->
    Eq (satOfBits p) false ->
    Not (CensusBoundaryRef cert n s heads restClass p) ->
    HasDodgingPair cert n heads restClass p

/-- THE SPLIT (the U_CERT candidate 3): the dichotomy at every window
resolves through the two branches - the boundary decides which one. -/
def UCertSplit : Prop :=
  forall (cert : List (List Bool)) (n s : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool),
    (forall a, List.Mem a cert -> Eq a.length n) ->
    Eq p.length n ->
    Eq (satOfBits p) false ->
    Or (And (CensusBoundaryRef cert n s heads restClass p)
            (AllErrAtP cert n heads restClass p))
       (And (Not (CensusBoundaryRef cert n s heads restClass p))
            (HasDodgingPair cert n heads restClass p))

end B5Q
