import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QUcertPrep: the U_CERT question's PREP - the answer-shapes written
down as ordinary terms (Fig 5:65-66: make the sought-for shape an ordinary
term, bind it, let it accrue residual). NOTHING here is proven - the
forms are the question's own shape, written down. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The dodging-pair existence at a window (the (F)-class nonempty): a
census-product circuit that satisfies every certificate yet does not err
at the entering point. -/
def HasDodgingPair (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  Exists (fun g => Exists (fun rest =>
    And (List.Mem g heads)
    (And (List.Mem rest restClass)
    (And (B5F.defPairF3 cert 2 g rest)
         (Not (Eq (evalRich (B5F.pairCirc g rest) p) (satOfBits p)))))))

/-- The all-err form at a window: every census-product circuit that
satisfies every certificate errs at the entering point. -/
def AllErrAtP (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  forall (g : MidRich) (rest : Ac0Rich),
    List.Mem g heads -> List.Mem rest restClass ->
    B5F.defPairF3 cert 2 g rest ->
    Eq (evalRich (B5F.pairCirc g rest) p) (satOfBits p)

/-- THE ERR-DICHOTOMY at a window (the datum-shape's disjunctive form):
at every window, exactly one of the two holds. -/
def ErrDichotomy (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool) : Prop :=
  Or (AllErrAtP cert n heads restClass p)
     (HasDodgingPair cert n heads restClass p)

/-- THE UNIVERSAL FORM (the U_CERT candidate 1): the dichotomy holds at
every window in the census family's domain. -/
def UCertUniversal : Prop :=
  forall (cert : List (List Bool)) (n : Nat) (heads : List MidRich)
    (restClass : List Ac0Rich) (p : List Bool),
    (forall a, List.Mem a cert -> Eq a.length n) ->
    Eq p.length n ->
    Eq (satOfBits p) false ->
    ErrDichotomy cert n heads restClass p

/-- THE BOUNDED FORM (the U_CERT candidate 2): the dichotomy holds at the
instrument's windows only. -/
def UCertBounded : Prop :=
  Or (Or (ErrDichotomy cert6s2 6 censusClass6 restClass6s2 p6)
         (ErrDichotomy cert6s2 6 censusClass6 restClass6s3 p6))
     (Or (ErrDichotomy cert8s2 8 censusClass8 restClass8s2 p8)
         (ErrDichotomy cert8s3 8 censusClass8 restClass8s3 p8))

end B5Q
