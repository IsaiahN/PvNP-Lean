-- DIAGNOSTIC: which rest reps are cert-correct (the l2 falsifier's exhibits)?
import LeanReceipts.Block5qBase

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace B5Q
open B5F B5J B5L Step

def restData6s2D : List ((Nat × Nat) × List Bool) := zipW restIdx6s2 restSig6s2

def repCorrect6s2 (e : (Nat × Nat) × List Bool) : Bool :=
  (List.range 5).all (fun k =>
    evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k)

-- the indices of the cert-correct rest reps (the l2 falsifier's exhibits)
#eval (List.range restData6s2D.length).filter (fun t =>
  repCorrect6s2 (restData6s2D.getD t default)) |>.take 10

-- how many
#eval ((List.range restData6s2D.length).filter (fun t =>
  repCorrect6s2 (restData6s2D.getD t default))).length

-- the sizes of the failing reps (is it a FULL circuit, or a small one?)
#eval ((List.range restData6s2D.length).filter (fun t =>
  repCorrect6s2 (restData6s2D.getD t default))).take 5 |>.map (fun t =>
  richSize (restOf6s2 (restData6s2D.getD t default).1))
