-- DIAGNOSTIC ONLY (VM, not a proof): which of dataA's Bools are true, and which is heavy?
import LeanReceipts.Block5qBase

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace B5Q
open B5F B5J B5L Step

-- copied verbatim from ProbeQ_dataA.lean (defs only, no by-decide theorems)
def headData6D : List (MidRich × List Bool) := zipW censusClass6 headSig6
def restData6s2D : List ((Nat × Nat) × List Bool) := zipW restIdx6s2 restSig6s2

def headSigOk6D : Bool := headData6D.all (fun e =>
  (e.2.getD 0 false == midEvalR e.1 (cert6s2.getD 0 [])) &&
  ((e.2.getD 1 false == midEvalR e.1 (cert6s2.getD 1 [])) &&
  ((e.2.getD 2 false == midEvalR e.1 (cert6s2.getD 2 [])) &&
  ((e.2.getD 3 false == midEvalR e.1 (cert6s2.getD 3 [])) &&
  ((e.2.getD 4 false == midEvalR e.1 (cert6s2.getD 4 [])) &&
  (e.2.getD 5 false == midEvalR e.1 p6))))))

def restSigOk6s2D : Bool := restData6s2D.all (fun e =>
  (e.2.getD 0 false == evalRich (restOf6s2 e.1) (cert6s2.getD 0 [])) &&
  ((e.2.getD 1 false == evalRich (restOf6s2 e.1) (cert6s2.getD 1 [])) &&
  ((e.2.getD 2 false == evalRich (restOf6s2 e.1) (cert6s2.getD 2 [])) &&
  ((e.2.getD 3 false == evalRich (restOf6s2 e.1) (cert6s2.getD 3 [])) &&
  ((e.2.getD 4 false == evalRich (restOf6s2 e.1) (cert6s2.getD 4 [])) &&
  (e.2.getD 5 false == evalRich (restOf6s2 e.1) p6))))))

def Fpair6s2D (e : Nat × Nat) : MidRich × Ac0Rich :=
  (atG censusClass6 e.1, restOf6s2 (atP restIdx6s2 e.2))

def Fpairs6s2D : List (MidRich × Ac0Rich) := F6s2idx.map Fpair6s2D

def F6s2_errD : Bool := Fpairs6s2D.all (fun pr =>
  evalRich (pairCirc pr.1 pr.2) p6 == true)

def F6s2_soundD : Bool := Fpairs6s2D.all (fun pr =>
  (List.range 5).all (fun k =>
    evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k))

def resist6s2_l1D : Bool := (List.range censusClass6.length).all (fun i =>
  !((List.range 5).all (fun k =>
    midEvalR (atG censusClass6 i) (cert6s2.getD k []) == atB certLab6 k)))

def resist6s2_l2D : Bool := restData6s2D.all (fun e =>
  !((List.range 5).all (fun k =>
    evalRich (restOf6s2 e.1) (cert6s2.getD k []) == atB certLab6 k)))

#eval headSig6.length
#eval restSig6s2.length
#eval F6s2idx.length
#eval headSigOk6D
#eval restSigOk6s2D
#eval F6s2_errD
#eval F6s2_soundD
#eval resist6s2_l1D
#eval resist6s2_l2D
