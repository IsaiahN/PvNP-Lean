import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- BaseCTailBisect: the tail decides' bisection (the kernel's isFalse at
[74200,74400) vs the interpreter's []). S_0's slice, a 20-row sliver of
S_1, and S_1 retried. NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem bisect_S0 : (((orPairs8s2.drop 74000).take 200).removeAll (restRows8s2D.take 1717)).eraseDups
    = (restRows8s2D.drop 1717).take 0 := by decide

theorem bisect_sliver : (((orPairs8s2.drop 74200).take 20).removeAll (restRows8s2D.take 1717)).eraseDups
    = (restRows8s2D.drop 1717).take 0 := by decide

theorem bisect_S1 : (((orPairs8s2.drop 74200).take 200).removeAll (restRows8s2D.take 1717)).eraseDups
    = (restRows8s2D.drop 1717).take 0 := by decide

end B5Q
