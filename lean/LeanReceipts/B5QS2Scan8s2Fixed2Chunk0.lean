import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed
import LeanReceipts.B5QS2Scan8s2Fixed2

/- B5QS2Scan8s2Fixed2Chunk0: the corrected 8s2 scan's per-head decides,
chunk 0 of 4 (heads 0..38) - the landed Chunk pattern (<= 40 heavy
decides per file) with the CORRECTED predicate scanPred8s2f2 (the p-fire
at slot 15). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanInner8s2f2_per_0 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 0 []))) = true := by decide

theorem scanInner8s2f2_per_1 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 1 []))) = true := by decide

theorem scanInner8s2f2_per_2 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 2 []))) = true := by decide

theorem scanInner8s2f2_per_3 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 3 []))) = true := by decide

theorem scanInner8s2f2_per_4 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 4 []))) = true := by decide

theorem scanInner8s2f2_per_5 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 5 []))) = true := by decide

theorem scanInner8s2f2_per_6 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 6 []))) = true := by decide

theorem scanInner8s2f2_per_7 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 7 []))) = true := by decide

theorem scanInner8s2f2_per_8 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 8 []))) = true := by decide

theorem scanInner8s2f2_per_9 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 9 []))) = true := by decide

theorem scanInner8s2f2_per_10 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 10 []))) = true := by decide

theorem scanInner8s2f2_per_11 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 11 []))) = true := by decide

theorem scanInner8s2f2_per_12 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 12 []))) = true := by decide

theorem scanInner8s2f2_per_13 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 13 []))) = true := by decide

theorem scanInner8s2f2_per_14 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 14 []))) = true := by decide

theorem scanInner8s2f2_per_15 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 15 []))) = true := by decide

theorem scanInner8s2f2_per_16 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 16 []))) = true := by decide

theorem scanInner8s2f2_per_17 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 17 []))) = true := by decide

theorem scanInner8s2f2_per_18 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 18 []))) = true := by decide

theorem scanInner8s2f2_per_19 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 19 []))) = true := by decide

theorem scanInner8s2f2_per_20 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 20 []))) = true := by decide

theorem scanInner8s2f2_per_21 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 21 []))) = true := by decide

theorem scanInner8s2f2_per_22 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 22 []))) = true := by decide

theorem scanInner8s2f2_per_23 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 23 []))) = true := by decide

theorem scanInner8s2f2_per_24 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 24 []))) = true := by decide

theorem scanInner8s2f2_per_25 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 25 []))) = true := by decide

theorem scanInner8s2f2_per_26 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 26 []))) = true := by decide

theorem scanInner8s2f2_per_27 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 27 []))) = true := by decide

theorem scanInner8s2f2_per_28 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 28 []))) = true := by decide

theorem scanInner8s2f2_per_29 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 29 []))) = true := by decide

theorem scanInner8s2f2_per_30 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 30 []))) = true := by decide

theorem scanInner8s2f2_per_31 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 31 []))) = true := by decide

theorem scanInner8s2f2_per_32 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 32 []))) = true := by decide

theorem scanInner8s2f2_per_33 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 33 []))) = true := by decide

theorem scanInner8s2f2_per_34 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 34 []))) = true := by decide

theorem scanInner8s2f2_per_35 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 35 []))) = true := by decide

theorem scanInner8s2f2_per_36 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 36 []))) = true := by decide

theorem scanInner8s2f2_per_37 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 37 []))) = true := by decide

theorem scanInner8s2f2_per_38 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 38 []))) = true := by decide

end B5Q
