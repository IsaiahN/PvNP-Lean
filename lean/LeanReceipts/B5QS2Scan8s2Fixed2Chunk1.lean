import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed
import LeanReceipts.B5QS2Scan8s2Fixed2

/- B5QS2Scan8s2Fixed2Chunk1: the corrected 8s2 scan's per-head decides,
chunk 1 of 4 (heads 39..77) - the landed Chunk pattern (<= 40 heavy
decides per file) with the CORRECTED predicate scanPred8s2f2 (the p-fire
at slot 15). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanInner8s2f2_per_39 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 39 []))) = true := by decide

theorem scanInner8s2f2_per_40 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 40 []))) = true := by decide

theorem scanInner8s2f2_per_41 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 41 []))) = true := by decide

theorem scanInner8s2f2_per_42 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 42 []))) = true := by decide

theorem scanInner8s2f2_per_43 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 43 []))) = true := by decide

theorem scanInner8s2f2_per_44 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 44 []))) = true := by decide

theorem scanInner8s2f2_per_45 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 45 []))) = true := by decide

theorem scanInner8s2f2_per_46 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 46 []))) = true := by decide

theorem scanInner8s2f2_per_47 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 47 []))) = true := by decide

theorem scanInner8s2f2_per_48 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 48 []))) = true := by decide

theorem scanInner8s2f2_per_49 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 49 []))) = true := by decide

theorem scanInner8s2f2_per_50 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 50 []))) = true := by decide

theorem scanInner8s2f2_per_51 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 51 []))) = true := by decide

theorem scanInner8s2f2_per_52 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 52 []))) = true := by decide

theorem scanInner8s2f2_per_53 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 53 []))) = true := by decide

theorem scanInner8s2f2_per_54 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 54 []))) = true := by decide

theorem scanInner8s2f2_per_55 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 55 []))) = true := by decide

theorem scanInner8s2f2_per_56 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 56 []))) = true := by decide

theorem scanInner8s2f2_per_57 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 57 []))) = true := by decide

theorem scanInner8s2f2_per_58 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 58 []))) = true := by decide

theorem scanInner8s2f2_per_59 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 59 []))) = true := by decide

theorem scanInner8s2f2_per_60 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 60 []))) = true := by decide

theorem scanInner8s2f2_per_61 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 61 []))) = true := by decide

theorem scanInner8s2f2_per_62 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 62 []))) = true := by decide

theorem scanInner8s2f2_per_63 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 63 []))) = true := by decide

theorem scanInner8s2f2_per_64 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 64 []))) = true := by decide

theorem scanInner8s2f2_per_65 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 65 []))) = true := by decide

theorem scanInner8s2f2_per_66 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 66 []))) = true := by decide

theorem scanInner8s2f2_per_67 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 67 []))) = true := by decide

theorem scanInner8s2f2_per_68 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 68 []))) = true := by decide

theorem scanInner8s2f2_per_69 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 69 []))) = true := by decide

theorem scanInner8s2f2_per_70 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 70 []))) = true := by decide

theorem scanInner8s2f2_per_71 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 71 []))) = true := by decide

theorem scanInner8s2f2_per_72 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 72 []))) = true := by decide

theorem scanInner8s2f2_per_73 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 73 []))) = true := by decide

theorem scanInner8s2f2_per_74 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 74 []))) = true := by decide

theorem scanInner8s2f2_per_75 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 75 []))) = true := by decide

theorem scanInner8s2f2_per_76 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 76 []))) = true := by decide

theorem scanInner8s2f2_per_77 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 77 []))) = true := by decide

end B5Q
