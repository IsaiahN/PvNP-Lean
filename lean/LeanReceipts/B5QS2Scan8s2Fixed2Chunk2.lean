import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed
import LeanReceipts.B5QS2Scan8s2Fixed2

/- B5QS2Scan8s2Fixed2Chunk2: the corrected 8s2 scan's per-head decides,
chunk 2 of 4 (heads 78..116) - the landed Chunk pattern (<= 40 heavy
decides per file) with the CORRECTED predicate scanPred8s2f2 (the p-fire
at slot 15). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanInner8s2f2_per_78 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 78 []))) = true := by decide

theorem scanInner8s2f2_per_79 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 79 []))) = true := by decide

theorem scanInner8s2f2_per_80 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 80 []))) = true := by decide

theorem scanInner8s2f2_per_81 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 81 []))) = true := by decide

theorem scanInner8s2f2_per_82 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 82 []))) = true := by decide

theorem scanInner8s2f2_per_83 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 83 []))) = true := by decide

theorem scanInner8s2f2_per_84 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 84 []))) = true := by decide

theorem scanInner8s2f2_per_85 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 85 []))) = true := by decide

theorem scanInner8s2f2_per_86 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 86 []))) = true := by decide

theorem scanInner8s2f2_per_87 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 87 []))) = true := by decide

theorem scanInner8s2f2_per_88 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 88 []))) = true := by decide

theorem scanInner8s2f2_per_89 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 89 []))) = true := by decide

theorem scanInner8s2f2_per_90 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 90 []))) = true := by decide

theorem scanInner8s2f2_per_91 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 91 []))) = true := by decide

theorem scanInner8s2f2_per_92 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 92 []))) = true := by decide

theorem scanInner8s2f2_per_93 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 93 []))) = true := by decide

theorem scanInner8s2f2_per_94 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 94 []))) = true := by decide

theorem scanInner8s2f2_per_95 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 95 []))) = true := by decide

theorem scanInner8s2f2_per_96 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 96 []))) = true := by decide

theorem scanInner8s2f2_per_97 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 97 []))) = true := by decide

theorem scanInner8s2f2_per_98 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 98 []))) = true := by decide

theorem scanInner8s2f2_per_99 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 99 []))) = true := by decide

theorem scanInner8s2f2_per_100 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 100 []))) = true := by decide

theorem scanInner8s2f2_per_101 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 101 []))) = true := by decide

theorem scanInner8s2f2_per_102 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 102 []))) = true := by decide

theorem scanInner8s2f2_per_103 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 103 []))) = true := by decide

theorem scanInner8s2f2_per_104 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 104 []))) = true := by decide

theorem scanInner8s2f2_per_105 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 105 []))) = true := by decide

theorem scanInner8s2f2_per_106 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 106 []))) = true := by decide

theorem scanInner8s2f2_per_107 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 107 []))) = true := by decide

theorem scanInner8s2f2_per_108 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 108 []))) = true := by decide

theorem scanInner8s2f2_per_109 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 109 []))) = true := by decide

theorem scanInner8s2f2_per_110 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 110 []))) = true := by decide

theorem scanInner8s2f2_per_111 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 111 []))) = true := by decide

theorem scanInner8s2f2_per_112 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 112 []))) = true := by decide

theorem scanInner8s2f2_per_113 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 113 []))) = true := by decide

theorem scanInner8s2f2_per_114 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 114 []))) = true := by decide

theorem scanInner8s2f2_per_115 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 115 []))) = true := by decide

theorem scanInner8s2f2_per_116 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 116 []))) = true := by decide

end B5Q
