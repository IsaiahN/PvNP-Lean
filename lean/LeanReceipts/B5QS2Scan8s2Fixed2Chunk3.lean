import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed
import LeanReceipts.B5QS2Scan8s2Fixed2

/- B5QS2Scan8s2Fixed2Chunk3: the corrected 8s2 scan's per-head decides,
chunk 3 of 4 (heads 117..153) - the landed Chunk pattern (<= 40 heavy
decides per file) with the CORRECTED predicate scanPred8s2f2 (the p-fire
at slot 15). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanInner8s2f2_per_117 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 117 []))) = true := by decide

theorem scanInner8s2f2_per_118 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 118 []))) = true := by decide

theorem scanInner8s2f2_per_119 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 119 []))) = true := by decide

theorem scanInner8s2f2_per_120 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 120 []))) = true := by decide

theorem scanInner8s2f2_per_121 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 121 []))) = true := by decide

theorem scanInner8s2f2_per_122 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 122 []))) = true := by decide

theorem scanInner8s2f2_per_123 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 123 []))) = true := by decide

theorem scanInner8s2f2_per_124 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 124 []))) = true := by decide

theorem scanInner8s2f2_per_125 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 125 []))) = true := by decide

theorem scanInner8s2f2_per_126 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 126 []))) = true := by decide

theorem scanInner8s2f2_per_127 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 127 []))) = true := by decide

theorem scanInner8s2f2_per_128 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 128 []))) = true := by decide

theorem scanInner8s2f2_per_129 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 129 []))) = true := by decide

theorem scanInner8s2f2_per_130 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 130 []))) = true := by decide

theorem scanInner8s2f2_per_131 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 131 []))) = true := by decide

theorem scanInner8s2f2_per_132 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 132 []))) = true := by decide

theorem scanInner8s2f2_per_133 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 133 []))) = true := by decide

theorem scanInner8s2f2_per_134 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 134 []))) = true := by decide

theorem scanInner8s2f2_per_135 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 135 []))) = true := by decide

theorem scanInner8s2f2_per_136 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 136 []))) = true := by decide

theorem scanInner8s2f2_per_137 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 137 []))) = true := by decide

theorem scanInner8s2f2_per_138 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 138 []))) = true := by decide

theorem scanInner8s2f2_per_139 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 139 []))) = true := by decide

theorem scanInner8s2f2_per_140 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 140 []))) = true := by decide

theorem scanInner8s2f2_per_141 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 141 []))) = true := by decide

theorem scanInner8s2f2_per_142 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 142 []))) = true := by decide

theorem scanInner8s2f2_per_143 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 143 []))) = true := by decide

theorem scanInner8s2f2_per_144 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 144 []))) = true := by decide

theorem scanInner8s2f2_per_145 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 145 []))) = true := by decide

theorem scanInner8s2f2_per_146 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 146 []))) = true := by decide

theorem scanInner8s2f2_per_147 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 147 []))) = true := by decide

theorem scanInner8s2f2_per_148 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 148 []))) = true := by decide

theorem scanInner8s2f2_per_149 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 149 []))) = true := by decide

theorem scanInner8s2f2_per_150 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 150 []))) = true := by decide

theorem scanInner8s2f2_per_151 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 151 []))) = true := by decide

theorem scanInner8s2f2_per_152 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 152 []))) = true := by decide

theorem scanInner8s2f2_per_153 : (restGroups8s2.all (scanPred8s2f2 (headGroups8s2.getD 153 []))) = true := by decide

end B5Q
