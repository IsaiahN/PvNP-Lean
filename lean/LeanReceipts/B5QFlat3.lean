import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat3: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_114 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 114)))) = true := by decide

theorem scanFlat_per_115 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 115)))) = true := by decide

theorem scanFlat_per_116 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 116)))) = true := by decide

theorem scanFlat_per_117 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 117)))) = true := by decide

theorem scanFlat_per_118 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 118)))) = true := by decide

theorem scanFlat_per_119 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 119)))) = true := by decide

theorem scanFlat_per_120 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 120)))) = true := by decide

theorem scanFlat_per_121 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 121)))) = true := by decide

theorem scanFlat_per_122 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 122)))) = true := by decide

theorem scanFlat_per_123 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 123)))) = true := by decide

theorem scanFlat_per_124 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 124)))) = true := by decide

theorem scanFlat_per_125 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 125)))) = true := by decide

theorem scanFlat_per_126 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 126)))) = true := by decide

theorem scanFlat_per_127 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 127)))) = true := by decide

theorem scanFlat_per_128 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 128)))) = true := by decide

theorem scanFlat_per_129 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 129)))) = true := by decide

theorem scanFlat_per_130 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 130)))) = true := by decide

theorem scanFlat_per_131 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 131)))) = true := by decide

theorem scanFlat_per_132 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 132)))) = true := by decide

theorem scanFlat_per_133 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 133)))) = true := by decide

theorem scanFlat_per_134 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 134)))) = true := by decide

theorem scanFlat_per_135 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 135)))) = true := by decide

theorem scanFlat_per_136 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 136)))) = true := by decide

theorem scanFlat_per_137 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 137)))) = true := by decide

theorem scanFlat_per_138 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 138)))) = true := by decide

theorem scanFlat_per_139 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 139)))) = true := by decide

theorem scanFlat_per_140 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 140)))) = true := by decide

theorem scanFlat_per_141 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 141)))) = true := by decide

theorem scanFlat_per_142 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 142)))) = true := by decide

theorem scanFlat_per_143 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 143)))) = true := by decide

theorem scanFlat_per_144 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 144)))) = true := by decide

theorem scanFlat_per_145 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 145)))) = true := by decide

theorem scanFlat_per_146 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 146)))) = true := by decide

theorem scanFlat_per_147 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 147)))) = true := by decide

theorem scanFlat_per_148 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 148)))) = true := by decide

theorem scanFlat_per_149 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 149)))) = true := by decide

theorem scanFlat_per_150 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 150)))) = true := by decide

theorem scanFlat_per_151 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 151)))) = true := by decide

end B5Q
