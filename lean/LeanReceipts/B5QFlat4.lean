import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat4: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_152 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 152)))) = true := by decide

theorem scanFlat_per_153 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 153)))) = true := by decide

theorem scanFlat_per_154 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 154)))) = true := by decide

theorem scanFlat_per_155 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 155)))) = true := by decide

theorem scanFlat_per_156 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 156)))) = true := by decide

theorem scanFlat_per_157 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 157)))) = true := by decide

theorem scanFlat_per_158 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 158)))) = true := by decide

theorem scanFlat_per_159 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 159)))) = true := by decide

theorem scanFlat_per_160 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 160)))) = true := by decide

theorem scanFlat_per_161 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 161)))) = true := by decide

theorem scanFlat_per_162 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 162)))) = true := by decide

theorem scanFlat_per_163 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 163)))) = true := by decide

theorem scanFlat_per_164 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 164)))) = true := by decide

theorem scanFlat_per_165 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 165)))) = true := by decide

theorem scanFlat_per_166 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 166)))) = true := by decide

theorem scanFlat_per_167 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 167)))) = true := by decide

theorem scanFlat_per_168 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 168)))) = true := by decide

theorem scanFlat_per_169 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 169)))) = true := by decide

theorem scanFlat_per_170 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 170)))) = true := by decide

theorem scanFlat_per_171 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 171)))) = true := by decide

theorem scanFlat_per_172 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 172)))) = true := by decide

theorem scanFlat_per_173 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 173)))) = true := by decide

theorem scanFlat_per_174 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 174)))) = true := by decide

theorem scanFlat_per_175 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 175)))) = true := by decide

theorem scanFlat_per_176 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 176)))) = true := by decide

theorem scanFlat_per_177 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 177)))) = true := by decide

theorem scanFlat_per_178 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 178)))) = true := by decide

theorem scanFlat_per_179 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 179)))) = true := by decide

theorem scanFlat_per_180 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 180)))) = true := by decide

theorem scanFlat_per_181 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 181)))) = true := by decide

theorem scanFlat_per_182 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 182)))) = true := by decide

theorem scanFlat_per_183 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 183)))) = true := by decide

theorem scanFlat_per_184 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 184)))) = true := by decide

theorem scanFlat_per_185 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 185)))) = true := by decide

theorem scanFlat_per_186 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 186)))) = true := by decide

theorem scanFlat_per_187 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 187)))) = true := by decide

theorem scanFlat_per_188 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 188)))) = true := by decide

theorem scanFlat_per_189 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 189)))) = true := by decide

end B5Q
