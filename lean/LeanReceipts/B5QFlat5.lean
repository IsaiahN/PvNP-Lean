import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat5: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_190 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 190)))) = true := by decide

theorem scanFlat_per_191 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 191)))) = true := by decide

theorem scanFlat_per_192 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 192)))) = true := by decide

theorem scanFlat_per_193 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 193)))) = true := by decide

theorem scanFlat_per_194 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 194)))) = true := by decide

theorem scanFlat_per_195 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 195)))) = true := by decide

theorem scanFlat_per_196 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 196)))) = true := by decide

theorem scanFlat_per_197 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 197)))) = true := by decide

theorem scanFlat_per_198 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 198)))) = true := by decide

theorem scanFlat_per_199 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 199)))) = true := by decide

theorem scanFlat_per_200 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 200)))) = true := by decide

theorem scanFlat_per_201 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 201)))) = true := by decide

theorem scanFlat_per_202 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 202)))) = true := by decide

theorem scanFlat_per_203 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 203)))) = true := by decide

theorem scanFlat_per_204 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 204)))) = true := by decide

theorem scanFlat_per_205 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 205)))) = true := by decide

theorem scanFlat_per_206 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 206)))) = true := by decide

theorem scanFlat_per_207 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 207)))) = true := by decide

theorem scanFlat_per_208 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 208)))) = true := by decide

theorem scanFlat_per_209 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 209)))) = true := by decide

theorem scanFlat_per_210 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 210)))) = true := by decide

theorem scanFlat_per_211 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 211)))) = true := by decide

theorem scanFlat_per_212 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 212)))) = true := by decide

theorem scanFlat_per_213 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 213)))) = true := by decide

theorem scanFlat_per_214 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 214)))) = true := by decide

theorem scanFlat_per_215 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 215)))) = true := by decide

theorem scanFlat_per_216 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 216)))) = true := by decide

theorem scanFlat_per_217 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 217)))) = true := by decide

theorem scanFlat_per_218 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 218)))) = true := by decide

theorem scanFlat_per_219 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 219)))) = true := by decide

theorem scanFlat_per_220 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 220)))) = true := by decide

theorem scanFlat_per_221 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 221)))) = true := by decide

theorem scanFlat_per_222 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 222)))) = true := by decide

theorem scanFlat_per_223 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 223)))) = true := by decide

theorem scanFlat_per_224 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 224)))) = true := by decide

theorem scanFlat_per_225 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 225)))) = true := by decide

theorem scanFlat_per_226 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 226)))) = true := by decide

theorem scanFlat_per_227 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 227)))) = true := by decide

end B5Q
