import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat6: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_228 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 228)))) = true := by decide

theorem scanFlat_per_229 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 229)))) = true := by decide

theorem scanFlat_per_230 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 230)))) = true := by decide

theorem scanFlat_per_231 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 231)))) = true := by decide

theorem scanFlat_per_232 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 232)))) = true := by decide

theorem scanFlat_per_233 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 233)))) = true := by decide

theorem scanFlat_per_234 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 234)))) = true := by decide

theorem scanFlat_per_235 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 235)))) = true := by decide

theorem scanFlat_per_236 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 236)))) = true := by decide

theorem scanFlat_per_237 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 237)))) = true := by decide

theorem scanFlat_per_238 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 238)))) = true := by decide

theorem scanFlat_per_239 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 239)))) = true := by decide

theorem scanFlat_per_240 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 240)))) = true := by decide

theorem scanFlat_per_241 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 241)))) = true := by decide

theorem scanFlat_per_242 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 242)))) = true := by decide

theorem scanFlat_per_243 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 243)))) = true := by decide

theorem scanFlat_per_244 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 244)))) = true := by decide

theorem scanFlat_per_245 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 245)))) = true := by decide

theorem scanFlat_per_246 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 246)))) = true := by decide

theorem scanFlat_per_247 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 247)))) = true := by decide

theorem scanFlat_per_248 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 248)))) = true := by decide

theorem scanFlat_per_249 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 249)))) = true := by decide

theorem scanFlat_per_250 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 250)))) = true := by decide

theorem scanFlat_per_251 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 251)))) = true := by decide

theorem scanFlat_per_252 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 252)))) = true := by decide

theorem scanFlat_per_253 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 253)))) = true := by decide

theorem scanFlat_per_254 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 254)))) = true := by decide

theorem scanFlat_per_255 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 255)))) = true := by decide

theorem scanFlat_per_256 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 256)))) = true := by decide

theorem scanFlat_per_257 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 257)))) = true := by decide

theorem scanFlat_per_258 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 258)))) = true := by decide

theorem scanFlat_per_259 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 259)))) = true := by decide

theorem scanFlat_per_260 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 260)))) = true := by decide

theorem scanFlat_per_261 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 261)))) = true := by decide

theorem scanFlat_per_262 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 262)))) = true := by decide

theorem scanFlat_per_263 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 263)))) = true := by decide

theorem scanFlat_per_264 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 264)))) = true := by decide

theorem scanFlat_per_265 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 265)))) = true := by decide

end B5Q
