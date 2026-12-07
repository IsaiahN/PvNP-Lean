import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat7: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_266 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 266)))) = true := by decide

theorem scanFlat_per_267 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 267)))) = true := by decide

theorem scanFlat_per_268 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 268)))) = true := by decide

theorem scanFlat_per_269 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 269)))) = true := by decide

theorem scanFlat_per_270 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 270)))) = true := by decide

theorem scanFlat_per_271 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 271)))) = true := by decide

theorem scanFlat_per_272 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 272)))) = true := by decide

theorem scanFlat_per_273 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 273)))) = true := by decide

theorem scanFlat_per_274 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 274)))) = true := by decide

theorem scanFlat_per_275 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 275)))) = true := by decide

theorem scanFlat_per_276 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 276)))) = true := by decide

theorem scanFlat_per_277 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 277)))) = true := by decide

theorem scanFlat_per_278 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 278)))) = true := by decide

theorem scanFlat_per_279 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 279)))) = true := by decide

theorem scanFlat_per_280 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 280)))) = true := by decide

theorem scanFlat_per_281 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 281)))) = true := by decide

theorem scanFlat_per_282 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 282)))) = true := by decide

theorem scanFlat_per_283 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 283)))) = true := by decide

theorem scanFlat_per_284 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 284)))) = true := by decide

theorem scanFlat_per_285 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 285)))) = true := by decide

theorem scanFlat_per_286 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 286)))) = true := by decide

theorem scanFlat_per_287 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 287)))) = true := by decide

theorem scanFlat_per_288 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 288)))) = true := by decide

theorem scanFlat_per_289 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 289)))) = true := by decide

theorem scanFlat_per_290 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 290)))) = true := by decide

theorem scanFlat_per_291 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 291)))) = true := by decide

theorem scanFlat_per_292 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 292)))) = true := by decide

theorem scanFlat_per_293 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 293)))) = true := by decide

theorem scanFlat_per_294 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 294)))) = true := by decide

theorem scanFlat_per_295 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 295)))) = true := by decide

theorem scanFlat_per_296 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 296)))) = true := by decide

theorem scanFlat_per_297 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 297)))) = true := by decide

end B5Q
