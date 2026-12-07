import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat0: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_0 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 0)))) = true := by decide

theorem scanFlat_per_1 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 1)))) = true := by decide

theorem scanFlat_per_2 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 2)))) = true := by decide

theorem scanFlat_per_3 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 3)))) = true := by decide

theorem scanFlat_per_4 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 4)))) = true := by decide

theorem scanFlat_per_5 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 5)))) = true := by decide

theorem scanFlat_per_6 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 6)))) = true := by decide

theorem scanFlat_per_7 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 7)))) = true := by decide

theorem scanFlat_per_8 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 8)))) = true := by decide

theorem scanFlat_per_9 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 9)))) = true := by decide

theorem scanFlat_per_10 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 10)))) = true := by decide

theorem scanFlat_per_11 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 11)))) = true := by decide

theorem scanFlat_per_12 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 12)))) = true := by decide

theorem scanFlat_per_13 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 13)))) = true := by decide

theorem scanFlat_per_14 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 14)))) = true := by decide

theorem scanFlat_per_15 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 15)))) = true := by decide

theorem scanFlat_per_16 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 16)))) = true := by decide

theorem scanFlat_per_17 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 17)))) = true := by decide

theorem scanFlat_per_18 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 18)))) = true := by decide

theorem scanFlat_per_19 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 19)))) = true := by decide

theorem scanFlat_per_20 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 20)))) = true := by decide

theorem scanFlat_per_21 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 21)))) = true := by decide

theorem scanFlat_per_22 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 22)))) = true := by decide

theorem scanFlat_per_23 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 23)))) = true := by decide

theorem scanFlat_per_24 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 24)))) = true := by decide

theorem scanFlat_per_25 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 25)))) = true := by decide

theorem scanFlat_per_26 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 26)))) = true := by decide

theorem scanFlat_per_27 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 27)))) = true := by decide

theorem scanFlat_per_28 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 28)))) = true := by decide

theorem scanFlat_per_29 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 29)))) = true := by decide

theorem scanFlat_per_30 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 30)))) = true := by decide

theorem scanFlat_per_31 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 31)))) = true := by decide

theorem scanFlat_per_32 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 32)))) = true := by decide

theorem scanFlat_per_33 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 33)))) = true := by decide

theorem scanFlat_per_34 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 34)))) = true := by decide

theorem scanFlat_per_35 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 35)))) = true := by decide

theorem scanFlat_per_36 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 36)))) = true := by decide

theorem scanFlat_per_37 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 37)))) = true := by decide

end B5Q
