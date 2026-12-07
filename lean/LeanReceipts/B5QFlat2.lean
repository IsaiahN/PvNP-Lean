import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat2: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_76 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 76)))) = true := by decide

theorem scanFlat_per_77 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 77)))) = true := by decide

theorem scanFlat_per_78 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 78)))) = true := by decide

theorem scanFlat_per_79 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 79)))) = true := by decide

theorem scanFlat_per_80 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 80)))) = true := by decide

theorem scanFlat_per_81 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 81)))) = true := by decide

theorem scanFlat_per_82 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 82)))) = true := by decide

theorem scanFlat_per_83 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 83)))) = true := by decide

theorem scanFlat_per_84 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 84)))) = true := by decide

theorem scanFlat_per_85 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 85)))) = true := by decide

theorem scanFlat_per_86 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 86)))) = true := by decide

theorem scanFlat_per_87 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 87)))) = true := by decide

theorem scanFlat_per_88 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 88)))) = true := by decide

theorem scanFlat_per_89 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 89)))) = true := by decide

theorem scanFlat_per_90 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 90)))) = true := by decide

theorem scanFlat_per_91 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 91)))) = true := by decide

theorem scanFlat_per_92 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 92)))) = true := by decide

theorem scanFlat_per_93 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 93)))) = true := by decide

theorem scanFlat_per_94 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 94)))) = true := by decide

theorem scanFlat_per_95 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 95)))) = true := by decide

theorem scanFlat_per_96 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 96)))) = true := by decide

theorem scanFlat_per_97 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 97)))) = true := by decide

theorem scanFlat_per_98 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 98)))) = true := by decide

theorem scanFlat_per_99 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 99)))) = true := by decide

theorem scanFlat_per_100 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 100)))) = true := by decide

theorem scanFlat_per_101 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 101)))) = true := by decide

theorem scanFlat_per_102 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 102)))) = true := by decide

theorem scanFlat_per_103 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 103)))) = true := by decide

theorem scanFlat_per_104 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 104)))) = true := by decide

theorem scanFlat_per_105 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 105)))) = true := by decide

theorem scanFlat_per_106 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 106)))) = true := by decide

theorem scanFlat_per_107 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 107)))) = true := by decide

theorem scanFlat_per_108 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 108)))) = true := by decide

theorem scanFlat_per_109 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 109)))) = true := by decide

theorem scanFlat_per_110 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 110)))) = true := by decide

theorem scanFlat_per_111 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 111)))) = true := by decide

theorem scanFlat_per_112 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 112)))) = true := by decide

theorem scanFlat_per_113 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 113)))) = true := by decide

end B5Q
