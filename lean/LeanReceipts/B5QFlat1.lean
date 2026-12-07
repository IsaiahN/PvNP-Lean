import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2Prep

/- B5QFlat1: the flat-product scan tables (the corrected 15-point scan's
per-head decides over the FULL 88,804-row flat product - no eraseDups
anywhere, the duplicates are harmless for List.all; the bool-compare
decide class, the probe-measured ~4 min each). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 5000000

theorem scanFlat_per_38 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 38)))) = true := by decide

theorem scanFlat_per_39 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 39)))) = true := by decide

theorem scanFlat_per_40 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 40)))) = true := by decide

theorem scanFlat_per_41 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 41)))) = true := by decide

theorem scanFlat_per_42 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 42)))) = true := by decide

theorem scanFlat_per_43 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 43)))) = true := by decide

theorem scanFlat_per_44 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 44)))) = true := by decide

theorem scanFlat_per_45 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 45)))) = true := by decide

theorem scanFlat_per_46 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 46)))) = true := by decide

theorem scanFlat_per_47 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 47)))) = true := by decide

theorem scanFlat_per_48 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 48)))) = true := by decide

theorem scanFlat_per_49 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 49)))) = true := by decide

theorem scanFlat_per_50 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 50)))) = true := by decide

theorem scanFlat_per_51 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 51)))) = true := by decide

theorem scanFlat_per_52 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 52)))) = true := by decide

theorem scanFlat_per_53 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 53)))) = true := by decide

theorem scanFlat_per_54 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 54)))) = true := by decide

theorem scanFlat_per_55 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 55)))) = true := by decide

theorem scanFlat_per_56 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 56)))) = true := by decide

theorem scanFlat_per_57 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 57)))) = true := by decide

theorem scanFlat_per_58 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 58)))) = true := by decide

theorem scanFlat_per_59 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 59)))) = true := by decide

theorem scanFlat_per_60 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 60)))) = true := by decide

theorem scanFlat_per_61 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 61)))) = true := by decide

theorem scanFlat_per_62 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 62)))) = true := by decide

theorem scanFlat_per_63 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 63)))) = true := by decide

theorem scanFlat_per_64 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 64)))) = true := by decide

theorem scanFlat_per_65 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 65)))) = true := by decide

theorem scanFlat_per_66 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 66)))) = true := by decide

theorem scanFlat_per_67 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 67)))) = true := by decide

theorem scanFlat_per_68 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 68)))) = true := by decide

theorem scanFlat_per_69 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 69)))) = true := by decide

theorem scanFlat_per_70 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 70)))) = true := by decide

theorem scanFlat_per_71 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 71)))) = true := by decide

theorem scanFlat_per_72 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 72)))) = true := by decide

theorem scanFlat_per_73 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 73)))) = true := by decide

theorem scanFlat_per_74 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 74)))) = true := by decide

theorem scanFlat_per_75 : (orPairs8s2.all (scanPred8s2p (censusRow8s2 (atG censusClass8 75)))) = true := by decide

end B5Q
