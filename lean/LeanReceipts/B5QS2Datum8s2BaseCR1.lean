import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseCR1: the LADDER's rung decides 1-40 (the chunked
recovery's dedup layer, wave R). Each rung decides ONE 2000-row slice of
the banked literal: the slice with the globally-duplicate rows removed
(the removal list is the DEDUPED bank prefix - bounded, unlike the
killed whole-dedup decide) deduplicates to the corresponding slice of
the banked 1720-row bank (the first-occurrence arithmetic's
python-computed indices). NO decide touches the whole 88804-row dedup.
NO P VS NP CLAIM. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

theorem baseRung_1 : (((orPairs8s2.drop 0).take 2000).removeAll (restRows8s2D.take 0)).eraseDups = (restRows8s2D.drop 0).take 333 := by decide

theorem baseRung_2 : (((orPairs8s2.drop 2000).take 2000).removeAll (restRows8s2D.take 333)).eraseDups = (restRows8s2D.drop 333).take 306 := by decide

theorem baseRung_3 : (((orPairs8s2.drop 4000).take 2000).removeAll (restRows8s2D.take 639)).eraseDups = (restRows8s2D.drop 639).take 189 := by decide

theorem baseRung_4 : (((orPairs8s2.drop 6000).take 2000).removeAll (restRows8s2D.take 828)).eraseDups = (restRows8s2D.drop 828).take 144 := by decide

theorem baseRung_5 : (((orPairs8s2.drop 8000).take 2000).removeAll (restRows8s2D.take 972)).eraseDups = (restRows8s2D.drop 972).take 84 := by decide

theorem baseRung_6 : (((orPairs8s2.drop 10000).take 2000).removeAll (restRows8s2D.take 1056)).eraseDups = (restRows8s2D.drop 1056).take 62 := by decide

theorem baseRung_7 : (((orPairs8s2.drop 12000).take 2000).removeAll (restRows8s2D.take 1118)).eraseDups = (restRows8s2D.drop 1118).take 83 := by decide

theorem baseRung_8 : (((orPairs8s2.drop 14000).take 2000).removeAll (restRows8s2D.take 1201)).eraseDups = (restRows8s2D.drop 1201).take 11 := by decide

theorem baseRung_9 : (((orPairs8s2.drop 16000).take 2000).removeAll (restRows8s2D.take 1212)).eraseDups = (restRows8s2D.drop 1212).take 40 := by decide

theorem baseRung_10 : (((orPairs8s2.drop 18000).take 2000).removeAll (restRows8s2D.take 1252)).eraseDups = (restRows8s2D.drop 1252).take 31 := by decide

theorem baseRung_11 : (((orPairs8s2.drop 20000).take 2000).removeAll (restRows8s2D.take 1283)).eraseDups = (restRows8s2D.drop 1283).take 12 := by decide

theorem baseRung_12 : (((orPairs8s2.drop 22000).take 2000).removeAll (restRows8s2D.take 1295)).eraseDups = (restRows8s2D.drop 1295).take 87 := by decide

theorem baseRung_13 : (((orPairs8s2.drop 24000).take 2000).removeAll (restRows8s2D.take 1382)).eraseDups = (restRows8s2D.drop 1382).take 44 := by decide

theorem baseRung_14 : (((orPairs8s2.drop 26000).take 2000).removeAll (restRows8s2D.take 1426)).eraseDups = (restRows8s2D.drop 1426).take 25 := by decide

theorem baseRung_15 : (((orPairs8s2.drop 28000).take 2000).removeAll (restRows8s2D.take 1451)).eraseDups = (restRows8s2D.drop 1451).take 44 := by decide

theorem baseRung_16 : (((orPairs8s2.drop 30000).take 2000).removeAll (restRows8s2D.take 1495)).eraseDups = (restRows8s2D.drop 1495).take 29 := by decide

theorem baseRung_17 : (((orPairs8s2.drop 32000).take 2000).removeAll (restRows8s2D.take 1524)).eraseDups = (restRows8s2D.drop 1524).take 13 := by decide

theorem baseRung_18 : (((orPairs8s2.drop 34000).take 2000).removeAll (restRows8s2D.take 1537)).eraseDups = (restRows8s2D.drop 1537).take 15 := by decide

theorem baseRung_19 : (((orPairs8s2.drop 36000).take 2000).removeAll (restRows8s2D.take 1552)).eraseDups = (restRows8s2D.drop 1552).take 38 := by decide

theorem baseRung_20 : (((orPairs8s2.drop 38000).take 2000).removeAll (restRows8s2D.take 1590)).eraseDups = (restRows8s2D.drop 1590).take 37 := by decide

theorem baseRung_21 : (((orPairs8s2.drop 40000).take 2000).removeAll (restRows8s2D.take 1627)).eraseDups = (restRows8s2D.drop 1627).take 15 := by decide

theorem baseRung_22 : (((orPairs8s2.drop 42000).take 2000).removeAll (restRows8s2D.take 1642)).eraseDups = (restRows8s2D.drop 1642).take 21 := by decide

theorem baseRung_23 : (((orPairs8s2.drop 44000).take 2000).removeAll (restRows8s2D.take 1663)).eraseDups = (restRows8s2D.drop 1663).take 10 := by decide

theorem baseRung_24 : (((orPairs8s2.drop 46000).take 2000).removeAll (restRows8s2D.take 1673)).eraseDups = (restRows8s2D.drop 1673).take 2 := by decide

theorem baseRung_25 : (((orPairs8s2.drop 48000).take 2000).removeAll (restRows8s2D.take 1675)).eraseDups = (restRows8s2D.drop 1675).take 1 := by decide

theorem baseRung_26 : (((orPairs8s2.drop 50000).take 2000).removeAll (restRows8s2D.take 1676)).eraseDups = (restRows8s2D.drop 1676).take 0 := by decide

theorem baseRung_27 : (((orPairs8s2.drop 52000).take 2000).removeAll (restRows8s2D.take 1676)).eraseDups = (restRows8s2D.drop 1676).take 0 := by decide

theorem baseRung_28 : (((orPairs8s2.drop 54000).take 2000).removeAll (restRows8s2D.take 1676)).eraseDups = (restRows8s2D.drop 1676).take 0 := by decide

theorem baseRung_29 : (((orPairs8s2.drop 56000).take 2000).removeAll (restRows8s2D.take 1676)).eraseDups = (restRows8s2D.drop 1676).take 0 := by decide

theorem baseRung_30 : (((orPairs8s2.drop 58000).take 2000).removeAll (restRows8s2D.take 1676)).eraseDups = (restRows8s2D.drop 1676).take 26 := by decide

theorem baseRung_31 : (((orPairs8s2.drop 60000).take 2000).removeAll (restRows8s2D.take 1702)).eraseDups = (restRows8s2D.drop 1702).take 1 := by decide

theorem baseRung_32 : (((orPairs8s2.drop 62000).take 2000).removeAll (restRows8s2D.take 1703)).eraseDups = (restRows8s2D.drop 1703).take 1 := by decide

theorem baseRung_33 : (((orPairs8s2.drop 64000).take 2000).removeAll (restRows8s2D.take 1704)).eraseDups = (restRows8s2D.drop 1704).take 11 := by decide

theorem baseRung_34 : (((orPairs8s2.drop 66000).take 2000).removeAll (restRows8s2D.take 1715)).eraseDups = (restRows8s2D.drop 1715).take 0 := by decide

theorem baseRung_35 : (((orPairs8s2.drop 68000).take 2000).removeAll (restRows8s2D.take 1715)).eraseDups = (restRows8s2D.drop 1715).take 2 := by decide

theorem baseRung_36 : (((orPairs8s2.drop 70000).take 2000).removeAll (restRows8s2D.take 1717)).eraseDups = (restRows8s2D.drop 1717).take 0 := by decide

theorem baseRung_37 : (((orPairs8s2.drop 72000).take 2000).removeAll (restRows8s2D.take 1717)).eraseDups = (restRows8s2D.drop 1717).take 0 := by decide

theorem baseRung_38 : (((orPairs8s2.drop 74000).take 2000).removeAll (restRows8s2D.take 1717)).eraseDups = (restRows8s2D.drop 1717).take 3 := by decide

theorem baseRung_39 : (((orPairs8s2.drop 76000).take 2000).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRung_40 : (((orPairs8s2.drop 78000).take 2000).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide


end B5Q
