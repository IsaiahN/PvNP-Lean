import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseCR1: the LADDER's rung decides 1 (the churn-bounded split) (the chunked
recovery's dedup layer, wave R). Each rung decides ONE 2000-row slice of
the OR-closure (the definition, direct - no whole-list decide): the
slice with the globally-duplicate rows removed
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


end B5Q
