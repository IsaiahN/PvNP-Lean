import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseCR1: the LADDER's rung decides 1b (the churn-bounded split) (the chunked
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


end B5Q
