import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseCR1: the LADDER's rung decides 1c (the churn-bounded split) (the chunked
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


end B5Q
