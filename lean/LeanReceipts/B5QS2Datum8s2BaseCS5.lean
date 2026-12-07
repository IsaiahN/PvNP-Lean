import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- B5QS2Datum8s2BaseCR1dx: the LADDER's rung decides 1d (the churn-bounded split) (the chunked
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

theorem baseRungS_25 : (((orPairs8s2.drop 79000).take 79200).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_26 : (((orPairs8s2.drop 79200).take 79400).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_27 : (((orPairs8s2.drop 79400).take 79600).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_28 : (((orPairs8s2.drop 79600).take 79800).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_29 : (((orPairs8s2.drop 79800).take 80000).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide


end B5Q
