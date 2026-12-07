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

theorem baseRungS_10 : (((orPairs8s2.drop 76000).take 76200).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_11 : (((orPairs8s2.drop 76200).take 76400).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_12 : (((orPairs8s2.drop 76400).take 76600).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_13 : (((orPairs8s2.drop 76600).take 76800).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide

theorem baseRungS_14 : (((orPairs8s2.drop 76800).take 77000).removeAll (restRows8s2D.take 1720)).eraseDups = (restRows8s2D.drop 1720).take 0 := by decide


end B5Q
