import LeanReceipts.Block2

open Dual

-- The §9 axiom check. Expected: standard axioms only
-- (propext, Classical.choice, Quot.sound) - sorryAx must appear NOWHERE
-- in the §9 theorems (the two standing sorries are §4-era, untouched).

#print axioms stall_failure_explained_pairing
#print axioms pairRank_flat
#print axioms dualMass_flat
#print axioms pairRank_noCycle
#print axioms stallAntiMultHyp_pairForest
#print axioms pairLeaf_rise_zero
#print axioms pairRank_charge_bound
#print axioms exists_other_covered_pos
#print axioms loadW_single_of_others_zero
#print axioms exists_min_rank
#print axioms ne_of_nodup_map
#print axioms stall_failure_explained_antiMult
