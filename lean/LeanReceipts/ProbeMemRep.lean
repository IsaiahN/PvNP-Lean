import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll

#check @List.mem_replicate
#check @List.mem_append
example (g' : MidRich) (hg' : g' ∈ [g'.some] ++ List.replicate 3 g'.some) :
    g' = g'.some := by
  sorry
