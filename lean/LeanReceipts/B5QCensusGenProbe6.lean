import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra

/- B5QCensusGenProbe6: the RESIDUAL choice-source pinpoint in the
generated=landed bridge (the only root theorem still carrying
Classical.choice: censusGenRows297_sub_headGroups). The candidates: the
landed getD_mem/mem_atG, List.mem_map.mpr, List.mem_eraseDups.mpr,
omega. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

#print axioms B5Q.getD_mem
#print axioms B5Q.mem_getD
#print axioms B5Q.mem_atG

theorem memMapMprProbe (l : List MidRich) (g : MidRich) (hg : g ∈ l) :
    censusRow8s2 g ∈ l.map censusRow8s2 := List.mem_map.mpr ⟨g, hg, rfl⟩

theorem memEraseMprProbe (l : List (List Bool)) (x : List Bool) (h : x ∈ l) :
    x ∈ l.eraseDups := List.mem_eraseDups.mpr h

theorem memEraseMpProbe (l : List (List Bool)) (x : List Bool) (h : x ∈ l.eraseDups) :
    x ∈ l := List.mem_eraseDups.mp h

theorem omegaProbe (a b : Nat) (h : a ≤ b) : a < b + 1 := by omega

#print axioms memMapMprProbe
#print axioms memEraseMprProbe
#print axioms memEraseMpProbe
#print axioms omegaProbe

end B5Q
