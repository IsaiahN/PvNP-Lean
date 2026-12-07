import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Scan8s2
import LeanReceipts.B5QS2Scan8s2Fixed2

/- B5QCensusGenProbe: the census-generator mint's DECIDE-COST PROBE
(native #evals only, zero decides, zero theorems). The question the mint's
shape hangs on: is there a SINGLE gate-level fact - a cert slot m with
label true such that every p8-silent census row is slot-m-silent - that
carries the corrected scan's pair lemma STRUCTURALLY over the generated
family (the 88804-pair product never decided)? NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The i-th census row (the mint's row accessor). -/
def censusRowAt (i : Nat) : List Bool := censusRow8s2 (atG censusClass8 i)

/-! #### the shapes -/

#eval censusClass8.length          -- expect 298
#eval headGroups8s2.length         -- expect 154
#eval restGroups8s2.length         -- expect 88804

/-! #### the p8-silence structure of the census rows -/

-- the p8-silent census-row indices
#eval (List.range 298).filter (fun i => !((censusRowAt i).getD 15 false))

-- the label-true slots (expect [0,2,4,5,6,7,8,9,10,13])
#eval (List.range 15).filter (fun k => atB certLab8s2 k)

-- per slot 0..14: does every p8-silent row sit silent at that slot?
-- (true at slot m with label true = the magic slot)
#eval (List.range 15).map (fun k =>
  ((List.range 298).all (fun i =>
    (censusRowAt i).getD 15 false || !((censusRowAt i).getD k false))))

-- the magic-slot candidates: label-true AND every p8-silent row silent there
#eval ((List.range 15).filter (fun k => atB certLab8s2 k)).filter (fun k =>
  ((List.range 298).all (fun i =>
    (censusRowAt i).getD 15 false || !((censusRowAt i).getD k false))))

-- the vacuity check: slots where EVERY census row is silent (if any with
-- label true, the corrected scan is vacuous over the census domain)
#eval (List.range 15).filter (fun k =>
  ((List.range 298).all (fun i => !((censusRowAt i).getD k false))))

/-! #### the corrected scan's pair count over the census product (re-bank) -/

-- the cert-compatible, jointly-slot-15-silent pairs (expect 0)
#eval ((List.range 298).flatMap (fun i =>
  (List.range 298).map (fun j =>
    ((List.range 15).all (fun k =>
        ((censusRowAt i).getD k false || (censusRowAt j).getD k false)
          == atB certLab8s2 k))
    && !((censusRowAt i).getD 15 false || (censusRowAt j).getD 15 false)))).countP id

/-! #### the gate-fact decide's cost preview (the Bool the mint would decide) -/

-- slot 8 candidate (the tauto probe's slot)
#eval (List.range 298).all (fun i =>
  (censusRowAt i).getD 15 false || !((censusRowAt i).getD 8 false))

end B5Q
