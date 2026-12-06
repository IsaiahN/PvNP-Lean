import LeanReceipts.B5QDataDefsAll

/- Scratch8s2Probe: the 8s2 window's semantic probes. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

-- the p8-silent census gates' count (the datum's crux: the datum holds iff
-- at most 2 census gates are silent at p8, since every pair is cert-correct
-- per resist8s2_l1_true and the pair fires iff one of its three gates fires)
#eval (censusClass8.filter (fun g => !(midEvalR g p8))).length

-- the dodging-triple probe: true = a dodging pair EXISTS (the datum FALSE)
def silentTripleProbe : Bool :=
  (List.range censusClass8.length).any (fun h =>
    (List.range censusClass8.length).any (fun i =>
      (List.range censusClass8.length).any (fun j =>
        (!(midEvalR (atG censusClass8 h) p8) &&
         !(midEvalR (atG censusClass8 i) p8) &&
         !(midEvalR (atG censusClass8 j) p8)))))

#eval silentTripleProbe

-- sanity: the banked l1 resistance (the census gates' own 15-point correctness)
#eval resist8s2_l1

end B5Q
