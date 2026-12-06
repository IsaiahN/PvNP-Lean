import LeanReceipts.B5QS2Scan8s3

/- B5QS2Scan8s3Probe: the bytecode probe for the 8s3 scan's truth. The
closure sizes + the falsifier's test decide the route (witness vs
reduction) BEFORE any kernel decide. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

#eval headGroups8s3.length
#eval silRows9.length
#eval clo2.length
#eval clo3.length
#eval clo4.length
#eval bad4
#eval (certLab8s3.take 8, labPat9.length, (labPat9.getD 8 false))

end B5Q
