import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra
import LeanReceipts.B5QS2Datum8s2BaseCLit

/- BaseCTailProbe: the tail-divergence probe (the kernel's counterexample
at slice [74200,74400) vs the interpreter's dump). Dumps the slice, its
removeAll result and its dedup; NO kernel decides. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

#eval do
  let sl : List (List Bool) := (orPairs8s2.drop 74200).take 200
  IO.FS.writeFile (System.FilePath.mk "tailSlice74200.txt")
    (String.intercalate "\n" (sl.map (fun r => String.intercalate " " (List.map toString r))))
  let rem : List (List Bool) := sl.removeAll (restRows8s2D.take 1717)
  let ded : List (List Bool) := rem.eraseDups
  IO.println ("slice len " ++ toString sl.length ++ " rem len " ++ toString rem.length ++ " ded len " ++ toString ded.length)
  IO.FS.writeFile (System.FilePath.mk "tailRem74200.txt")
    (String.intercalate "\n" (rem.map (fun r => String.intercalate " " (List.map toString r))))

end B5Q
