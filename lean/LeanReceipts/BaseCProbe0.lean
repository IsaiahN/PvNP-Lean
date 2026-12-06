import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach
import LeanReceipts.B5QRowAlgebra

/- BaseCProbe0: the measurement probe for the Datum8s2BaseC recovery - the
interpreter-level costs (NO kernel decide): orPairs8s2's construction time,
its dedup's time, and the full 88804-row dump to disk (the literal's
ground-truth source). NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

#eval (do
  let t0 : Nat ← IO.monoNanosNow
  let n := orPairs8s2.length
  let t1 : Nat ← IO.monoNanosNow
  IO.println ("orPairs8s2.length " ++ toString n ++ " buildms " ++ toString ((t1 - t0) / 1000000) ++ " end " ++ toString t1) : IO Unit)

#eval (do
  let t0 : Nat ← IO.monoNanosNow
  let n := (orPairs8s2.eraseDups).length
  let t1 : Nat ← IO.monoNanosNow
  IO.println ("deduplength " ++ toString n ++ " dedupms " ++ toString ((t1 - t0) / 1000000) ++ " end " ++ toString t1) : IO Unit)

#eval (do
  let t0 : Nat ← IO.monoNanosNow
  let rows : List (List Bool) := orPairs8s2
  let txt := String.intercalate "\n" (rows.map (fun r => String.intercalate " " (List.map toString r)))
  IO.FS.writeFile (System.FilePath.mk "orPairs8s2Full.txt") txt
  let t1 : Nat ← IO.monoNanosNow
  IO.println ("probe0-dumped dumpms " ++ toString ((t1 - t0) / 1000000) ++ " end " ++ toString t1) : IO Unit)

end B5Q
