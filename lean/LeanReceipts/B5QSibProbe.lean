import LeanReceipts.Block5qBase
import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/- B5QSibProbe: the sibling windows' construction probe (W3's cheapest
instrument first). The #eval constructs the 8s2 rest class in the kernel
(88,804 generated OR-pairs) and counts the distinct signature rows (the
evals at the eight cert points + p8) - the memory/time profile decides the
8s2 coverage route, and the distinct rows are the fire-set groups' raw
material. NO P VS NP CLAIM. -/

namespace B5Q

open B5F B5J B5L Step

/-- The signature row at the 8s2 window: the OR-circuit's outputs at the
eight certificate points + the entering point p8. -/
def sigRow8s2 (r : Ac0Rich) : List Bool :=
  cert8s2.map (fun a => evalRich r a) ++ [evalRich r p8]

#eval (restClass8s2.map sigRow8s2).eraseDups.length

end B5Q
