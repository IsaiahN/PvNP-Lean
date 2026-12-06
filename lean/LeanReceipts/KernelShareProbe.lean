import LeanReceipts.Block5qBase

/- Kernel-sharing probe: does the kernel re-evaluate a referenced
constant at every occurrence (no whnf cache) or share it? e2 references
`base` 3000 times; base costs ~3000 steps to rebuild. No-cache => ~9M
steps (minutes); cache => seconds. -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

def base : List Nat := (List.range 3000).map (fun i => i + i * i)

def e1 : Bool := base.foldr (fun _ acc => acc) true

def e2 : Bool := (List.range 3000).all (fun i => base.getD i 0 == i + i * i)

theorem e1_true : e1 = true := by decide

theorem e2_true : e2 = true := by decide

end B5Q
