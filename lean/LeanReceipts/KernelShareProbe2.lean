import LeanReceipts.Block5qBase

/- Kernel-sharing probe v2: base costs ~200k steps to rebuild; e2
references base 2000 times. No-cache => ~400M steps (minutes+);
cache/sharing => ~2M steps (seconds). -/

namespace B5Q

set_option maxHeartbeats 1000000000
set_option maxRecDepth 5000000

def base : List Nat :=
  (List.range 2000).map (fun i => (List.range 100).foldl (fun a j => a + j) i)

def f (i : Nat) : Nat := (List.range 100).foldl (fun a j => a + j) i

def e2 : Bool := (List.range 2000).all (fun i => base.getD i 0 == f i)

theorem e2_true : e2 = true := by decide

end B5Q
