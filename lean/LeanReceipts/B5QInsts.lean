import LeanReceipts.B5QDataDefsAll

-- B5QInsts: THE ONE COPY of the Inhabited instances in the whole closure
-- (the getD fallback element; MidRich's invariant tt.length = 2^wires.length
-- forces tt = [false] for wires = []).
namespace B5Q

instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

end B5Q
