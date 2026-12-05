import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

import LeanReceipts.B5QFixRestSig
import LeanReceipts.B5QFixF6s2Err
import LeanReceipts.B5QFixF6s2Snd
import LeanReceipts.B5QFixF6s3Err
import LeanReceipts.B5QFixF6s3Snd
import LeanReceipts.B5QFixF6s3Val

-- B5QFix: the umbrella - the family chain files.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩


end B5Q
