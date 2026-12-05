import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixF6s3ValC2: the chunk decides for F6s3_valid, group 2.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4v3_chunk_40000 : ((F6s3idx.drop 40000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_40500 : ((F6s3idx.drop 40500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_41000 : ((F6s3idx.drop 41000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_41500 : ((F6s3idx.drop 41500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_42000 : ((F6s3idx.drop 42000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_42500 : ((F6s3idx.drop 42500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_43000 : ((F6s3idx.drop 43000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_43500 : ((F6s3idx.drop 43500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_44000 : ((F6s3idx.drop 44000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_44500 : ((F6s3idx.drop 44500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_45000 : ((F6s3idx.drop 45000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_45500 : ((F6s3idx.drop 45500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_46000 : ((F6s3idx.drop 46000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_46500 : ((F6s3idx.drop 46500).take 292).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

end B5Q
