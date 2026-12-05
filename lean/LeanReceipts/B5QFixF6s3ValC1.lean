import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixF6s3ValC1: the chunk decides for F6s3_valid, group 1.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4v3_chunk_20000 : ((F6s3idx.drop 20000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_20500 : ((F6s3idx.drop 20500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_21000 : ((F6s3idx.drop 21000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_21500 : ((F6s3idx.drop 21500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_22000 : ((F6s3idx.drop 22000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_22500 : ((F6s3idx.drop 22500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_23000 : ((F6s3idx.drop 23000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_23500 : ((F6s3idx.drop 23500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_24000 : ((F6s3idx.drop 24000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_24500 : ((F6s3idx.drop 24500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_25000 : ((F6s3idx.drop 25000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_25500 : ((F6s3idx.drop 25500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_26000 : ((F6s3idx.drop 26000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_26500 : ((F6s3idx.drop 26500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_27000 : ((F6s3idx.drop 27000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_27500 : ((F6s3idx.drop 27500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_28000 : ((F6s3idx.drop 28000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_28500 : ((F6s3idx.drop 28500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_29000 : ((F6s3idx.drop 29000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_29500 : ((F6s3idx.drop 29500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_30000 : ((F6s3idx.drop 30000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_30500 : ((F6s3idx.drop 30500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_31000 : ((F6s3idx.drop 31000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_31500 : ((F6s3idx.drop 31500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_32000 : ((F6s3idx.drop 32000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_32500 : ((F6s3idx.drop 32500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_33000 : ((F6s3idx.drop 33000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_33500 : ((F6s3idx.drop 33500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_34000 : ((F6s3idx.drop 34000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_34500 : ((F6s3idx.drop 34500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_35000 : ((F6s3idx.drop 35000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_35500 : ((F6s3idx.drop 35500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_36000 : ((F6s3idx.drop 36000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_36500 : ((F6s3idx.drop 36500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_37000 : ((F6s3idx.drop 37000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_37500 : ((F6s3idx.drop 37500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_38000 : ((F6s3idx.drop 38000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_38500 : ((F6s3idx.drop 38500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_39000 : ((F6s3idx.drop 39000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_39500 : ((F6s3idx.drop 39500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

end B5Q
