import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

-- B5QFixF6s3ValC0: the chunk decides for F6s3_valid, group 0.

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4v3_chunk_0 : ((F6s3idx.drop 0).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_500 : ((F6s3idx.drop 500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_1000 : ((F6s3idx.drop 1000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_1500 : ((F6s3idx.drop 1500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_2000 : ((F6s3idx.drop 2000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_2500 : ((F6s3idx.drop 2500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_3000 : ((F6s3idx.drop 3000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_3500 : ((F6s3idx.drop 3500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_4000 : ((F6s3idx.drop 4000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_4500 : ((F6s3idx.drop 4500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_5000 : ((F6s3idx.drop 5000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_5500 : ((F6s3idx.drop 5500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_6000 : ((F6s3idx.drop 6000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_6500 : ((F6s3idx.drop 6500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_7000 : ((F6s3idx.drop 7000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_7500 : ((F6s3idx.drop 7500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_8000 : ((F6s3idx.drop 8000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_8500 : ((F6s3idx.drop 8500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_9000 : ((F6s3idx.drop 9000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_9500 : ((F6s3idx.drop 9500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_10000 : ((F6s3idx.drop 10000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_10500 : ((F6s3idx.drop 10500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_11000 : ((F6s3idx.drop 11000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_11500 : ((F6s3idx.drop 11500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_12000 : ((F6s3idx.drop 12000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_12500 : ((F6s3idx.drop 12500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_13000 : ((F6s3idx.drop 13000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_13500 : ((F6s3idx.drop 13500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_14000 : ((F6s3idx.drop 14000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_14500 : ((F6s3idx.drop 14500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_15000 : ((F6s3idx.drop 15000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_15500 : ((F6s3idx.drop 15500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_16000 : ((F6s3idx.drop 16000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_16500 : ((F6s3idx.drop 16500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_17000 : ((F6s3idx.drop 17000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_17500 : ((F6s3idx.drop 17500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_18000 : ((F6s3idx.drop 18000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_18500 : ((F6s3idx.drop 18500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_19000 : ((F6s3idx.drop 19000).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

theorem v4v3_chunk_19500 : ((F6s3idx.drop 19500).take 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) = true := by decide

end B5Q
