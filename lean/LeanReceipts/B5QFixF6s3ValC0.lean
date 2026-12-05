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

theorem v4v3_chunk_0 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (0 + t) default)) = true := by decide

theorem v4v3_step_0 : forall j : Nat, 0 <= j -> j < 500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 0 500 v4v3_chunk_0

theorem v4v3_chunk_500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (500 + t) default)) = true := by decide

theorem v4v3_step_500 : forall j : Nat, 500 <= j -> j < 1000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 500 500 v4v3_chunk_500

theorem v4v3_chunk_1000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (1000 + t) default)) = true := by decide

theorem v4v3_step_1000 : forall j : Nat, 1000 <= j -> j < 1500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 1000 500 v4v3_chunk_1000

theorem v4v3_chunk_1500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (1500 + t) default)) = true := by decide

theorem v4v3_step_1500 : forall j : Nat, 1500 <= j -> j < 2000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 1500 500 v4v3_chunk_1500

theorem v4v3_chunk_2000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (2000 + t) default)) = true := by decide

theorem v4v3_step_2000 : forall j : Nat, 2000 <= j -> j < 2500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 2000 500 v4v3_chunk_2000

theorem v4v3_chunk_2500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (2500 + t) default)) = true := by decide

theorem v4v3_step_2500 : forall j : Nat, 2500 <= j -> j < 3000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 2500 500 v4v3_chunk_2500

theorem v4v3_chunk_3000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (3000 + t) default)) = true := by decide

theorem v4v3_step_3000 : forall j : Nat, 3000 <= j -> j < 3500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 3000 500 v4v3_chunk_3000

theorem v4v3_chunk_3500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (3500 + t) default)) = true := by decide

theorem v4v3_step_3500 : forall j : Nat, 3500 <= j -> j < 4000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 3500 500 v4v3_chunk_3500

theorem v4v3_chunk_4000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (4000 + t) default)) = true := by decide

theorem v4v3_step_4000 : forall j : Nat, 4000 <= j -> j < 4500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 4000 500 v4v3_chunk_4000

theorem v4v3_chunk_4500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (4500 + t) default)) = true := by decide

theorem v4v3_step_4500 : forall j : Nat, 4500 <= j -> j < 5000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 4500 500 v4v3_chunk_4500

theorem v4v3_chunk_5000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (5000 + t) default)) = true := by decide

theorem v4v3_step_5000 : forall j : Nat, 5000 <= j -> j < 5500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 5000 500 v4v3_chunk_5000

theorem v4v3_chunk_5500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (5500 + t) default)) = true := by decide

theorem v4v3_step_5500 : forall j : Nat, 5500 <= j -> j < 6000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 5500 500 v4v3_chunk_5500

theorem v4v3_chunk_6000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (6000 + t) default)) = true := by decide

theorem v4v3_step_6000 : forall j : Nat, 6000 <= j -> j < 6500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 6000 500 v4v3_chunk_6000

theorem v4v3_chunk_6500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (6500 + t) default)) = true := by decide

theorem v4v3_step_6500 : forall j : Nat, 6500 <= j -> j < 7000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 6500 500 v4v3_chunk_6500

theorem v4v3_chunk_7000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (7000 + t) default)) = true := by decide

theorem v4v3_step_7000 : forall j : Nat, 7000 <= j -> j < 7500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 7000 500 v4v3_chunk_7000

theorem v4v3_chunk_7500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (7500 + t) default)) = true := by decide

theorem v4v3_step_7500 : forall j : Nat, 7500 <= j -> j < 8000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 7500 500 v4v3_chunk_7500

theorem v4v3_chunk_8000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (8000 + t) default)) = true := by decide

theorem v4v3_step_8000 : forall j : Nat, 8000 <= j -> j < 8500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 8000 500 v4v3_chunk_8000

theorem v4v3_chunk_8500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (8500 + t) default)) = true := by decide

theorem v4v3_step_8500 : forall j : Nat, 8500 <= j -> j < 9000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 8500 500 v4v3_chunk_8500

theorem v4v3_chunk_9000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (9000 + t) default)) = true := by decide

theorem v4v3_step_9000 : forall j : Nat, 9000 <= j -> j < 9500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 9000 500 v4v3_chunk_9000

theorem v4v3_chunk_9500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (9500 + t) default)) = true := by decide

theorem v4v3_step_9500 : forall j : Nat, 9500 <= j -> j < 10000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 9500 500 v4v3_chunk_9500

theorem v4v3_chunk_10000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (10000 + t) default)) = true := by decide

theorem v4v3_step_10000 : forall j : Nat, 10000 <= j -> j < 10500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 10000 500 v4v3_chunk_10000

theorem v4v3_chunk_10500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (10500 + t) default)) = true := by decide

theorem v4v3_step_10500 : forall j : Nat, 10500 <= j -> j < 11000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 10500 500 v4v3_chunk_10500

theorem v4v3_chunk_11000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (11000 + t) default)) = true := by decide

theorem v4v3_step_11000 : forall j : Nat, 11000 <= j -> j < 11500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 11000 500 v4v3_chunk_11000

theorem v4v3_chunk_11500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (11500 + t) default)) = true := by decide

theorem v4v3_step_11500 : forall j : Nat, 11500 <= j -> j < 12000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 11500 500 v4v3_chunk_11500

theorem v4v3_chunk_12000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (12000 + t) default)) = true := by decide

theorem v4v3_step_12000 : forall j : Nat, 12000 <= j -> j < 12500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 12000 500 v4v3_chunk_12000

theorem v4v3_chunk_12500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (12500 + t) default)) = true := by decide

theorem v4v3_step_12500 : forall j : Nat, 12500 <= j -> j < 13000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 12500 500 v4v3_chunk_12500

theorem v4v3_chunk_13000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (13000 + t) default)) = true := by decide

theorem v4v3_step_13000 : forall j : Nat, 13000 <= j -> j < 13500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 13000 500 v4v3_chunk_13000

theorem v4v3_chunk_13500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (13500 + t) default)) = true := by decide

theorem v4v3_step_13500 : forall j : Nat, 13500 <= j -> j < 14000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 13500 500 v4v3_chunk_13500

theorem v4v3_chunk_14000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (14000 + t) default)) = true := by decide

theorem v4v3_step_14000 : forall j : Nat, 14000 <= j -> j < 14500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 14000 500 v4v3_chunk_14000

theorem v4v3_chunk_14500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (14500 + t) default)) = true := by decide

theorem v4v3_step_14500 : forall j : Nat, 14500 <= j -> j < 15000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 14500 500 v4v3_chunk_14500

theorem v4v3_chunk_15000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (15000 + t) default)) = true := by decide

theorem v4v3_step_15000 : forall j : Nat, 15000 <= j -> j < 15500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 15000 500 v4v3_chunk_15000

theorem v4v3_chunk_15500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (15500 + t) default)) = true := by decide

theorem v4v3_step_15500 : forall j : Nat, 15500 <= j -> j < 16000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 15500 500 v4v3_chunk_15500

theorem v4v3_chunk_16000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (16000 + t) default)) = true := by decide

theorem v4v3_step_16000 : forall j : Nat, 16000 <= j -> j < 16500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 16000 500 v4v3_chunk_16000

theorem v4v3_chunk_16500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (16500 + t) default)) = true := by decide

theorem v4v3_step_16500 : forall j : Nat, 16500 <= j -> j < 17000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 16500 500 v4v3_chunk_16500

theorem v4v3_chunk_17000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (17000 + t) default)) = true := by decide

theorem v4v3_step_17000 : forall j : Nat, 17000 <= j -> j < 17500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 17000 500 v4v3_chunk_17000

theorem v4v3_chunk_17500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (17500 + t) default)) = true := by decide

theorem v4v3_step_17500 : forall j : Nat, 17500 <= j -> j < 18000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 17500 500 v4v3_chunk_17500

theorem v4v3_chunk_18000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (18000 + t) default)) = true := by decide

theorem v4v3_step_18000 : forall j : Nat, 18000 <= j -> j < 18500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 18000 500 v4v3_chunk_18000

theorem v4v3_chunk_18500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (18500 + t) default)) = true := by decide

theorem v4v3_step_18500 : forall j : Nat, 18500 <= j -> j < 19000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 18500 500 v4v3_chunk_18500

theorem v4v3_chunk_19000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (19000 + t) default)) = true := by decide

theorem v4v3_step_19000 : forall j : Nat, 19000 <= j -> j < 19500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 19000 500 v4v3_chunk_19000

theorem v4v3_chunk_19500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (19500 + t) default)) = true := by decide

theorem v4v3_step_19500 : forall j : Nat, 19500 <= j -> j < 20000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 19500 500 v4v3_chunk_19500

end B5Q
