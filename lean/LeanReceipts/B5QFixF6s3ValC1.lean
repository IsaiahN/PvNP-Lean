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

theorem v4v3_chunk_20000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (20000 + t) default)) = true := by decide

theorem v4v3_step_20000 : forall j : Nat, 20000 <= j -> j < 20500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 20000 500 v4v3_chunk_20000

theorem v4v3_chunk_20500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (20500 + t) default)) = true := by decide

theorem v4v3_step_20500 : forall j : Nat, 20500 <= j -> j < 21000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 20500 500 v4v3_chunk_20500

theorem v4v3_chunk_21000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (21000 + t) default)) = true := by decide

theorem v4v3_step_21000 : forall j : Nat, 21000 <= j -> j < 21500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 21000 500 v4v3_chunk_21000

theorem v4v3_chunk_21500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (21500 + t) default)) = true := by decide

theorem v4v3_step_21500 : forall j : Nat, 21500 <= j -> j < 22000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 21500 500 v4v3_chunk_21500

theorem v4v3_chunk_22000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (22000 + t) default)) = true := by decide

theorem v4v3_step_22000 : forall j : Nat, 22000 <= j -> j < 22500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 22000 500 v4v3_chunk_22000

theorem v4v3_chunk_22500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (22500 + t) default)) = true := by decide

theorem v4v3_step_22500 : forall j : Nat, 22500 <= j -> j < 23000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 22500 500 v4v3_chunk_22500

theorem v4v3_chunk_23000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (23000 + t) default)) = true := by decide

theorem v4v3_step_23000 : forall j : Nat, 23000 <= j -> j < 23500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 23000 500 v4v3_chunk_23000

theorem v4v3_chunk_23500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (23500 + t) default)) = true := by decide

theorem v4v3_step_23500 : forall j : Nat, 23500 <= j -> j < 24000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 23500 500 v4v3_chunk_23500

theorem v4v3_chunk_24000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (24000 + t) default)) = true := by decide

theorem v4v3_step_24000 : forall j : Nat, 24000 <= j -> j < 24500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 24000 500 v4v3_chunk_24000

theorem v4v3_chunk_24500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (24500 + t) default)) = true := by decide

theorem v4v3_step_24500 : forall j : Nat, 24500 <= j -> j < 25000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 24500 500 v4v3_chunk_24500

theorem v4v3_chunk_25000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (25000 + t) default)) = true := by decide

theorem v4v3_step_25000 : forall j : Nat, 25000 <= j -> j < 25500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 25000 500 v4v3_chunk_25000

theorem v4v3_chunk_25500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (25500 + t) default)) = true := by decide

theorem v4v3_step_25500 : forall j : Nat, 25500 <= j -> j < 26000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 25500 500 v4v3_chunk_25500

theorem v4v3_chunk_26000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (26000 + t) default)) = true := by decide

theorem v4v3_step_26000 : forall j : Nat, 26000 <= j -> j < 26500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 26000 500 v4v3_chunk_26000

theorem v4v3_chunk_26500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (26500 + t) default)) = true := by decide

theorem v4v3_step_26500 : forall j : Nat, 26500 <= j -> j < 27000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 26500 500 v4v3_chunk_26500

theorem v4v3_chunk_27000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (27000 + t) default)) = true := by decide

theorem v4v3_step_27000 : forall j : Nat, 27000 <= j -> j < 27500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 27000 500 v4v3_chunk_27000

theorem v4v3_chunk_27500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (27500 + t) default)) = true := by decide

theorem v4v3_step_27500 : forall j : Nat, 27500 <= j -> j < 28000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 27500 500 v4v3_chunk_27500

theorem v4v3_chunk_28000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (28000 + t) default)) = true := by decide

theorem v4v3_step_28000 : forall j : Nat, 28000 <= j -> j < 28500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 28000 500 v4v3_chunk_28000

theorem v4v3_chunk_28500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (28500 + t) default)) = true := by decide

theorem v4v3_step_28500 : forall j : Nat, 28500 <= j -> j < 29000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 28500 500 v4v3_chunk_28500

theorem v4v3_chunk_29000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (29000 + t) default)) = true := by decide

theorem v4v3_step_29000 : forall j : Nat, 29000 <= j -> j < 29500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 29000 500 v4v3_chunk_29000

theorem v4v3_chunk_29500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (29500 + t) default)) = true := by decide

theorem v4v3_step_29500 : forall j : Nat, 29500 <= j -> j < 30000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 29500 500 v4v3_chunk_29500

theorem v4v3_chunk_30000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (30000 + t) default)) = true := by decide

theorem v4v3_step_30000 : forall j : Nat, 30000 <= j -> j < 30500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 30000 500 v4v3_chunk_30000

theorem v4v3_chunk_30500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (30500 + t) default)) = true := by decide

theorem v4v3_step_30500 : forall j : Nat, 30500 <= j -> j < 31000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 30500 500 v4v3_chunk_30500

theorem v4v3_chunk_31000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (31000 + t) default)) = true := by decide

theorem v4v3_step_31000 : forall j : Nat, 31000 <= j -> j < 31500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 31000 500 v4v3_chunk_31000

theorem v4v3_chunk_31500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (31500 + t) default)) = true := by decide

theorem v4v3_step_31500 : forall j : Nat, 31500 <= j -> j < 32000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 31500 500 v4v3_chunk_31500

theorem v4v3_chunk_32000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (32000 + t) default)) = true := by decide

theorem v4v3_step_32000 : forall j : Nat, 32000 <= j -> j < 32500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 32000 500 v4v3_chunk_32000

theorem v4v3_chunk_32500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (32500 + t) default)) = true := by decide

theorem v4v3_step_32500 : forall j : Nat, 32500 <= j -> j < 33000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 32500 500 v4v3_chunk_32500

theorem v4v3_chunk_33000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (33000 + t) default)) = true := by decide

theorem v4v3_step_33000 : forall j : Nat, 33000 <= j -> j < 33500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 33000 500 v4v3_chunk_33000

theorem v4v3_chunk_33500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (33500 + t) default)) = true := by decide

theorem v4v3_step_33500 : forall j : Nat, 33500 <= j -> j < 34000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 33500 500 v4v3_chunk_33500

theorem v4v3_chunk_34000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (34000 + t) default)) = true := by decide

theorem v4v3_step_34000 : forall j : Nat, 34000 <= j -> j < 34500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 34000 500 v4v3_chunk_34000

theorem v4v3_chunk_34500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (34500 + t) default)) = true := by decide

theorem v4v3_step_34500 : forall j : Nat, 34500 <= j -> j < 35000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 34500 500 v4v3_chunk_34500

theorem v4v3_chunk_35000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (35000 + t) default)) = true := by decide

theorem v4v3_step_35000 : forall j : Nat, 35000 <= j -> j < 35500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 35000 500 v4v3_chunk_35000

theorem v4v3_chunk_35500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (35500 + t) default)) = true := by decide

theorem v4v3_step_35500 : forall j : Nat, 35500 <= j -> j < 36000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 35500 500 v4v3_chunk_35500

theorem v4v3_chunk_36000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (36000 + t) default)) = true := by decide

theorem v4v3_step_36000 : forall j : Nat, 36000 <= j -> j < 36500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 36000 500 v4v3_chunk_36000

theorem v4v3_chunk_36500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (36500 + t) default)) = true := by decide

theorem v4v3_step_36500 : forall j : Nat, 36500 <= j -> j < 37000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 36500 500 v4v3_chunk_36500

theorem v4v3_chunk_37000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (37000 + t) default)) = true := by decide

theorem v4v3_step_37000 : forall j : Nat, 37000 <= j -> j < 37500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 37000 500 v4v3_chunk_37000

theorem v4v3_chunk_37500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (37500 + t) default)) = true := by decide

theorem v4v3_step_37500 : forall j : Nat, 37500 <= j -> j < 38000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 37500 500 v4v3_chunk_37500

theorem v4v3_chunk_38000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (38000 + t) default)) = true := by decide

theorem v4v3_step_38000 : forall j : Nat, 38000 <= j -> j < 38500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 38000 500 v4v3_chunk_38000

theorem v4v3_chunk_38500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (38500 + t) default)) = true := by decide

theorem v4v3_step_38500 : forall j : Nat, 38500 <= j -> j < 39000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 38500 500 v4v3_chunk_38500

theorem v4v3_chunk_39000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (39000 + t) default)) = true := by decide

theorem v4v3_step_39000 : forall j : Nat, 39000 <= j -> j < 39500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 39000 500 v4v3_chunk_39000

theorem v4v3_chunk_39500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (39500 + t) default)) = true := by decide

theorem v4v3_step_39500 : forall j : Nat, 39500 <= j -> j < 40000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 39500 500 v4v3_chunk_39500

end B5Q
