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

theorem v4v3_chunk_40000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (40000 + t) default)) = true := by decide

theorem v4v3_step_40000 : forall j : Nat, 40000 <= j -> j < 40500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 40000 500 v4v3_chunk_40000

theorem v4v3_chunk_40500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (40500 + t) default)) = true := by decide

theorem v4v3_step_40500 : forall j : Nat, 40500 <= j -> j < 41000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 40500 500 v4v3_chunk_40500

theorem v4v3_chunk_41000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (41000 + t) default)) = true := by decide

theorem v4v3_step_41000 : forall j : Nat, 41000 <= j -> j < 41500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 41000 500 v4v3_chunk_41000

theorem v4v3_chunk_41500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (41500 + t) default)) = true := by decide

theorem v4v3_step_41500 : forall j : Nat, 41500 <= j -> j < 42000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 41500 500 v4v3_chunk_41500

theorem v4v3_chunk_42000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (42000 + t) default)) = true := by decide

theorem v4v3_step_42000 : forall j : Nat, 42000 <= j -> j < 42500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 42000 500 v4v3_chunk_42000

theorem v4v3_chunk_42500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (42500 + t) default)) = true := by decide

theorem v4v3_step_42500 : forall j : Nat, 42500 <= j -> j < 43000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 42500 500 v4v3_chunk_42500

theorem v4v3_chunk_43000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (43000 + t) default)) = true := by decide

theorem v4v3_step_43000 : forall j : Nat, 43000 <= j -> j < 43500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 43000 500 v4v3_chunk_43000

theorem v4v3_chunk_43500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (43500 + t) default)) = true := by decide

theorem v4v3_step_43500 : forall j : Nat, 43500 <= j -> j < 44000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 43500 500 v4v3_chunk_43500

theorem v4v3_chunk_44000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (44000 + t) default)) = true := by decide

theorem v4v3_step_44000 : forall j : Nat, 44000 <= j -> j < 44500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 44000 500 v4v3_chunk_44000

theorem v4v3_chunk_44500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (44500 + t) default)) = true := by decide

theorem v4v3_step_44500 : forall j : Nat, 44500 <= j -> j < 45000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 44500 500 v4v3_chunk_44500

theorem v4v3_chunk_45000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (45000 + t) default)) = true := by decide

theorem v4v3_step_45000 : forall j : Nat, 45000 <= j -> j < 45500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 45000 500 v4v3_chunk_45000

theorem v4v3_chunk_45500 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (45500 + t) default)) = true := by decide

theorem v4v3_step_45500 : forall j : Nat, 45500 <= j -> j < 46000 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 45500 500 v4v3_chunk_45500

theorem v4v3_chunk_46000 : (List.range 500).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (46000 + t) default)) = true := by decide

theorem v4v3_step_46000 : forall j : Nat, 46000 <= j -> j < 46500 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46000 500 v4v3_chunk_46000

theorem v4v3_chunk_46500 : (List.range 292).all (fun t => (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD (46500 + t) default)) = true := by decide

theorem v4v3_step_46500 : forall j : Nat, 46500 <= j -> j < 46792 -> (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (F6s3idx.getD j default) = true := by
  exact forall_of_range_chunk (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46500 292 v4v3_chunk_46500

end B5Q
