import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.Block5qDataDefs

/- /-- B5QFixF6s3Val: the getD-interval chain family (the bounded chunk decides). -/
/-

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000


/-- THE GETD-INTERVAL CHAIN FOR F6s3_valid (46792 elements, intervals of 500). -/

theorem v4v3_base : (List.range 0).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) t) = true := rfl

theorem v4v3_chunk_46500 : (List.range 292).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (46500 + t)) = true := by decide

theorem v4v3_step_46500 : forall j : Nat, 46500 <= j -> j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46500 292 v4v3_chunk_46500

theorem v4v3_chain_46500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 46500 292 (by omega) v4v3_step_46500 v4v3_base

theorem v4v3_chunk_46000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (46000 + t)) = true := by decide

theorem v4v3_step_46000 : forall j : Nat, 46000 <= j -> j < 46500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46000 500 v4v3_chunk_46000

theorem v4v3_chain_46000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 46000 500 (by omega) v4v3_step_46000 v4v3_chain_46500

theorem v4v3_chunk_45500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (45500 + t)) = true := by decide

theorem v4v3_step_45500 : forall j : Nat, 45500 <= j -> j < 46000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 45500 500 v4v3_chunk_45500

theorem v4v3_chain_45500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 45500 500 (by omega) v4v3_step_45500 v4v3_chain_46000

theorem v4v3_chunk_45000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (45000 + t)) = true := by decide

theorem v4v3_step_45000 : forall j : Nat, 45000 <= j -> j < 45500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 45000 500 v4v3_chunk_45000

theorem v4v3_chain_45000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 45000 500 (by omega) v4v3_step_45000 v4v3_chain_45500

theorem v4v3_chunk_44500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (44500 + t)) = true := by decide

theorem v4v3_step_44500 : forall j : Nat, 44500 <= j -> j < 45000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 44500 500 v4v3_chunk_44500

theorem v4v3_chain_44500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 44500 500 (by omega) v4v3_step_44500 v4v3_chain_45000

theorem v4v3_chunk_44000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (44000 + t)) = true := by decide

theorem v4v3_step_44000 : forall j : Nat, 44000 <= j -> j < 44500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 44000 500 v4v3_chunk_44000

theorem v4v3_chain_44000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 44000 500 (by omega) v4v3_step_44000 v4v3_chain_44500

theorem v4v3_chunk_43500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (43500 + t)) = true := by decide

theorem v4v3_step_43500 : forall j : Nat, 43500 <= j -> j < 44000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 43500 500 v4v3_chunk_43500

theorem v4v3_chain_43500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 43500 500 (by omega) v4v3_step_43500 v4v3_chain_44000

theorem v4v3_chunk_43000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (43000 + t)) = true := by decide

theorem v4v3_step_43000 : forall j : Nat, 43000 <= j -> j < 43500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 43000 500 v4v3_chunk_43000

theorem v4v3_chain_43000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 43000 500 (by omega) v4v3_step_43000 v4v3_chain_43500

theorem v4v3_chunk_42500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (42500 + t)) = true := by decide

theorem v4v3_step_42500 : forall j : Nat, 42500 <= j -> j < 43000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 42500 500 v4v3_chunk_42500

theorem v4v3_chain_42500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 42500 500 (by omega) v4v3_step_42500 v4v3_chain_43000

theorem v4v3_chunk_42000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (42000 + t)) = true := by decide

theorem v4v3_step_42000 : forall j : Nat, 42000 <= j -> j < 42500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 42000 500 v4v3_chunk_42000

theorem v4v3_chain_42000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 42000 500 (by omega) v4v3_step_42000 v4v3_chain_42500

theorem v4v3_chunk_41500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (41500 + t)) = true := by decide

theorem v4v3_step_41500 : forall j : Nat, 41500 <= j -> j < 42000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 41500 500 v4v3_chunk_41500

theorem v4v3_chain_41500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 41500 500 (by omega) v4v3_step_41500 v4v3_chain_42000

theorem v4v3_chunk_41000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (41000 + t)) = true := by decide

theorem v4v3_step_41000 : forall j : Nat, 41000 <= j -> j < 41500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 41000 500 v4v3_chunk_41000

theorem v4v3_chain_41000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 41000 500 (by omega) v4v3_step_41000 v4v3_chain_41500

theorem v4v3_chunk_40500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (40500 + t)) = true := by decide

theorem v4v3_step_40500 : forall j : Nat, 40500 <= j -> j < 41000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 40500 500 v4v3_chunk_40500

theorem v4v3_chain_40500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 40500 500 (by omega) v4v3_step_40500 v4v3_chain_41000

theorem v4v3_chunk_40000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (40000 + t)) = true := by decide

theorem v4v3_step_40000 : forall j : Nat, 40000 <= j -> j < 40500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 40000 500 v4v3_chunk_40000

theorem v4v3_chain_40000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 40000 500 (by omega) v4v3_step_40000 v4v3_chain_40500

theorem v4v3_chunk_39500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (39500 + t)) = true := by decide

theorem v4v3_step_39500 : forall j : Nat, 39500 <= j -> j < 40000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 39500 500 v4v3_chunk_39500

theorem v4v3_chain_39500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 39500 500 (by omega) v4v3_step_39500 v4v3_chain_40000

theorem v4v3_chunk_39000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (39000 + t)) = true := by decide

theorem v4v3_step_39000 : forall j : Nat, 39000 <= j -> j < 39500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 39000 500 v4v3_chunk_39000

theorem v4v3_chain_39000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 39000 500 (by omega) v4v3_step_39000 v4v3_chain_39500

theorem v4v3_chunk_38500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (38500 + t)) = true := by decide

theorem v4v3_step_38500 : forall j : Nat, 38500 <= j -> j < 39000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 38500 500 v4v3_chunk_38500

theorem v4v3_chain_38500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 38500 500 (by omega) v4v3_step_38500 v4v3_chain_39000

theorem v4v3_chunk_38000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (38000 + t)) = true := by decide

theorem v4v3_step_38000 : forall j : Nat, 38000 <= j -> j < 38500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 38000 500 v4v3_chunk_38000

theorem v4v3_chain_38000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 38000 500 (by omega) v4v3_step_38000 v4v3_chain_38500

theorem v4v3_chunk_37500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (37500 + t)) = true := by decide

theorem v4v3_step_37500 : forall j : Nat, 37500 <= j -> j < 38000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 37500 500 v4v3_chunk_37500

theorem v4v3_chain_37500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 37500 500 (by omega) v4v3_step_37500 v4v3_chain_38000

theorem v4v3_chunk_37000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (37000 + t)) = true := by decide

theorem v4v3_step_37000 : forall j : Nat, 37000 <= j -> j < 37500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 37000 500 v4v3_chunk_37000

theorem v4v3_chain_37000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 37000 500 (by omega) v4v3_step_37000 v4v3_chain_37500

theorem v4v3_chunk_36500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (36500 + t)) = true := by decide

theorem v4v3_step_36500 : forall j : Nat, 36500 <= j -> j < 37000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 36500 500 v4v3_chunk_36500

theorem v4v3_chain_36500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 36500 500 (by omega) v4v3_step_36500 v4v3_chain_37000

theorem v4v3_chunk_36000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (36000 + t)) = true := by decide

theorem v4v3_step_36000 : forall j : Nat, 36000 <= j -> j < 36500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 36000 500 v4v3_chunk_36000

theorem v4v3_chain_36000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 36000 500 (by omega) v4v3_step_36000 v4v3_chain_36500

theorem v4v3_chunk_35500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (35500 + t)) = true := by decide

theorem v4v3_step_35500 : forall j : Nat, 35500 <= j -> j < 36000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 35500 500 v4v3_chunk_35500

theorem v4v3_chain_35500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 35500 500 (by omega) v4v3_step_35500 v4v3_chain_36000

theorem v4v3_chunk_35000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (35000 + t)) = true := by decide

theorem v4v3_step_35000 : forall j : Nat, 35000 <= j -> j < 35500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 35000 500 v4v3_chunk_35000

theorem v4v3_chain_35000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 35000 500 (by omega) v4v3_step_35000 v4v3_chain_35500

theorem v4v3_chunk_34500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (34500 + t)) = true := by decide

theorem v4v3_step_34500 : forall j : Nat, 34500 <= j -> j < 35000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 34500 500 v4v3_chunk_34500

theorem v4v3_chain_34500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 34500 500 (by omega) v4v3_step_34500 v4v3_chain_35000

theorem v4v3_chunk_34000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (34000 + t)) = true := by decide

theorem v4v3_step_34000 : forall j : Nat, 34000 <= j -> j < 34500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 34000 500 v4v3_chunk_34000

theorem v4v3_chain_34000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 34000 500 (by omega) v4v3_step_34000 v4v3_chain_34500

theorem v4v3_chunk_33500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (33500 + t)) = true := by decide

theorem v4v3_step_33500 : forall j : Nat, 33500 <= j -> j < 34000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 33500 500 v4v3_chunk_33500

theorem v4v3_chain_33500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 33500 500 (by omega) v4v3_step_33500 v4v3_chain_34000

theorem v4v3_chunk_33000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (33000 + t)) = true := by decide

theorem v4v3_step_33000 : forall j : Nat, 33000 <= j -> j < 33500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 33000 500 v4v3_chunk_33000

theorem v4v3_chain_33000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 33000 500 (by omega) v4v3_step_33000 v4v3_chain_33500

theorem v4v3_chunk_32500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (32500 + t)) = true := by decide

theorem v4v3_step_32500 : forall j : Nat, 32500 <= j -> j < 33000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 32500 500 v4v3_chunk_32500

theorem v4v3_chain_32500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 32500 500 (by omega) v4v3_step_32500 v4v3_chain_33000

theorem v4v3_chunk_32000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (32000 + t)) = true := by decide

theorem v4v3_step_32000 : forall j : Nat, 32000 <= j -> j < 32500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 32000 500 v4v3_chunk_32000

theorem v4v3_chain_32000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 32000 500 (by omega) v4v3_step_32000 v4v3_chain_32500

theorem v4v3_chunk_31500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (31500 + t)) = true := by decide

theorem v4v3_step_31500 : forall j : Nat, 31500 <= j -> j < 32000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 31500 500 v4v3_chunk_31500

theorem v4v3_chain_31500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 31500 500 (by omega) v4v3_step_31500 v4v3_chain_32000

theorem v4v3_chunk_31000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (31000 + t)) = true := by decide

theorem v4v3_step_31000 : forall j : Nat, 31000 <= j -> j < 31500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 31000 500 v4v3_chunk_31000

theorem v4v3_chain_31000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 31000 500 (by omega) v4v3_step_31000 v4v3_chain_31500

theorem v4v3_chunk_30500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (30500 + t)) = true := by decide

theorem v4v3_step_30500 : forall j : Nat, 30500 <= j -> j < 31000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 30500 500 v4v3_chunk_30500

theorem v4v3_chain_30500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 30500 500 (by omega) v4v3_step_30500 v4v3_chain_31000

theorem v4v3_chunk_30000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (30000 + t)) = true := by decide

theorem v4v3_step_30000 : forall j : Nat, 30000 <= j -> j < 30500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 30000 500 v4v3_chunk_30000

theorem v4v3_chain_30000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 30000 500 (by omega) v4v3_step_30000 v4v3_chain_30500

theorem v4v3_chunk_29500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (29500 + t)) = true := by decide

theorem v4v3_step_29500 : forall j : Nat, 29500 <= j -> j < 30000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 29500 500 v4v3_chunk_29500

theorem v4v3_chain_29500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 29500 500 (by omega) v4v3_step_29500 v4v3_chain_30000

theorem v4v3_chunk_29000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (29000 + t)) = true := by decide

theorem v4v3_step_29000 : forall j : Nat, 29000 <= j -> j < 29500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 29000 500 v4v3_chunk_29000

theorem v4v3_chain_29000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 29000 500 (by omega) v4v3_step_29000 v4v3_chain_29500

theorem v4v3_chunk_28500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (28500 + t)) = true := by decide

theorem v4v3_step_28500 : forall j : Nat, 28500 <= j -> j < 29000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 28500 500 v4v3_chunk_28500

theorem v4v3_chain_28500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 28500 500 (by omega) v4v3_step_28500 v4v3_chain_29000

theorem v4v3_chunk_28000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (28000 + t)) = true := by decide

theorem v4v3_step_28000 : forall j : Nat, 28000 <= j -> j < 28500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 28000 500 v4v3_chunk_28000

theorem v4v3_chain_28000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 28000 500 (by omega) v4v3_step_28000 v4v3_chain_28500

theorem v4v3_chunk_27500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (27500 + t)) = true := by decide

theorem v4v3_step_27500 : forall j : Nat, 27500 <= j -> j < 28000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 27500 500 v4v3_chunk_27500

theorem v4v3_chain_27500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 27500 500 (by omega) v4v3_step_27500 v4v3_chain_28000

theorem v4v3_chunk_27000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (27000 + t)) = true := by decide

theorem v4v3_step_27000 : forall j : Nat, 27000 <= j -> j < 27500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 27000 500 v4v3_chunk_27000

theorem v4v3_chain_27000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 27000 500 (by omega) v4v3_step_27000 v4v3_chain_27500

theorem v4v3_chunk_26500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (26500 + t)) = true := by decide

theorem v4v3_step_26500 : forall j : Nat, 26500 <= j -> j < 27000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 26500 500 v4v3_chunk_26500

theorem v4v3_chain_26500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 26500 500 (by omega) v4v3_step_26500 v4v3_chain_27000

theorem v4v3_chunk_26000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (26000 + t)) = true := by decide

theorem v4v3_step_26000 : forall j : Nat, 26000 <= j -> j < 26500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 26000 500 v4v3_chunk_26000

theorem v4v3_chain_26000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 26000 500 (by omega) v4v3_step_26000 v4v3_chain_26500

theorem v4v3_chunk_25500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (25500 + t)) = true := by decide

theorem v4v3_step_25500 : forall j : Nat, 25500 <= j -> j < 26000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 25500 500 v4v3_chunk_25500

theorem v4v3_chain_25500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 25500 500 (by omega) v4v3_step_25500 v4v3_chain_26000

theorem v4v3_chunk_25000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (25000 + t)) = true := by decide

theorem v4v3_step_25000 : forall j : Nat, 25000 <= j -> j < 25500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 25000 500 v4v3_chunk_25000

theorem v4v3_chain_25000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 25000 500 (by omega) v4v3_step_25000 v4v3_chain_25500

theorem v4v3_chunk_24500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (24500 + t)) = true := by decide

theorem v4v3_step_24500 : forall j : Nat, 24500 <= j -> j < 25000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 24500 500 v4v3_chunk_24500

theorem v4v3_chain_24500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 24500 500 (by omega) v4v3_step_24500 v4v3_chain_25000

theorem v4v3_chunk_24000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (24000 + t)) = true := by decide

theorem v4v3_step_24000 : forall j : Nat, 24000 <= j -> j < 24500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 24000 500 v4v3_chunk_24000

theorem v4v3_chain_24000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 24000 500 (by omega) v4v3_step_24000 v4v3_chain_24500

theorem v4v3_chunk_23500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (23500 + t)) = true := by decide

theorem v4v3_step_23500 : forall j : Nat, 23500 <= j -> j < 24000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 23500 500 v4v3_chunk_23500

theorem v4v3_chain_23500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 23500 500 (by omega) v4v3_step_23500 v4v3_chain_24000

theorem v4v3_chunk_23000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (23000 + t)) = true := by decide

theorem v4v3_step_23000 : forall j : Nat, 23000 <= j -> j < 23500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 23000 500 v4v3_chunk_23000

theorem v4v3_chain_23000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 23000 500 (by omega) v4v3_step_23000 v4v3_chain_23500

theorem v4v3_chunk_22500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (22500 + t)) = true := by decide

theorem v4v3_step_22500 : forall j : Nat, 22500 <= j -> j < 23000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 22500 500 v4v3_chunk_22500

theorem v4v3_chain_22500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 22500 500 (by omega) v4v3_step_22500 v4v3_chain_23000

theorem v4v3_chunk_22000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (22000 + t)) = true := by decide

theorem v4v3_step_22000 : forall j : Nat, 22000 <= j -> j < 22500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 22000 500 v4v3_chunk_22000

theorem v4v3_chain_22000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 22000 500 (by omega) v4v3_step_22000 v4v3_chain_22500

theorem v4v3_chunk_21500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (21500 + t)) = true := by decide

theorem v4v3_step_21500 : forall j : Nat, 21500 <= j -> j < 22000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 21500 500 v4v3_chunk_21500

theorem v4v3_chain_21500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 21500 500 (by omega) v4v3_step_21500 v4v3_chain_22000

theorem v4v3_chunk_21000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (21000 + t)) = true := by decide

theorem v4v3_step_21000 : forall j : Nat, 21000 <= j -> j < 21500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 21000 500 v4v3_chunk_21000

theorem v4v3_chain_21000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 21000 500 (by omega) v4v3_step_21000 v4v3_chain_21500

theorem v4v3_chunk_20500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (20500 + t)) = true := by decide

theorem v4v3_step_20500 : forall j : Nat, 20500 <= j -> j < 21000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 20500 500 v4v3_chunk_20500

theorem v4v3_chain_20500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 20500 500 (by omega) v4v3_step_20500 v4v3_chain_21000

theorem v4v3_chunk_20000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (20000 + t)) = true := by decide

theorem v4v3_step_20000 : forall j : Nat, 20000 <= j -> j < 20500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 20000 500 v4v3_chunk_20000

theorem v4v3_chain_20000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 20000 500 (by omega) v4v3_step_20000 v4v3_chain_20500

theorem v4v3_chunk_19500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (19500 + t)) = true := by decide

theorem v4v3_step_19500 : forall j : Nat, 19500 <= j -> j < 20000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 19500 500 v4v3_chunk_19500

theorem v4v3_chain_19500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 19500 500 (by omega) v4v3_step_19500 v4v3_chain_20000

theorem v4v3_chunk_19000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (19000 + t)) = true := by decide

theorem v4v3_step_19000 : forall j : Nat, 19000 <= j -> j < 19500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 19000 500 v4v3_chunk_19000

theorem v4v3_chain_19000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 19000 500 (by omega) v4v3_step_19000 v4v3_chain_19500

theorem v4v3_chunk_18500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (18500 + t)) = true := by decide

theorem v4v3_step_18500 : forall j : Nat, 18500 <= j -> j < 19000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 18500 500 v4v3_chunk_18500

theorem v4v3_chain_18500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 18500 500 (by omega) v4v3_step_18500 v4v3_chain_19000

theorem v4v3_chunk_18000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (18000 + t)) = true := by decide

theorem v4v3_step_18000 : forall j : Nat, 18000 <= j -> j < 18500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 18000 500 v4v3_chunk_18000

theorem v4v3_chain_18000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 18000 500 (by omega) v4v3_step_18000 v4v3_chain_18500

theorem v4v3_chunk_17500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (17500 + t)) = true := by decide

theorem v4v3_step_17500 : forall j : Nat, 17500 <= j -> j < 18000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 17500 500 v4v3_chunk_17500

theorem v4v3_chain_17500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 17500 500 (by omega) v4v3_step_17500 v4v3_chain_18000

theorem v4v3_chunk_17000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (17000 + t)) = true := by decide

theorem v4v3_step_17000 : forall j : Nat, 17000 <= j -> j < 17500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 17000 500 v4v3_chunk_17000

theorem v4v3_chain_17000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 17000 500 (by omega) v4v3_step_17000 v4v3_chain_17500

theorem v4v3_chunk_16500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (16500 + t)) = true := by decide

theorem v4v3_step_16500 : forall j : Nat, 16500 <= j -> j < 17000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 16500 500 v4v3_chunk_16500

theorem v4v3_chain_16500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 16500 500 (by omega) v4v3_step_16500 v4v3_chain_17000

theorem v4v3_chunk_16000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (16000 + t)) = true := by decide

theorem v4v3_step_16000 : forall j : Nat, 16000 <= j -> j < 16500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 16000 500 v4v3_chunk_16000

theorem v4v3_chain_16000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 16000 500 (by omega) v4v3_step_16000 v4v3_chain_16500

theorem v4v3_chunk_15500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (15500 + t)) = true := by decide

theorem v4v3_step_15500 : forall j : Nat, 15500 <= j -> j < 16000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 15500 500 v4v3_chunk_15500

theorem v4v3_chain_15500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 15500 500 (by omega) v4v3_step_15500 v4v3_chain_16000

theorem v4v3_chunk_15000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (15000 + t)) = true := by decide

theorem v4v3_step_15000 : forall j : Nat, 15000 <= j -> j < 15500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 15000 500 v4v3_chunk_15000

theorem v4v3_chain_15000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 15000 500 (by omega) v4v3_step_15000 v4v3_chain_15500

theorem v4v3_chunk_14500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (14500 + t)) = true := by decide

theorem v4v3_step_14500 : forall j : Nat, 14500 <= j -> j < 15000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 14500 500 v4v3_chunk_14500

theorem v4v3_chain_14500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 14500 500 (by omega) v4v3_step_14500 v4v3_chain_15000

theorem v4v3_chunk_14000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (14000 + t)) = true := by decide

theorem v4v3_step_14000 : forall j : Nat, 14000 <= j -> j < 14500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 14000 500 v4v3_chunk_14000

theorem v4v3_chain_14000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 14000 500 (by omega) v4v3_step_14000 v4v3_chain_14500

theorem v4v3_chunk_13500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (13500 + t)) = true := by decide

theorem v4v3_step_13500 : forall j : Nat, 13500 <= j -> j < 14000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 13500 500 v4v3_chunk_13500

theorem v4v3_chain_13500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 13500 500 (by omega) v4v3_step_13500 v4v3_chain_14000

theorem v4v3_chunk_13000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (13000 + t)) = true := by decide

theorem v4v3_step_13000 : forall j : Nat, 13000 <= j -> j < 13500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 13000 500 v4v3_chunk_13000

theorem v4v3_chain_13000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 13000 500 (by omega) v4v3_step_13000 v4v3_chain_13500

theorem v4v3_chunk_12500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (12500 + t)) = true := by decide

theorem v4v3_step_12500 : forall j : Nat, 12500 <= j -> j < 13000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 12500 500 v4v3_chunk_12500

theorem v4v3_chain_12500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 12500 500 (by omega) v4v3_step_12500 v4v3_chain_13000

theorem v4v3_chunk_12000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (12000 + t)) = true := by decide

theorem v4v3_step_12000 : forall j : Nat, 12000 <= j -> j < 12500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 12000 500 v4v3_chunk_12000

theorem v4v3_chain_12000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 12000 500 (by omega) v4v3_step_12000 v4v3_chain_12500

theorem v4v3_chunk_11500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (11500 + t)) = true := by decide

theorem v4v3_step_11500 : forall j : Nat, 11500 <= j -> j < 12000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 11500 500 v4v3_chunk_11500

theorem v4v3_chain_11500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 11500 500 (by omega) v4v3_step_11500 v4v3_chain_12000

theorem v4v3_chunk_11000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (11000 + t)) = true := by decide

theorem v4v3_step_11000 : forall j : Nat, 11000 <= j -> j < 11500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 11000 500 v4v3_chunk_11000

theorem v4v3_chain_11000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 11000 500 (by omega) v4v3_step_11000 v4v3_chain_11500

theorem v4v3_chunk_10500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (10500 + t)) = true := by decide

theorem v4v3_step_10500 : forall j : Nat, 10500 <= j -> j < 11000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 10500 500 v4v3_chunk_10500

theorem v4v3_chain_10500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 10500 500 (by omega) v4v3_step_10500 v4v3_chain_11000

theorem v4v3_chunk_10000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (10000 + t)) = true := by decide

theorem v4v3_step_10000 : forall j : Nat, 10000 <= j -> j < 10500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 10000 500 v4v3_chunk_10000

theorem v4v3_chain_10000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 10000 500 (by omega) v4v3_step_10000 v4v3_chain_10500

theorem v4v3_chunk_9500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (9500 + t)) = true := by decide

theorem v4v3_step_9500 : forall j : Nat, 9500 <= j -> j < 10000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 9500 500 v4v3_chunk_9500

theorem v4v3_chain_9500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 9500 500 (by omega) v4v3_step_9500 v4v3_chain_10000

theorem v4v3_chunk_9000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (9000 + t)) = true := by decide

theorem v4v3_step_9000 : forall j : Nat, 9000 <= j -> j < 9500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 9000 500 v4v3_chunk_9000

theorem v4v3_chain_9000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 9000 500 (by omega) v4v3_step_9000 v4v3_chain_9500

theorem v4v3_chunk_8500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (8500 + t)) = true := by decide

theorem v4v3_step_8500 : forall j : Nat, 8500 <= j -> j < 9000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 8500 500 v4v3_chunk_8500

theorem v4v3_chain_8500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 8500 500 (by omega) v4v3_step_8500 v4v3_chain_9000

theorem v4v3_chunk_8000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (8000 + t)) = true := by decide

theorem v4v3_step_8000 : forall j : Nat, 8000 <= j -> j < 8500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 8000 500 v4v3_chunk_8000

theorem v4v3_chain_8000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 8000 500 (by omega) v4v3_step_8000 v4v3_chain_8500

theorem v4v3_chunk_7500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (7500 + t)) = true := by decide

theorem v4v3_step_7500 : forall j : Nat, 7500 <= j -> j < 8000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 7500 500 v4v3_chunk_7500

theorem v4v3_chain_7500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 7500 500 (by omega) v4v3_step_7500 v4v3_chain_8000

theorem v4v3_chunk_7000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (7000 + t)) = true := by decide

theorem v4v3_step_7000 : forall j : Nat, 7000 <= j -> j < 7500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 7000 500 v4v3_chunk_7000

theorem v4v3_chain_7000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 7000 500 (by omega) v4v3_step_7000 v4v3_chain_7500

theorem v4v3_chunk_6500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (6500 + t)) = true := by decide

theorem v4v3_step_6500 : forall j : Nat, 6500 <= j -> j < 7000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 6500 500 v4v3_chunk_6500

theorem v4v3_chain_6500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 6500 500 (by omega) v4v3_step_6500 v4v3_chain_7000

theorem v4v3_chunk_6000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (6000 + t)) = true := by decide

theorem v4v3_step_6000 : forall j : Nat, 6000 <= j -> j < 6500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 6000 500 v4v3_chunk_6000

theorem v4v3_chain_6000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 6000 500 (by omega) v4v3_step_6000 v4v3_chain_6500

theorem v4v3_chunk_5500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (5500 + t)) = true := by decide

theorem v4v3_step_5500 : forall j : Nat, 5500 <= j -> j < 6000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 5500 500 v4v3_chunk_5500

theorem v4v3_chain_5500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 5500 500 (by omega) v4v3_step_5500 v4v3_chain_6000

theorem v4v3_chunk_5000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (5000 + t)) = true := by decide

theorem v4v3_step_5000 : forall j : Nat, 5000 <= j -> j < 5500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 5000 500 v4v3_chunk_5000

theorem v4v3_chain_5000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 5000 500 (by omega) v4v3_step_5000 v4v3_chain_5500

theorem v4v3_chunk_4500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (4500 + t)) = true := by decide

theorem v4v3_step_4500 : forall j : Nat, 4500 <= j -> j < 5000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 4500 500 v4v3_chunk_4500

theorem v4v3_chain_4500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 4500 500 (by omega) v4v3_step_4500 v4v3_chain_5000

theorem v4v3_chunk_4000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (4000 + t)) = true := by decide

theorem v4v3_step_4000 : forall j : Nat, 4000 <= j -> j < 4500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 4000 500 v4v3_chunk_4000

theorem v4v3_chain_4000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 4000 500 (by omega) v4v3_step_4000 v4v3_chain_4500

theorem v4v3_chunk_3500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (3500 + t)) = true := by decide

theorem v4v3_step_3500 : forall j : Nat, 3500 <= j -> j < 4000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 3500 500 v4v3_chunk_3500

theorem v4v3_chain_3500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 3500 500 (by omega) v4v3_step_3500 v4v3_chain_4000

theorem v4v3_chunk_3000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (3000 + t)) = true := by decide

theorem v4v3_step_3000 : forall j : Nat, 3000 <= j -> j < 3500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 3000 500 v4v3_chunk_3000

theorem v4v3_chain_3000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 3000 500 (by omega) v4v3_step_3000 v4v3_chain_3500

theorem v4v3_chunk_2500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (2500 + t)) = true := by decide

theorem v4v3_step_2500 : forall j : Nat, 2500 <= j -> j < 3000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 2500 500 v4v3_chunk_2500

theorem v4v3_chain_2500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 2500 500 (by omega) v4v3_step_2500 v4v3_chain_3000

theorem v4v3_chunk_2000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (2000 + t)) = true := by decide

theorem v4v3_step_2000 : forall j : Nat, 2000 <= j -> j < 2500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 2000 500 v4v3_chunk_2000

theorem v4v3_chain_2000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 2000 500 (by omega) v4v3_step_2000 v4v3_chain_2500

theorem v4v3_chunk_1500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (1500 + t)) = true := by decide

theorem v4v3_step_1500 : forall j : Nat, 1500 <= j -> j < 2000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 1500 500 v4v3_chunk_1500

theorem v4v3_chain_1500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 1500 500 (by omega) v4v3_step_1500 v4v3_chain_2000

theorem v4v3_chunk_1000 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (1000 + t)) = true := by decide

theorem v4v3_step_1000 : forall j : Nat, 1000 <= j -> j < 1500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 1000 500 v4v3_chunk_1000

theorem v4v3_chain_1000 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 1000 500 (by omega) v4v3_step_1000 v4v3_chain_1500

theorem v4v3_chunk_500 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (500 + t)) = true := by decide

theorem v4v3_step_500 : forall j : Nat, 500 <= j -> j < 1000 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 500 500 v4v3_chunk_500

theorem v4v3_chain_500 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 500 500 (by omega) v4v3_step_500 v4v3_chain_1000

theorem v4v3_chunk_0 : (List.range 500).all (fun t => (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) (0 + t)) = true := by decide

theorem v4v3_step_0 : forall j : Nat, 0 <= j -> j < 500 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact forall_of_range_chunk (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 0 500 v4v3_chunk_0

theorem v4v3_chain_0 : forall j : Nat, j < 46792 -> (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) j = true := by
  exact getD_forall_split (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx 46792 0 500 (by omega) v4v3_step_0 v4v3_chain_500

theorem F6s3_valid : F6s3_valid = true := by
  exact all_from_getD_forall (fun j => let e := F6s3idx.getD j (0, 0, 0, 0); e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) default F6s3idx v4v3_chain_0
