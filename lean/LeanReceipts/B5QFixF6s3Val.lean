import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

import LeanReceipts.B5QFixF6s3ValC0
import LeanReceipts.B5QFixF6s3ValC1
import LeanReceipts.B5QFixF6s3ValC2

-- B5QFixF6s3Val: the forall_trans chain over the chunk groups (light:
-- every chunk decide is supplied by the imported group files).

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4v3_chain_46500 : ((F6s3idx.drop 46500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by decide

theorem v4v3_chain_46000 : ((F6s3idx.drop 46000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 46000 500 v4v3_chunk_46000 v4v3_chain_46500

theorem v4v3_chain_45500 : ((F6s3idx.drop 45500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 45500 500 v4v3_chunk_45500 v4v3_chain_46000

theorem v4v3_chain_45000 : ((F6s3idx.drop 45000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 45000 500 v4v3_chunk_45000 v4v3_chain_45500

theorem v4v3_chain_44500 : ((F6s3idx.drop 44500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 44500 500 v4v3_chunk_44500 v4v3_chain_45000

theorem v4v3_chain_44000 : ((F6s3idx.drop 44000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 44000 500 v4v3_chunk_44000 v4v3_chain_44500

theorem v4v3_chain_43500 : ((F6s3idx.drop 43500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 43500 500 v4v3_chunk_43500 v4v3_chain_44000

theorem v4v3_chain_43000 : ((F6s3idx.drop 43000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 43000 500 v4v3_chunk_43000 v4v3_chain_43500

theorem v4v3_chain_42500 : ((F6s3idx.drop 42500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 42500 500 v4v3_chunk_42500 v4v3_chain_43000

theorem v4v3_chain_42000 : ((F6s3idx.drop 42000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 42000 500 v4v3_chunk_42000 v4v3_chain_42500

theorem v4v3_chain_41500 : ((F6s3idx.drop 41500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 41500 500 v4v3_chunk_41500 v4v3_chain_42000

theorem v4v3_chain_41000 : ((F6s3idx.drop 41000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 41000 500 v4v3_chunk_41000 v4v3_chain_41500

theorem v4v3_chain_40500 : ((F6s3idx.drop 40500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 40500 500 v4v3_chunk_40500 v4v3_chain_41000

theorem v4v3_chain_40000 : ((F6s3idx.drop 40000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 40000 500 v4v3_chunk_40000 v4v3_chain_40500

theorem v4v3_chain_39500 : ((F6s3idx.drop 39500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 39500 500 v4v3_chunk_39500 v4v3_chain_40000

theorem v4v3_chain_39000 : ((F6s3idx.drop 39000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 39000 500 v4v3_chunk_39000 v4v3_chain_39500

theorem v4v3_chain_38500 : ((F6s3idx.drop 38500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 38500 500 v4v3_chunk_38500 v4v3_chain_39000

theorem v4v3_chain_38000 : ((F6s3idx.drop 38000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 38000 500 v4v3_chunk_38000 v4v3_chain_38500

theorem v4v3_chain_37500 : ((F6s3idx.drop 37500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 37500 500 v4v3_chunk_37500 v4v3_chain_38000

theorem v4v3_chain_37000 : ((F6s3idx.drop 37000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 37000 500 v4v3_chunk_37000 v4v3_chain_37500

theorem v4v3_chain_36500 : ((F6s3idx.drop 36500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 36500 500 v4v3_chunk_36500 v4v3_chain_37000

theorem v4v3_chain_36000 : ((F6s3idx.drop 36000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 36000 500 v4v3_chunk_36000 v4v3_chain_36500

theorem v4v3_chain_35500 : ((F6s3idx.drop 35500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 35500 500 v4v3_chunk_35500 v4v3_chain_36000

theorem v4v3_chain_35000 : ((F6s3idx.drop 35000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 35000 500 v4v3_chunk_35000 v4v3_chain_35500

theorem v4v3_chain_34500 : ((F6s3idx.drop 34500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 34500 500 v4v3_chunk_34500 v4v3_chain_35000

theorem v4v3_chain_34000 : ((F6s3idx.drop 34000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 34000 500 v4v3_chunk_34000 v4v3_chain_34500

theorem v4v3_chain_33500 : ((F6s3idx.drop 33500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 33500 500 v4v3_chunk_33500 v4v3_chain_34000

theorem v4v3_chain_33000 : ((F6s3idx.drop 33000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 33000 500 v4v3_chunk_33000 v4v3_chain_33500

theorem v4v3_chain_32500 : ((F6s3idx.drop 32500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 32500 500 v4v3_chunk_32500 v4v3_chain_33000

theorem v4v3_chain_32000 : ((F6s3idx.drop 32000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 32000 500 v4v3_chunk_32000 v4v3_chain_32500

theorem v4v3_chain_31500 : ((F6s3idx.drop 31500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 31500 500 v4v3_chunk_31500 v4v3_chain_32000

theorem v4v3_chain_31000 : ((F6s3idx.drop 31000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 31000 500 v4v3_chunk_31000 v4v3_chain_31500

theorem v4v3_chain_30500 : ((F6s3idx.drop 30500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 30500 500 v4v3_chunk_30500 v4v3_chain_31000

theorem v4v3_chain_30000 : ((F6s3idx.drop 30000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 30000 500 v4v3_chunk_30000 v4v3_chain_30500

theorem v4v3_chain_29500 : ((F6s3idx.drop 29500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 29500 500 v4v3_chunk_29500 v4v3_chain_30000

theorem v4v3_chain_29000 : ((F6s3idx.drop 29000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 29000 500 v4v3_chunk_29000 v4v3_chain_29500

theorem v4v3_chain_28500 : ((F6s3idx.drop 28500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 28500 500 v4v3_chunk_28500 v4v3_chain_29000

theorem v4v3_chain_28000 : ((F6s3idx.drop 28000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 28000 500 v4v3_chunk_28000 v4v3_chain_28500

theorem v4v3_chain_27500 : ((F6s3idx.drop 27500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 27500 500 v4v3_chunk_27500 v4v3_chain_28000

theorem v4v3_chain_27000 : ((F6s3idx.drop 27000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 27000 500 v4v3_chunk_27000 v4v3_chain_27500

theorem v4v3_chain_26500 : ((F6s3idx.drop 26500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 26500 500 v4v3_chunk_26500 v4v3_chain_27000

theorem v4v3_chain_26000 : ((F6s3idx.drop 26000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 26000 500 v4v3_chunk_26000 v4v3_chain_26500

theorem v4v3_chain_25500 : ((F6s3idx.drop 25500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 25500 500 v4v3_chunk_25500 v4v3_chain_26000

theorem v4v3_chain_25000 : ((F6s3idx.drop 25000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 25000 500 v4v3_chunk_25000 v4v3_chain_25500

theorem v4v3_chain_24500 : ((F6s3idx.drop 24500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 24500 500 v4v3_chunk_24500 v4v3_chain_25000

theorem v4v3_chain_24000 : ((F6s3idx.drop 24000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 24000 500 v4v3_chunk_24000 v4v3_chain_24500

theorem v4v3_chain_23500 : ((F6s3idx.drop 23500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 23500 500 v4v3_chunk_23500 v4v3_chain_24000

theorem v4v3_chain_23000 : ((F6s3idx.drop 23000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 23000 500 v4v3_chunk_23000 v4v3_chain_23500

theorem v4v3_chain_22500 : ((F6s3idx.drop 22500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 22500 500 v4v3_chunk_22500 v4v3_chain_23000

theorem v4v3_chain_22000 : ((F6s3idx.drop 22000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 22000 500 v4v3_chunk_22000 v4v3_chain_22500

theorem v4v3_chain_21500 : ((F6s3idx.drop 21500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 21500 500 v4v3_chunk_21500 v4v3_chain_22000

theorem v4v3_chain_21000 : ((F6s3idx.drop 21000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 21000 500 v4v3_chunk_21000 v4v3_chain_21500

theorem v4v3_chain_20500 : ((F6s3idx.drop 20500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 20500 500 v4v3_chunk_20500 v4v3_chain_21000

theorem v4v3_chain_20000 : ((F6s3idx.drop 20000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 20000 500 v4v3_chunk_20000 v4v3_chain_20500

theorem v4v3_chain_19500 : ((F6s3idx.drop 19500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 19500 500 v4v3_chunk_19500 v4v3_chain_20000

theorem v4v3_chain_19000 : ((F6s3idx.drop 19000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 19000 500 v4v3_chunk_19000 v4v3_chain_19500

theorem v4v3_chain_18500 : ((F6s3idx.drop 18500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 18500 500 v4v3_chunk_18500 v4v3_chain_19000

theorem v4v3_chain_18000 : ((F6s3idx.drop 18000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 18000 500 v4v3_chunk_18000 v4v3_chain_18500

theorem v4v3_chain_17500 : ((F6s3idx.drop 17500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 17500 500 v4v3_chunk_17500 v4v3_chain_18000

theorem v4v3_chain_17000 : ((F6s3idx.drop 17000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 17000 500 v4v3_chunk_17000 v4v3_chain_17500

theorem v4v3_chain_16500 : ((F6s3idx.drop 16500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 16500 500 v4v3_chunk_16500 v4v3_chain_17000

theorem v4v3_chain_16000 : ((F6s3idx.drop 16000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 16000 500 v4v3_chunk_16000 v4v3_chain_16500

theorem v4v3_chain_15500 : ((F6s3idx.drop 15500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 15500 500 v4v3_chunk_15500 v4v3_chain_16000

theorem v4v3_chain_15000 : ((F6s3idx.drop 15000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 15000 500 v4v3_chunk_15000 v4v3_chain_15500

theorem v4v3_chain_14500 : ((F6s3idx.drop 14500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 14500 500 v4v3_chunk_14500 v4v3_chain_15000

theorem v4v3_chain_14000 : ((F6s3idx.drop 14000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 14000 500 v4v3_chunk_14000 v4v3_chain_14500

theorem v4v3_chain_13500 : ((F6s3idx.drop 13500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 13500 500 v4v3_chunk_13500 v4v3_chain_14000

theorem v4v3_chain_13000 : ((F6s3idx.drop 13000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 13000 500 v4v3_chunk_13000 v4v3_chain_13500

theorem v4v3_chain_12500 : ((F6s3idx.drop 12500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 12500 500 v4v3_chunk_12500 v4v3_chain_13000

theorem v4v3_chain_12000 : ((F6s3idx.drop 12000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 12000 500 v4v3_chunk_12000 v4v3_chain_12500

theorem v4v3_chain_11500 : ((F6s3idx.drop 11500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 11500 500 v4v3_chunk_11500 v4v3_chain_12000

theorem v4v3_chain_11000 : ((F6s3idx.drop 11000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 11000 500 v4v3_chunk_11000 v4v3_chain_11500

theorem v4v3_chain_10500 : ((F6s3idx.drop 10500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 10500 500 v4v3_chunk_10500 v4v3_chain_11000

theorem v4v3_chain_10000 : ((F6s3idx.drop 10000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 10000 500 v4v3_chunk_10000 v4v3_chain_10500

theorem v4v3_chain_9500 : ((F6s3idx.drop 9500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 9500 500 v4v3_chunk_9500 v4v3_chain_10000

theorem v4v3_chain_9000 : ((F6s3idx.drop 9000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 9000 500 v4v3_chunk_9000 v4v3_chain_9500

theorem v4v3_chain_8500 : ((F6s3idx.drop 8500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 8500 500 v4v3_chunk_8500 v4v3_chain_9000

theorem v4v3_chain_8000 : ((F6s3idx.drop 8000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 8000 500 v4v3_chunk_8000 v4v3_chain_8500

theorem v4v3_chain_7500 : ((F6s3idx.drop 7500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 7500 500 v4v3_chunk_7500 v4v3_chain_8000

theorem v4v3_chain_7000 : ((F6s3idx.drop 7000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 7000 500 v4v3_chunk_7000 v4v3_chain_7500

theorem v4v3_chain_6500 : ((F6s3idx.drop 6500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 6500 500 v4v3_chunk_6500 v4v3_chain_7000

theorem v4v3_chain_6000 : ((F6s3idx.drop 6000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 6000 500 v4v3_chunk_6000 v4v3_chain_6500

theorem v4v3_chain_5500 : ((F6s3idx.drop 5500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 5500 500 v4v3_chunk_5500 v4v3_chain_6000

theorem v4v3_chain_5000 : ((F6s3idx.drop 5000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 5000 500 v4v3_chunk_5000 v4v3_chain_5500

theorem v4v3_chain_4500 : ((F6s3idx.drop 4500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 4500 500 v4v3_chunk_4500 v4v3_chain_5000

theorem v4v3_chain_4000 : ((F6s3idx.drop 4000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 4000 500 v4v3_chunk_4000 v4v3_chain_4500

theorem v4v3_chain_3500 : ((F6s3idx.drop 3500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 3500 500 v4v3_chunk_3500 v4v3_chain_4000

theorem v4v3_chain_3000 : ((F6s3idx.drop 3000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 3000 500 v4v3_chunk_3000 v4v3_chain_3500

theorem v4v3_chain_2500 : ((F6s3idx.drop 2500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 2500 500 v4v3_chunk_2500 v4v3_chain_3000

theorem v4v3_chain_2000 : ((F6s3idx.drop 2000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 2000 500 v4v3_chunk_2000 v4v3_chain_2500

theorem v4v3_chain_1500 : ((F6s3idx.drop 1500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 1500 500 v4v3_chunk_1500 v4v3_chain_2000

theorem v4v3_chain_1000 : ((F6s3idx.drop 1000).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 1000 500 v4v3_chunk_1000 v4v3_chain_1500

theorem v4v3_chain_500 : ((F6s3idx.drop 500).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 500 500 v4v3_chunk_500 v4v3_chain_1000

theorem v4v3_chain_0 : ((F6s3idx.drop 0).all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := by
  exact take_append_all_split (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length) F6s3idx 0 500 v4v3_chunk_0 v4v3_chain_500

theorem F6s3_valid : (F6s3idx.all (fun e => e.1 < censusClass6.length && e.2.1 < censusClass6.length && e.2.2.1 < censusClass6.length && e.2.2.2 < censusClass6.length)) = true := v4v3_chain_0

end B5Q
