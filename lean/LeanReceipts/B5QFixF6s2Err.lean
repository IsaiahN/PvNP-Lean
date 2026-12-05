import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

import LeanReceipts.B5QFixF6s2ErrC0

-- B5QFixF6s2Err: the forall_trans chain over the chunk groups (light:
-- every chunk decide is supplied by the imported group files).

namespace B5Q

open B5F B5J B5L Step

-- the Inhabited instances (the getD fallback element)
instance : Inhabited MidRich := ⟨[], [false], by simp, by simp⟩
instance : Inhabited Ac0Rich := ⟨Ac0Rich.mk []⟩

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

theorem v4e2_chain_2600 : ((Fpairs6s2.drop 2600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by decide

theorem v4e2_chain_2400 : ((Fpairs6s2.drop 2400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 2400 200 v4e2_chunk_2400 v4e2_chain_2600

theorem v4e2_chain_2200 : ((Fpairs6s2.drop 2200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 2200 200 v4e2_chunk_2200 v4e2_chain_2400

theorem v4e2_chain_2000 : ((Fpairs6s2.drop 2000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 2000 200 v4e2_chunk_2000 v4e2_chain_2200

theorem v4e2_chain_1800 : ((Fpairs6s2.drop 1800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 1800 200 v4e2_chunk_1800 v4e2_chain_2000

theorem v4e2_chain_1600 : ((Fpairs6s2.drop 1600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 1600 200 v4e2_chunk_1600 v4e2_chain_1800

theorem v4e2_chain_1400 : ((Fpairs6s2.drop 1400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 1400 200 v4e2_chunk_1400 v4e2_chain_1600

theorem v4e2_chain_1200 : ((Fpairs6s2.drop 1200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 1200 200 v4e2_chunk_1200 v4e2_chain_1400

theorem v4e2_chain_1000 : ((Fpairs6s2.drop 1000).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 1000 200 v4e2_chunk_1000 v4e2_chain_1200

theorem v4e2_chain_800 : ((Fpairs6s2.drop 800).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 800 200 v4e2_chunk_800 v4e2_chain_1000

theorem v4e2_chain_600 : ((Fpairs6s2.drop 600).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 600 200 v4e2_chunk_600 v4e2_chain_800

theorem v4e2_chain_400 : ((Fpairs6s2.drop 400).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 400 200 v4e2_chunk_400 v4e2_chain_600

theorem v4e2_chain_200 : ((Fpairs6s2.drop 200).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 200 200 v4e2_chunk_200 v4e2_chain_400

theorem v4e2_chain_0 : ((Fpairs6s2.drop 0).all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := by
  exact take_append_all_split (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true) Fpairs6s2 0 200 v4e2_chunk_0 v4e2_chain_200

theorem F6s2_err_true : (Fpairs6s2.all (fun pr => evalRich (pairCirc pr.1 pr.2) p6 == true)) = true := v4e2_chain_0

end B5Q
