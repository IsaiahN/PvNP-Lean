import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.B5QDataDefsAll


namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000


/-- THE GETD-INTERVAL CHAIN FOR F6s3_sound_true (46792 elements, intervals of 200). -/

theorem v4s3_base : (List.range 0).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) t) = true := rfl

theorem v4s3_chunk_46600 : (List.range 192).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (46600 + t)) = true := by decide

theorem v4s3_step_46600 : forall j : Nat, 46600 <= j -> j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46600 192 v4s3_chunk_46600

theorem v4s3_chain_46600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 46600 192 (by omega) v4s3_step_46600 v4s3_base

theorem v4s3_chunk_46400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (46400 + t)) = true := by decide

theorem v4s3_step_46400 : forall j : Nat, 46400 <= j -> j < 46600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46400 200 v4s3_chunk_46400

theorem v4s3_chain_46400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 46400 200 (by omega) v4s3_step_46400 v4s3_chain_46600

theorem v4s3_chunk_46200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (46200 + t)) = true := by decide

theorem v4s3_step_46200 : forall j : Nat, 46200 <= j -> j < 46400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46200 200 v4s3_chunk_46200

theorem v4s3_chain_46200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 46200 200 (by omega) v4s3_step_46200 v4s3_chain_46400

theorem v4s3_chunk_46000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (46000 + t)) = true := by decide

theorem v4s3_step_46000 : forall j : Nat, 46000 <= j -> j < 46200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46000 200 v4s3_chunk_46000

theorem v4s3_chain_46000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 46000 200 (by omega) v4s3_step_46000 v4s3_chain_46200

theorem v4s3_chunk_45800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (45800 + t)) = true := by decide

theorem v4s3_step_45800 : forall j : Nat, 45800 <= j -> j < 46000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 45800 200 v4s3_chunk_45800

theorem v4s3_chain_45800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 45800 200 (by omega) v4s3_step_45800 v4s3_chain_46000

theorem v4s3_chunk_45600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (45600 + t)) = true := by decide

theorem v4s3_step_45600 : forall j : Nat, 45600 <= j -> j < 45800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 45600 200 v4s3_chunk_45600

theorem v4s3_chain_45600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 45600 200 (by omega) v4s3_step_45600 v4s3_chain_45800

theorem v4s3_chunk_45400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (45400 + t)) = true := by decide

theorem v4s3_step_45400 : forall j : Nat, 45400 <= j -> j < 45600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 45400 200 v4s3_chunk_45400

theorem v4s3_chain_45400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 45400 200 (by omega) v4s3_step_45400 v4s3_chain_45600

theorem v4s3_chunk_45200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (45200 + t)) = true := by decide

theorem v4s3_step_45200 : forall j : Nat, 45200 <= j -> j < 45400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 45200 200 v4s3_chunk_45200

theorem v4s3_chain_45200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 45200 200 (by omega) v4s3_step_45200 v4s3_chain_45400

theorem v4s3_chunk_45000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (45000 + t)) = true := by decide

theorem v4s3_step_45000 : forall j : Nat, 45000 <= j -> j < 45200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 45000 200 v4s3_chunk_45000

theorem v4s3_chain_45000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 45000 200 (by omega) v4s3_step_45000 v4s3_chain_45200

theorem v4s3_chunk_44800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (44800 + t)) = true := by decide

theorem v4s3_step_44800 : forall j : Nat, 44800 <= j -> j < 45000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 44800 200 v4s3_chunk_44800

theorem v4s3_chain_44800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 44800 200 (by omega) v4s3_step_44800 v4s3_chain_45000

theorem v4s3_chunk_44600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (44600 + t)) = true := by decide

theorem v4s3_step_44600 : forall j : Nat, 44600 <= j -> j < 44800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 44600 200 v4s3_chunk_44600

theorem v4s3_chain_44600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 44600 200 (by omega) v4s3_step_44600 v4s3_chain_44800

theorem v4s3_chunk_44400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (44400 + t)) = true := by decide

theorem v4s3_step_44400 : forall j : Nat, 44400 <= j -> j < 44600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 44400 200 v4s3_chunk_44400

theorem v4s3_chain_44400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 44400 200 (by omega) v4s3_step_44400 v4s3_chain_44600

theorem v4s3_chunk_44200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (44200 + t)) = true := by decide

theorem v4s3_step_44200 : forall j : Nat, 44200 <= j -> j < 44400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 44200 200 v4s3_chunk_44200

theorem v4s3_chain_44200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 44200 200 (by omega) v4s3_step_44200 v4s3_chain_44400

theorem v4s3_chunk_44000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (44000 + t)) = true := by decide

theorem v4s3_step_44000 : forall j : Nat, 44000 <= j -> j < 44200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 44000 200 v4s3_chunk_44000

theorem v4s3_chain_44000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 44000 200 (by omega) v4s3_step_44000 v4s3_chain_44200

theorem v4s3_chunk_43800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (43800 + t)) = true := by decide

theorem v4s3_step_43800 : forall j : Nat, 43800 <= j -> j < 44000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 43800 200 v4s3_chunk_43800

theorem v4s3_chain_43800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 43800 200 (by omega) v4s3_step_43800 v4s3_chain_44000

theorem v4s3_chunk_43600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (43600 + t)) = true := by decide

theorem v4s3_step_43600 : forall j : Nat, 43600 <= j -> j < 43800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 43600 200 v4s3_chunk_43600

theorem v4s3_chain_43600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 43600 200 (by omega) v4s3_step_43600 v4s3_chain_43800

theorem v4s3_chunk_43400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (43400 + t)) = true := by decide

theorem v4s3_step_43400 : forall j : Nat, 43400 <= j -> j < 43600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 43400 200 v4s3_chunk_43400

theorem v4s3_chain_43400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 43400 200 (by omega) v4s3_step_43400 v4s3_chain_43600

theorem v4s3_chunk_43200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (43200 + t)) = true := by decide

theorem v4s3_step_43200 : forall j : Nat, 43200 <= j -> j < 43400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 43200 200 v4s3_chunk_43200

theorem v4s3_chain_43200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 43200 200 (by omega) v4s3_step_43200 v4s3_chain_43400

theorem v4s3_chunk_43000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (43000 + t)) = true := by decide

theorem v4s3_step_43000 : forall j : Nat, 43000 <= j -> j < 43200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 43000 200 v4s3_chunk_43000

theorem v4s3_chain_43000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 43000 200 (by omega) v4s3_step_43000 v4s3_chain_43200

theorem v4s3_chunk_42800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (42800 + t)) = true := by decide

theorem v4s3_step_42800 : forall j : Nat, 42800 <= j -> j < 43000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 42800 200 v4s3_chunk_42800

theorem v4s3_chain_42800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 42800 200 (by omega) v4s3_step_42800 v4s3_chain_43000

theorem v4s3_chunk_42600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (42600 + t)) = true := by decide

theorem v4s3_step_42600 : forall j : Nat, 42600 <= j -> j < 42800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 42600 200 v4s3_chunk_42600

theorem v4s3_chain_42600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 42600 200 (by omega) v4s3_step_42600 v4s3_chain_42800

theorem v4s3_chunk_42400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (42400 + t)) = true := by decide

theorem v4s3_step_42400 : forall j : Nat, 42400 <= j -> j < 42600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 42400 200 v4s3_chunk_42400

theorem v4s3_chain_42400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 42400 200 (by omega) v4s3_step_42400 v4s3_chain_42600

theorem v4s3_chunk_42200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (42200 + t)) = true := by decide

theorem v4s3_step_42200 : forall j : Nat, 42200 <= j -> j < 42400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 42200 200 v4s3_chunk_42200

theorem v4s3_chain_42200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 42200 200 (by omega) v4s3_step_42200 v4s3_chain_42400

theorem v4s3_chunk_42000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (42000 + t)) = true := by decide

theorem v4s3_step_42000 : forall j : Nat, 42000 <= j -> j < 42200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 42000 200 v4s3_chunk_42000

theorem v4s3_chain_42000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 42000 200 (by omega) v4s3_step_42000 v4s3_chain_42200

theorem v4s3_chunk_41800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (41800 + t)) = true := by decide

theorem v4s3_step_41800 : forall j : Nat, 41800 <= j -> j < 42000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 41800 200 v4s3_chunk_41800

theorem v4s3_chain_41800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 41800 200 (by omega) v4s3_step_41800 v4s3_chain_42000

theorem v4s3_chunk_41600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (41600 + t)) = true := by decide

theorem v4s3_step_41600 : forall j : Nat, 41600 <= j -> j < 41800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 41600 200 v4s3_chunk_41600

theorem v4s3_chain_41600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 41600 200 (by omega) v4s3_step_41600 v4s3_chain_41800

theorem v4s3_chunk_41400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (41400 + t)) = true := by decide

theorem v4s3_step_41400 : forall j : Nat, 41400 <= j -> j < 41600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 41400 200 v4s3_chunk_41400

theorem v4s3_chain_41400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 41400 200 (by omega) v4s3_step_41400 v4s3_chain_41600

theorem v4s3_chunk_41200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (41200 + t)) = true := by decide

theorem v4s3_step_41200 : forall j : Nat, 41200 <= j -> j < 41400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 41200 200 v4s3_chunk_41200

theorem v4s3_chain_41200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 41200 200 (by omega) v4s3_step_41200 v4s3_chain_41400

theorem v4s3_chunk_41000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (41000 + t)) = true := by decide

theorem v4s3_step_41000 : forall j : Nat, 41000 <= j -> j < 41200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 41000 200 v4s3_chunk_41000

theorem v4s3_chain_41000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 41000 200 (by omega) v4s3_step_41000 v4s3_chain_41200

theorem v4s3_chunk_40800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (40800 + t)) = true := by decide

theorem v4s3_step_40800 : forall j : Nat, 40800 <= j -> j < 41000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 40800 200 v4s3_chunk_40800

theorem v4s3_chain_40800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 40800 200 (by omega) v4s3_step_40800 v4s3_chain_41000

theorem v4s3_chunk_40600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (40600 + t)) = true := by decide

theorem v4s3_step_40600 : forall j : Nat, 40600 <= j -> j < 40800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 40600 200 v4s3_chunk_40600

theorem v4s3_chain_40600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 40600 200 (by omega) v4s3_step_40600 v4s3_chain_40800

theorem v4s3_chunk_40400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (40400 + t)) = true := by decide

theorem v4s3_step_40400 : forall j : Nat, 40400 <= j -> j < 40600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 40400 200 v4s3_chunk_40400

theorem v4s3_chain_40400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 40400 200 (by omega) v4s3_step_40400 v4s3_chain_40600

theorem v4s3_chunk_40200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (40200 + t)) = true := by decide

theorem v4s3_step_40200 : forall j : Nat, 40200 <= j -> j < 40400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 40200 200 v4s3_chunk_40200

theorem v4s3_chain_40200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 40200 200 (by omega) v4s3_step_40200 v4s3_chain_40400

theorem v4s3_chunk_40000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (40000 + t)) = true := by decide

theorem v4s3_step_40000 : forall j : Nat, 40000 <= j -> j < 40200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 40000 200 v4s3_chunk_40000

theorem v4s3_chain_40000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 40000 200 (by omega) v4s3_step_40000 v4s3_chain_40200

theorem v4s3_chunk_39800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (39800 + t)) = true := by decide

theorem v4s3_step_39800 : forall j : Nat, 39800 <= j -> j < 40000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 39800 200 v4s3_chunk_39800

theorem v4s3_chain_39800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 39800 200 (by omega) v4s3_step_39800 v4s3_chain_40000

theorem v4s3_chunk_39600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (39600 + t)) = true := by decide

theorem v4s3_step_39600 : forall j : Nat, 39600 <= j -> j < 39800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 39600 200 v4s3_chunk_39600

theorem v4s3_chain_39600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 39600 200 (by omega) v4s3_step_39600 v4s3_chain_39800

theorem v4s3_chunk_39400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (39400 + t)) = true := by decide

theorem v4s3_step_39400 : forall j : Nat, 39400 <= j -> j < 39600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 39400 200 v4s3_chunk_39400

theorem v4s3_chain_39400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 39400 200 (by omega) v4s3_step_39400 v4s3_chain_39600

theorem v4s3_chunk_39200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (39200 + t)) = true := by decide

theorem v4s3_step_39200 : forall j : Nat, 39200 <= j -> j < 39400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 39200 200 v4s3_chunk_39200

theorem v4s3_chain_39200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 39200 200 (by omega) v4s3_step_39200 v4s3_chain_39400

theorem v4s3_chunk_39000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (39000 + t)) = true := by decide

theorem v4s3_step_39000 : forall j : Nat, 39000 <= j -> j < 39200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 39000 200 v4s3_chunk_39000

theorem v4s3_chain_39000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 39000 200 (by omega) v4s3_step_39000 v4s3_chain_39200

theorem v4s3_chunk_38800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (38800 + t)) = true := by decide

theorem v4s3_step_38800 : forall j : Nat, 38800 <= j -> j < 39000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 38800 200 v4s3_chunk_38800

theorem v4s3_chain_38800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 38800 200 (by omega) v4s3_step_38800 v4s3_chain_39000

theorem v4s3_chunk_38600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (38600 + t)) = true := by decide

theorem v4s3_step_38600 : forall j : Nat, 38600 <= j -> j < 38800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 38600 200 v4s3_chunk_38600

theorem v4s3_chain_38600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 38600 200 (by omega) v4s3_step_38600 v4s3_chain_38800

theorem v4s3_chunk_38400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (38400 + t)) = true := by decide

theorem v4s3_step_38400 : forall j : Nat, 38400 <= j -> j < 38600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 38400 200 v4s3_chunk_38400

theorem v4s3_chain_38400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 38400 200 (by omega) v4s3_step_38400 v4s3_chain_38600

theorem v4s3_chunk_38200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (38200 + t)) = true := by decide

theorem v4s3_step_38200 : forall j : Nat, 38200 <= j -> j < 38400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 38200 200 v4s3_chunk_38200

theorem v4s3_chain_38200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 38200 200 (by omega) v4s3_step_38200 v4s3_chain_38400

theorem v4s3_chunk_38000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (38000 + t)) = true := by decide

theorem v4s3_step_38000 : forall j : Nat, 38000 <= j -> j < 38200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 38000 200 v4s3_chunk_38000

theorem v4s3_chain_38000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 38000 200 (by omega) v4s3_step_38000 v4s3_chain_38200

theorem v4s3_chunk_37800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (37800 + t)) = true := by decide

theorem v4s3_step_37800 : forall j : Nat, 37800 <= j -> j < 38000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 37800 200 v4s3_chunk_37800

theorem v4s3_chain_37800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 37800 200 (by omega) v4s3_step_37800 v4s3_chain_38000

theorem v4s3_chunk_37600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (37600 + t)) = true := by decide

theorem v4s3_step_37600 : forall j : Nat, 37600 <= j -> j < 37800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 37600 200 v4s3_chunk_37600

theorem v4s3_chain_37600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 37600 200 (by omega) v4s3_step_37600 v4s3_chain_37800

theorem v4s3_chunk_37400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (37400 + t)) = true := by decide

theorem v4s3_step_37400 : forall j : Nat, 37400 <= j -> j < 37600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 37400 200 v4s3_chunk_37400

theorem v4s3_chain_37400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 37400 200 (by omega) v4s3_step_37400 v4s3_chain_37600

theorem v4s3_chunk_37200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (37200 + t)) = true := by decide

theorem v4s3_step_37200 : forall j : Nat, 37200 <= j -> j < 37400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 37200 200 v4s3_chunk_37200

theorem v4s3_chain_37200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 37200 200 (by omega) v4s3_step_37200 v4s3_chain_37400

theorem v4s3_chunk_37000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (37000 + t)) = true := by decide

theorem v4s3_step_37000 : forall j : Nat, 37000 <= j -> j < 37200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 37000 200 v4s3_chunk_37000

theorem v4s3_chain_37000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 37000 200 (by omega) v4s3_step_37000 v4s3_chain_37200

theorem v4s3_chunk_36800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (36800 + t)) = true := by decide

theorem v4s3_step_36800 : forall j : Nat, 36800 <= j -> j < 37000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 36800 200 v4s3_chunk_36800

theorem v4s3_chain_36800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 36800 200 (by omega) v4s3_step_36800 v4s3_chain_37000

theorem v4s3_chunk_36600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (36600 + t)) = true := by decide

theorem v4s3_step_36600 : forall j : Nat, 36600 <= j -> j < 36800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 36600 200 v4s3_chunk_36600

theorem v4s3_chain_36600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 36600 200 (by omega) v4s3_step_36600 v4s3_chain_36800

theorem v4s3_chunk_36400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (36400 + t)) = true := by decide

theorem v4s3_step_36400 : forall j : Nat, 36400 <= j -> j < 36600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 36400 200 v4s3_chunk_36400

theorem v4s3_chain_36400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 36400 200 (by omega) v4s3_step_36400 v4s3_chain_36600

theorem v4s3_chunk_36200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (36200 + t)) = true := by decide

theorem v4s3_step_36200 : forall j : Nat, 36200 <= j -> j < 36400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 36200 200 v4s3_chunk_36200

theorem v4s3_chain_36200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 36200 200 (by omega) v4s3_step_36200 v4s3_chain_36400

theorem v4s3_chunk_36000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (36000 + t)) = true := by decide

theorem v4s3_step_36000 : forall j : Nat, 36000 <= j -> j < 36200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 36000 200 v4s3_chunk_36000

theorem v4s3_chain_36000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 36000 200 (by omega) v4s3_step_36000 v4s3_chain_36200

theorem v4s3_chunk_35800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (35800 + t)) = true := by decide

theorem v4s3_step_35800 : forall j : Nat, 35800 <= j -> j < 36000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 35800 200 v4s3_chunk_35800

theorem v4s3_chain_35800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 35800 200 (by omega) v4s3_step_35800 v4s3_chain_36000

theorem v4s3_chunk_35600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (35600 + t)) = true := by decide

theorem v4s3_step_35600 : forall j : Nat, 35600 <= j -> j < 35800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 35600 200 v4s3_chunk_35600

theorem v4s3_chain_35600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 35600 200 (by omega) v4s3_step_35600 v4s3_chain_35800

theorem v4s3_chunk_35400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (35400 + t)) = true := by decide

theorem v4s3_step_35400 : forall j : Nat, 35400 <= j -> j < 35600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 35400 200 v4s3_chunk_35400

theorem v4s3_chain_35400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 35400 200 (by omega) v4s3_step_35400 v4s3_chain_35600

theorem v4s3_chunk_35200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (35200 + t)) = true := by decide

theorem v4s3_step_35200 : forall j : Nat, 35200 <= j -> j < 35400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 35200 200 v4s3_chunk_35200

theorem v4s3_chain_35200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 35200 200 (by omega) v4s3_step_35200 v4s3_chain_35400

theorem v4s3_chunk_35000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (35000 + t)) = true := by decide

theorem v4s3_step_35000 : forall j : Nat, 35000 <= j -> j < 35200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 35000 200 v4s3_chunk_35000

theorem v4s3_chain_35000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 35000 200 (by omega) v4s3_step_35000 v4s3_chain_35200

theorem v4s3_chunk_34800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (34800 + t)) = true := by decide

theorem v4s3_step_34800 : forall j : Nat, 34800 <= j -> j < 35000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 34800 200 v4s3_chunk_34800

theorem v4s3_chain_34800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 34800 200 (by omega) v4s3_step_34800 v4s3_chain_35000

theorem v4s3_chunk_34600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (34600 + t)) = true := by decide

theorem v4s3_step_34600 : forall j : Nat, 34600 <= j -> j < 34800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 34600 200 v4s3_chunk_34600

theorem v4s3_chain_34600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 34600 200 (by omega) v4s3_step_34600 v4s3_chain_34800

theorem v4s3_chunk_34400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (34400 + t)) = true := by decide

theorem v4s3_step_34400 : forall j : Nat, 34400 <= j -> j < 34600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 34400 200 v4s3_chunk_34400

theorem v4s3_chain_34400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 34400 200 (by omega) v4s3_step_34400 v4s3_chain_34600

theorem v4s3_chunk_34200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (34200 + t)) = true := by decide

theorem v4s3_step_34200 : forall j : Nat, 34200 <= j -> j < 34400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 34200 200 v4s3_chunk_34200

theorem v4s3_chain_34200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 34200 200 (by omega) v4s3_step_34200 v4s3_chain_34400

theorem v4s3_chunk_34000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (34000 + t)) = true := by decide

theorem v4s3_step_34000 : forall j : Nat, 34000 <= j -> j < 34200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 34000 200 v4s3_chunk_34000

theorem v4s3_chain_34000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 34000 200 (by omega) v4s3_step_34000 v4s3_chain_34200

theorem v4s3_chunk_33800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (33800 + t)) = true := by decide

theorem v4s3_step_33800 : forall j : Nat, 33800 <= j -> j < 34000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 33800 200 v4s3_chunk_33800

theorem v4s3_chain_33800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 33800 200 (by omega) v4s3_step_33800 v4s3_chain_34000

theorem v4s3_chunk_33600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (33600 + t)) = true := by decide

theorem v4s3_step_33600 : forall j : Nat, 33600 <= j -> j < 33800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 33600 200 v4s3_chunk_33600

theorem v4s3_chain_33600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 33600 200 (by omega) v4s3_step_33600 v4s3_chain_33800

theorem v4s3_chunk_33400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (33400 + t)) = true := by decide

theorem v4s3_step_33400 : forall j : Nat, 33400 <= j -> j < 33600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 33400 200 v4s3_chunk_33400

theorem v4s3_chain_33400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 33400 200 (by omega) v4s3_step_33400 v4s3_chain_33600

theorem v4s3_chunk_33200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (33200 + t)) = true := by decide

theorem v4s3_step_33200 : forall j : Nat, 33200 <= j -> j < 33400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 33200 200 v4s3_chunk_33200

theorem v4s3_chain_33200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 33200 200 (by omega) v4s3_step_33200 v4s3_chain_33400

theorem v4s3_chunk_33000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (33000 + t)) = true := by decide

theorem v4s3_step_33000 : forall j : Nat, 33000 <= j -> j < 33200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 33000 200 v4s3_chunk_33000

theorem v4s3_chain_33000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 33000 200 (by omega) v4s3_step_33000 v4s3_chain_33200

theorem v4s3_chunk_32800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (32800 + t)) = true := by decide

theorem v4s3_step_32800 : forall j : Nat, 32800 <= j -> j < 33000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 32800 200 v4s3_chunk_32800

theorem v4s3_chain_32800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 32800 200 (by omega) v4s3_step_32800 v4s3_chain_33000

theorem v4s3_chunk_32600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (32600 + t)) = true := by decide

theorem v4s3_step_32600 : forall j : Nat, 32600 <= j -> j < 32800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 32600 200 v4s3_chunk_32600

theorem v4s3_chain_32600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 32600 200 (by omega) v4s3_step_32600 v4s3_chain_32800

theorem v4s3_chunk_32400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (32400 + t)) = true := by decide

theorem v4s3_step_32400 : forall j : Nat, 32400 <= j -> j < 32600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 32400 200 v4s3_chunk_32400

theorem v4s3_chain_32400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 32400 200 (by omega) v4s3_step_32400 v4s3_chain_32600

theorem v4s3_chunk_32200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (32200 + t)) = true := by decide

theorem v4s3_step_32200 : forall j : Nat, 32200 <= j -> j < 32400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 32200 200 v4s3_chunk_32200

theorem v4s3_chain_32200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 32200 200 (by omega) v4s3_step_32200 v4s3_chain_32400

theorem v4s3_chunk_32000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (32000 + t)) = true := by decide

theorem v4s3_step_32000 : forall j : Nat, 32000 <= j -> j < 32200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 32000 200 v4s3_chunk_32000

theorem v4s3_chain_32000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 32000 200 (by omega) v4s3_step_32000 v4s3_chain_32200

theorem v4s3_chunk_31800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (31800 + t)) = true := by decide

theorem v4s3_step_31800 : forall j : Nat, 31800 <= j -> j < 32000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 31800 200 v4s3_chunk_31800

theorem v4s3_chain_31800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 31800 200 (by omega) v4s3_step_31800 v4s3_chain_32000

theorem v4s3_chunk_31600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (31600 + t)) = true := by decide

theorem v4s3_step_31600 : forall j : Nat, 31600 <= j -> j < 31800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 31600 200 v4s3_chunk_31600

theorem v4s3_chain_31600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 31600 200 (by omega) v4s3_step_31600 v4s3_chain_31800

theorem v4s3_chunk_31400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (31400 + t)) = true := by decide

theorem v4s3_step_31400 : forall j : Nat, 31400 <= j -> j < 31600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 31400 200 v4s3_chunk_31400

theorem v4s3_chain_31400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 31400 200 (by omega) v4s3_step_31400 v4s3_chain_31600

theorem v4s3_chunk_31200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (31200 + t)) = true := by decide

theorem v4s3_step_31200 : forall j : Nat, 31200 <= j -> j < 31400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 31200 200 v4s3_chunk_31200

theorem v4s3_chain_31200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 31200 200 (by omega) v4s3_step_31200 v4s3_chain_31400

theorem v4s3_chunk_31000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (31000 + t)) = true := by decide

theorem v4s3_step_31000 : forall j : Nat, 31000 <= j -> j < 31200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 31000 200 v4s3_chunk_31000

theorem v4s3_chain_31000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 31000 200 (by omega) v4s3_step_31000 v4s3_chain_31200

theorem v4s3_chunk_30800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (30800 + t)) = true := by decide

theorem v4s3_step_30800 : forall j : Nat, 30800 <= j -> j < 31000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 30800 200 v4s3_chunk_30800

theorem v4s3_chain_30800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 30800 200 (by omega) v4s3_step_30800 v4s3_chain_31000

theorem v4s3_chunk_30600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (30600 + t)) = true := by decide

theorem v4s3_step_30600 : forall j : Nat, 30600 <= j -> j < 30800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 30600 200 v4s3_chunk_30600

theorem v4s3_chain_30600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 30600 200 (by omega) v4s3_step_30600 v4s3_chain_30800

theorem v4s3_chunk_30400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (30400 + t)) = true := by decide

theorem v4s3_step_30400 : forall j : Nat, 30400 <= j -> j < 30600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 30400 200 v4s3_chunk_30400

theorem v4s3_chain_30400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 30400 200 (by omega) v4s3_step_30400 v4s3_chain_30600

theorem v4s3_chunk_30200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (30200 + t)) = true := by decide

theorem v4s3_step_30200 : forall j : Nat, 30200 <= j -> j < 30400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 30200 200 v4s3_chunk_30200

theorem v4s3_chain_30200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 30200 200 (by omega) v4s3_step_30200 v4s3_chain_30400

theorem v4s3_chunk_30000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (30000 + t)) = true := by decide

theorem v4s3_step_30000 : forall j : Nat, 30000 <= j -> j < 30200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 30000 200 v4s3_chunk_30000

theorem v4s3_chain_30000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 30000 200 (by omega) v4s3_step_30000 v4s3_chain_30200

theorem v4s3_chunk_29800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (29800 + t)) = true := by decide

theorem v4s3_step_29800 : forall j : Nat, 29800 <= j -> j < 30000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 29800 200 v4s3_chunk_29800

theorem v4s3_chain_29800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 29800 200 (by omega) v4s3_step_29800 v4s3_chain_30000

theorem v4s3_chunk_29600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (29600 + t)) = true := by decide

theorem v4s3_step_29600 : forall j : Nat, 29600 <= j -> j < 29800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 29600 200 v4s3_chunk_29600

theorem v4s3_chain_29600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 29600 200 (by omega) v4s3_step_29600 v4s3_chain_29800

theorem v4s3_chunk_29400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (29400 + t)) = true := by decide

theorem v4s3_step_29400 : forall j : Nat, 29400 <= j -> j < 29600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 29400 200 v4s3_chunk_29400

theorem v4s3_chain_29400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 29400 200 (by omega) v4s3_step_29400 v4s3_chain_29600

theorem v4s3_chunk_29200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (29200 + t)) = true := by decide

theorem v4s3_step_29200 : forall j : Nat, 29200 <= j -> j < 29400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 29200 200 v4s3_chunk_29200

theorem v4s3_chain_29200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 29200 200 (by omega) v4s3_step_29200 v4s3_chain_29400

theorem v4s3_chunk_29000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (29000 + t)) = true := by decide

theorem v4s3_step_29000 : forall j : Nat, 29000 <= j -> j < 29200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 29000 200 v4s3_chunk_29000

theorem v4s3_chain_29000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 29000 200 (by omega) v4s3_step_29000 v4s3_chain_29200

theorem v4s3_chunk_28800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (28800 + t)) = true := by decide

theorem v4s3_step_28800 : forall j : Nat, 28800 <= j -> j < 29000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 28800 200 v4s3_chunk_28800

theorem v4s3_chain_28800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 28800 200 (by omega) v4s3_step_28800 v4s3_chain_29000

theorem v4s3_chunk_28600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (28600 + t)) = true := by decide

theorem v4s3_step_28600 : forall j : Nat, 28600 <= j -> j < 28800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 28600 200 v4s3_chunk_28600

theorem v4s3_chain_28600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 28600 200 (by omega) v4s3_step_28600 v4s3_chain_28800

theorem v4s3_chunk_28400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (28400 + t)) = true := by decide

theorem v4s3_step_28400 : forall j : Nat, 28400 <= j -> j < 28600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 28400 200 v4s3_chunk_28400

theorem v4s3_chain_28400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 28400 200 (by omega) v4s3_step_28400 v4s3_chain_28600

theorem v4s3_chunk_28200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (28200 + t)) = true := by decide

theorem v4s3_step_28200 : forall j : Nat, 28200 <= j -> j < 28400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 28200 200 v4s3_chunk_28200

theorem v4s3_chain_28200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 28200 200 (by omega) v4s3_step_28200 v4s3_chain_28400

theorem v4s3_chunk_28000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (28000 + t)) = true := by decide

theorem v4s3_step_28000 : forall j : Nat, 28000 <= j -> j < 28200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 28000 200 v4s3_chunk_28000

theorem v4s3_chain_28000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 28000 200 (by omega) v4s3_step_28000 v4s3_chain_28200

theorem v4s3_chunk_27800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (27800 + t)) = true := by decide

theorem v4s3_step_27800 : forall j : Nat, 27800 <= j -> j < 28000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 27800 200 v4s3_chunk_27800

theorem v4s3_chain_27800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 27800 200 (by omega) v4s3_step_27800 v4s3_chain_28000

theorem v4s3_chunk_27600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (27600 + t)) = true := by decide

theorem v4s3_step_27600 : forall j : Nat, 27600 <= j -> j < 27800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 27600 200 v4s3_chunk_27600

theorem v4s3_chain_27600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 27600 200 (by omega) v4s3_step_27600 v4s3_chain_27800

theorem v4s3_chunk_27400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (27400 + t)) = true := by decide

theorem v4s3_step_27400 : forall j : Nat, 27400 <= j -> j < 27600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 27400 200 v4s3_chunk_27400

theorem v4s3_chain_27400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 27400 200 (by omega) v4s3_step_27400 v4s3_chain_27600

theorem v4s3_chunk_27200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (27200 + t)) = true := by decide

theorem v4s3_step_27200 : forall j : Nat, 27200 <= j -> j < 27400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 27200 200 v4s3_chunk_27200

theorem v4s3_chain_27200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 27200 200 (by omega) v4s3_step_27200 v4s3_chain_27400

theorem v4s3_chunk_27000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (27000 + t)) = true := by decide

theorem v4s3_step_27000 : forall j : Nat, 27000 <= j -> j < 27200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 27000 200 v4s3_chunk_27000

theorem v4s3_chain_27000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 27000 200 (by omega) v4s3_step_27000 v4s3_chain_27200

theorem v4s3_chunk_26800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (26800 + t)) = true := by decide

theorem v4s3_step_26800 : forall j : Nat, 26800 <= j -> j < 27000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 26800 200 v4s3_chunk_26800

theorem v4s3_chain_26800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 26800 200 (by omega) v4s3_step_26800 v4s3_chain_27000

theorem v4s3_chunk_26600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (26600 + t)) = true := by decide

theorem v4s3_step_26600 : forall j : Nat, 26600 <= j -> j < 26800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 26600 200 v4s3_chunk_26600

theorem v4s3_chain_26600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 26600 200 (by omega) v4s3_step_26600 v4s3_chain_26800

theorem v4s3_chunk_26400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (26400 + t)) = true := by decide

theorem v4s3_step_26400 : forall j : Nat, 26400 <= j -> j < 26600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 26400 200 v4s3_chunk_26400

theorem v4s3_chain_26400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 26400 200 (by omega) v4s3_step_26400 v4s3_chain_26600

theorem v4s3_chunk_26200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (26200 + t)) = true := by decide

theorem v4s3_step_26200 : forall j : Nat, 26200 <= j -> j < 26400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 26200 200 v4s3_chunk_26200

theorem v4s3_chain_26200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 26200 200 (by omega) v4s3_step_26200 v4s3_chain_26400

theorem v4s3_chunk_26000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (26000 + t)) = true := by decide

theorem v4s3_step_26000 : forall j : Nat, 26000 <= j -> j < 26200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 26000 200 v4s3_chunk_26000

theorem v4s3_chain_26000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 26000 200 (by omega) v4s3_step_26000 v4s3_chain_26200

theorem v4s3_chunk_25800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (25800 + t)) = true := by decide

theorem v4s3_step_25800 : forall j : Nat, 25800 <= j -> j < 26000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 25800 200 v4s3_chunk_25800

theorem v4s3_chain_25800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 25800 200 (by omega) v4s3_step_25800 v4s3_chain_26000

theorem v4s3_chunk_25600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (25600 + t)) = true := by decide

theorem v4s3_step_25600 : forall j : Nat, 25600 <= j -> j < 25800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 25600 200 v4s3_chunk_25600

theorem v4s3_chain_25600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 25600 200 (by omega) v4s3_step_25600 v4s3_chain_25800

theorem v4s3_chunk_25400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (25400 + t)) = true := by decide

theorem v4s3_step_25400 : forall j : Nat, 25400 <= j -> j < 25600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 25400 200 v4s3_chunk_25400

theorem v4s3_chain_25400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 25400 200 (by omega) v4s3_step_25400 v4s3_chain_25600

theorem v4s3_chunk_25200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (25200 + t)) = true := by decide

theorem v4s3_step_25200 : forall j : Nat, 25200 <= j -> j < 25400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 25200 200 v4s3_chunk_25200

theorem v4s3_chain_25200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 25200 200 (by omega) v4s3_step_25200 v4s3_chain_25400

theorem v4s3_chunk_25000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (25000 + t)) = true := by decide

theorem v4s3_step_25000 : forall j : Nat, 25000 <= j -> j < 25200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 25000 200 v4s3_chunk_25000

theorem v4s3_chain_25000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 25000 200 (by omega) v4s3_step_25000 v4s3_chain_25200

theorem v4s3_chunk_24800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (24800 + t)) = true := by decide

theorem v4s3_step_24800 : forall j : Nat, 24800 <= j -> j < 25000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 24800 200 v4s3_chunk_24800

theorem v4s3_chain_24800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 24800 200 (by omega) v4s3_step_24800 v4s3_chain_25000

theorem v4s3_chunk_24600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (24600 + t)) = true := by decide

theorem v4s3_step_24600 : forall j : Nat, 24600 <= j -> j < 24800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 24600 200 v4s3_chunk_24600

theorem v4s3_chain_24600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 24600 200 (by omega) v4s3_step_24600 v4s3_chain_24800

theorem v4s3_chunk_24400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (24400 + t)) = true := by decide

theorem v4s3_step_24400 : forall j : Nat, 24400 <= j -> j < 24600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 24400 200 v4s3_chunk_24400

theorem v4s3_chain_24400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 24400 200 (by omega) v4s3_step_24400 v4s3_chain_24600

theorem v4s3_chunk_24200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (24200 + t)) = true := by decide

theorem v4s3_step_24200 : forall j : Nat, 24200 <= j -> j < 24400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 24200 200 v4s3_chunk_24200

theorem v4s3_chain_24200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 24200 200 (by omega) v4s3_step_24200 v4s3_chain_24400

theorem v4s3_chunk_24000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (24000 + t)) = true := by decide

theorem v4s3_step_24000 : forall j : Nat, 24000 <= j -> j < 24200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 24000 200 v4s3_chunk_24000

theorem v4s3_chain_24000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 24000 200 (by omega) v4s3_step_24000 v4s3_chain_24200

theorem v4s3_chunk_23800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (23800 + t)) = true := by decide

theorem v4s3_step_23800 : forall j : Nat, 23800 <= j -> j < 24000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 23800 200 v4s3_chunk_23800

theorem v4s3_chain_23800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 23800 200 (by omega) v4s3_step_23800 v4s3_chain_24000

theorem v4s3_chunk_23600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (23600 + t)) = true := by decide

theorem v4s3_step_23600 : forall j : Nat, 23600 <= j -> j < 23800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 23600 200 v4s3_chunk_23600

theorem v4s3_chain_23600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 23600 200 (by omega) v4s3_step_23600 v4s3_chain_23800

theorem v4s3_chunk_23400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (23400 + t)) = true := by decide

theorem v4s3_step_23400 : forall j : Nat, 23400 <= j -> j < 23600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 23400 200 v4s3_chunk_23400

theorem v4s3_chain_23400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 23400 200 (by omega) v4s3_step_23400 v4s3_chain_23600

theorem v4s3_chunk_23200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (23200 + t)) = true := by decide

theorem v4s3_step_23200 : forall j : Nat, 23200 <= j -> j < 23400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 23200 200 v4s3_chunk_23200

theorem v4s3_chain_23200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 23200 200 (by omega) v4s3_step_23200 v4s3_chain_23400

theorem v4s3_chunk_23000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (23000 + t)) = true := by decide

theorem v4s3_step_23000 : forall j : Nat, 23000 <= j -> j < 23200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 23000 200 v4s3_chunk_23000

theorem v4s3_chain_23000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 23000 200 (by omega) v4s3_step_23000 v4s3_chain_23200

theorem v4s3_chunk_22800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (22800 + t)) = true := by decide

theorem v4s3_step_22800 : forall j : Nat, 22800 <= j -> j < 23000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 22800 200 v4s3_chunk_22800

theorem v4s3_chain_22800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 22800 200 (by omega) v4s3_step_22800 v4s3_chain_23000

theorem v4s3_chunk_22600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (22600 + t)) = true := by decide

theorem v4s3_step_22600 : forall j : Nat, 22600 <= j -> j < 22800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 22600 200 v4s3_chunk_22600

theorem v4s3_chain_22600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 22600 200 (by omega) v4s3_step_22600 v4s3_chain_22800

theorem v4s3_chunk_22400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (22400 + t)) = true := by decide

theorem v4s3_step_22400 : forall j : Nat, 22400 <= j -> j < 22600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 22400 200 v4s3_chunk_22400

theorem v4s3_chain_22400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 22400 200 (by omega) v4s3_step_22400 v4s3_chain_22600

theorem v4s3_chunk_22200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (22200 + t)) = true := by decide

theorem v4s3_step_22200 : forall j : Nat, 22200 <= j -> j < 22400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 22200 200 v4s3_chunk_22200

theorem v4s3_chain_22200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 22200 200 (by omega) v4s3_step_22200 v4s3_chain_22400

theorem v4s3_chunk_22000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (22000 + t)) = true := by decide

theorem v4s3_step_22000 : forall j : Nat, 22000 <= j -> j < 22200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 22000 200 v4s3_chunk_22000

theorem v4s3_chain_22000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 22000 200 (by omega) v4s3_step_22000 v4s3_chain_22200

theorem v4s3_chunk_21800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (21800 + t)) = true := by decide

theorem v4s3_step_21800 : forall j : Nat, 21800 <= j -> j < 22000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 21800 200 v4s3_chunk_21800

theorem v4s3_chain_21800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 21800 200 (by omega) v4s3_step_21800 v4s3_chain_22000

theorem v4s3_chunk_21600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (21600 + t)) = true := by decide

theorem v4s3_step_21600 : forall j : Nat, 21600 <= j -> j < 21800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 21600 200 v4s3_chunk_21600

theorem v4s3_chain_21600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 21600 200 (by omega) v4s3_step_21600 v4s3_chain_21800

theorem v4s3_chunk_21400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (21400 + t)) = true := by decide

theorem v4s3_step_21400 : forall j : Nat, 21400 <= j -> j < 21600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 21400 200 v4s3_chunk_21400

theorem v4s3_chain_21400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 21400 200 (by omega) v4s3_step_21400 v4s3_chain_21600

theorem v4s3_chunk_21200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (21200 + t)) = true := by decide

theorem v4s3_step_21200 : forall j : Nat, 21200 <= j -> j < 21400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 21200 200 v4s3_chunk_21200

theorem v4s3_chain_21200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 21200 200 (by omega) v4s3_step_21200 v4s3_chain_21400

theorem v4s3_chunk_21000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (21000 + t)) = true := by decide

theorem v4s3_step_21000 : forall j : Nat, 21000 <= j -> j < 21200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 21000 200 v4s3_chunk_21000

theorem v4s3_chain_21000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 21000 200 (by omega) v4s3_step_21000 v4s3_chain_21200

theorem v4s3_chunk_20800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (20800 + t)) = true := by decide

theorem v4s3_step_20800 : forall j : Nat, 20800 <= j -> j < 21000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 20800 200 v4s3_chunk_20800

theorem v4s3_chain_20800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 20800 200 (by omega) v4s3_step_20800 v4s3_chain_21000

theorem v4s3_chunk_20600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (20600 + t)) = true := by decide

theorem v4s3_step_20600 : forall j : Nat, 20600 <= j -> j < 20800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 20600 200 v4s3_chunk_20600

theorem v4s3_chain_20600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 20600 200 (by omega) v4s3_step_20600 v4s3_chain_20800

theorem v4s3_chunk_20400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (20400 + t)) = true := by decide

theorem v4s3_step_20400 : forall j : Nat, 20400 <= j -> j < 20600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 20400 200 v4s3_chunk_20400

theorem v4s3_chain_20400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 20400 200 (by omega) v4s3_step_20400 v4s3_chain_20600

theorem v4s3_chunk_20200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (20200 + t)) = true := by decide

theorem v4s3_step_20200 : forall j : Nat, 20200 <= j -> j < 20400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 20200 200 v4s3_chunk_20200

theorem v4s3_chain_20200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 20200 200 (by omega) v4s3_step_20200 v4s3_chain_20400

theorem v4s3_chunk_20000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (20000 + t)) = true := by decide

theorem v4s3_step_20000 : forall j : Nat, 20000 <= j -> j < 20200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 20000 200 v4s3_chunk_20000

theorem v4s3_chain_20000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 20000 200 (by omega) v4s3_step_20000 v4s3_chain_20200

theorem v4s3_chunk_19800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (19800 + t)) = true := by decide

theorem v4s3_step_19800 : forall j : Nat, 19800 <= j -> j < 20000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 19800 200 v4s3_chunk_19800

theorem v4s3_chain_19800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 19800 200 (by omega) v4s3_step_19800 v4s3_chain_20000

theorem v4s3_chunk_19600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (19600 + t)) = true := by decide

theorem v4s3_step_19600 : forall j : Nat, 19600 <= j -> j < 19800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 19600 200 v4s3_chunk_19600

theorem v4s3_chain_19600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 19600 200 (by omega) v4s3_step_19600 v4s3_chain_19800

theorem v4s3_chunk_19400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (19400 + t)) = true := by decide

theorem v4s3_step_19400 : forall j : Nat, 19400 <= j -> j < 19600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 19400 200 v4s3_chunk_19400

theorem v4s3_chain_19400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 19400 200 (by omega) v4s3_step_19400 v4s3_chain_19600

theorem v4s3_chunk_19200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (19200 + t)) = true := by decide

theorem v4s3_step_19200 : forall j : Nat, 19200 <= j -> j < 19400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 19200 200 v4s3_chunk_19200

theorem v4s3_chain_19200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 19200 200 (by omega) v4s3_step_19200 v4s3_chain_19400

theorem v4s3_chunk_19000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (19000 + t)) = true := by decide

theorem v4s3_step_19000 : forall j : Nat, 19000 <= j -> j < 19200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 19000 200 v4s3_chunk_19000

theorem v4s3_chain_19000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 19000 200 (by omega) v4s3_step_19000 v4s3_chain_19200

theorem v4s3_chunk_18800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (18800 + t)) = true := by decide

theorem v4s3_step_18800 : forall j : Nat, 18800 <= j -> j < 19000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 18800 200 v4s3_chunk_18800

theorem v4s3_chain_18800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 18800 200 (by omega) v4s3_step_18800 v4s3_chain_19000

theorem v4s3_chunk_18600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (18600 + t)) = true := by decide

theorem v4s3_step_18600 : forall j : Nat, 18600 <= j -> j < 18800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 18600 200 v4s3_chunk_18600

theorem v4s3_chain_18600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 18600 200 (by omega) v4s3_step_18600 v4s3_chain_18800

theorem v4s3_chunk_18400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (18400 + t)) = true := by decide

theorem v4s3_step_18400 : forall j : Nat, 18400 <= j -> j < 18600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 18400 200 v4s3_chunk_18400

theorem v4s3_chain_18400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 18400 200 (by omega) v4s3_step_18400 v4s3_chain_18600

theorem v4s3_chunk_18200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (18200 + t)) = true := by decide

theorem v4s3_step_18200 : forall j : Nat, 18200 <= j -> j < 18400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 18200 200 v4s3_chunk_18200

theorem v4s3_chain_18200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 18200 200 (by omega) v4s3_step_18200 v4s3_chain_18400

theorem v4s3_chunk_18000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (18000 + t)) = true := by decide

theorem v4s3_step_18000 : forall j : Nat, 18000 <= j -> j < 18200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 18000 200 v4s3_chunk_18000

theorem v4s3_chain_18000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 18000 200 (by omega) v4s3_step_18000 v4s3_chain_18200

theorem v4s3_chunk_17800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (17800 + t)) = true := by decide

theorem v4s3_step_17800 : forall j : Nat, 17800 <= j -> j < 18000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 17800 200 v4s3_chunk_17800

theorem v4s3_chain_17800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 17800 200 (by omega) v4s3_step_17800 v4s3_chain_18000

theorem v4s3_chunk_17600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (17600 + t)) = true := by decide

theorem v4s3_step_17600 : forall j : Nat, 17600 <= j -> j < 17800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 17600 200 v4s3_chunk_17600

theorem v4s3_chain_17600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 17600 200 (by omega) v4s3_step_17600 v4s3_chain_17800

theorem v4s3_chunk_17400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (17400 + t)) = true := by decide

theorem v4s3_step_17400 : forall j : Nat, 17400 <= j -> j < 17600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 17400 200 v4s3_chunk_17400

theorem v4s3_chain_17400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 17400 200 (by omega) v4s3_step_17400 v4s3_chain_17600

theorem v4s3_chunk_17200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (17200 + t)) = true := by decide

theorem v4s3_step_17200 : forall j : Nat, 17200 <= j -> j < 17400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 17200 200 v4s3_chunk_17200

theorem v4s3_chain_17200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 17200 200 (by omega) v4s3_step_17200 v4s3_chain_17400

theorem v4s3_chunk_17000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (17000 + t)) = true := by decide

theorem v4s3_step_17000 : forall j : Nat, 17000 <= j -> j < 17200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 17000 200 v4s3_chunk_17000

theorem v4s3_chain_17000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 17000 200 (by omega) v4s3_step_17000 v4s3_chain_17200

theorem v4s3_chunk_16800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (16800 + t)) = true := by decide

theorem v4s3_step_16800 : forall j : Nat, 16800 <= j -> j < 17000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 16800 200 v4s3_chunk_16800

theorem v4s3_chain_16800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 16800 200 (by omega) v4s3_step_16800 v4s3_chain_17000

theorem v4s3_chunk_16600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (16600 + t)) = true := by decide

theorem v4s3_step_16600 : forall j : Nat, 16600 <= j -> j < 16800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 16600 200 v4s3_chunk_16600

theorem v4s3_chain_16600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 16600 200 (by omega) v4s3_step_16600 v4s3_chain_16800

theorem v4s3_chunk_16400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (16400 + t)) = true := by decide

theorem v4s3_step_16400 : forall j : Nat, 16400 <= j -> j < 16600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 16400 200 v4s3_chunk_16400

theorem v4s3_chain_16400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 16400 200 (by omega) v4s3_step_16400 v4s3_chain_16600

theorem v4s3_chunk_16200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (16200 + t)) = true := by decide

theorem v4s3_step_16200 : forall j : Nat, 16200 <= j -> j < 16400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 16200 200 v4s3_chunk_16200

theorem v4s3_chain_16200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 16200 200 (by omega) v4s3_step_16200 v4s3_chain_16400

theorem v4s3_chunk_16000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (16000 + t)) = true := by decide

theorem v4s3_step_16000 : forall j : Nat, 16000 <= j -> j < 16200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 16000 200 v4s3_chunk_16000

theorem v4s3_chain_16000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 16000 200 (by omega) v4s3_step_16000 v4s3_chain_16200

theorem v4s3_chunk_15800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (15800 + t)) = true := by decide

theorem v4s3_step_15800 : forall j : Nat, 15800 <= j -> j < 16000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 15800 200 v4s3_chunk_15800

theorem v4s3_chain_15800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 15800 200 (by omega) v4s3_step_15800 v4s3_chain_16000

theorem v4s3_chunk_15600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (15600 + t)) = true := by decide

theorem v4s3_step_15600 : forall j : Nat, 15600 <= j -> j < 15800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 15600 200 v4s3_chunk_15600

theorem v4s3_chain_15600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 15600 200 (by omega) v4s3_step_15600 v4s3_chain_15800

theorem v4s3_chunk_15400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (15400 + t)) = true := by decide

theorem v4s3_step_15400 : forall j : Nat, 15400 <= j -> j < 15600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 15400 200 v4s3_chunk_15400

theorem v4s3_chain_15400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 15400 200 (by omega) v4s3_step_15400 v4s3_chain_15600

theorem v4s3_chunk_15200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (15200 + t)) = true := by decide

theorem v4s3_step_15200 : forall j : Nat, 15200 <= j -> j < 15400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 15200 200 v4s3_chunk_15200

theorem v4s3_chain_15200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 15200 200 (by omega) v4s3_step_15200 v4s3_chain_15400

theorem v4s3_chunk_15000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (15000 + t)) = true := by decide

theorem v4s3_step_15000 : forall j : Nat, 15000 <= j -> j < 15200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 15000 200 v4s3_chunk_15000

theorem v4s3_chain_15000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 15000 200 (by omega) v4s3_step_15000 v4s3_chain_15200

theorem v4s3_chunk_14800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (14800 + t)) = true := by decide

theorem v4s3_step_14800 : forall j : Nat, 14800 <= j -> j < 15000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 14800 200 v4s3_chunk_14800

theorem v4s3_chain_14800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 14800 200 (by omega) v4s3_step_14800 v4s3_chain_15000

theorem v4s3_chunk_14600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (14600 + t)) = true := by decide

theorem v4s3_step_14600 : forall j : Nat, 14600 <= j -> j < 14800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 14600 200 v4s3_chunk_14600

theorem v4s3_chain_14600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 14600 200 (by omega) v4s3_step_14600 v4s3_chain_14800

theorem v4s3_chunk_14400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (14400 + t)) = true := by decide

theorem v4s3_step_14400 : forall j : Nat, 14400 <= j -> j < 14600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 14400 200 v4s3_chunk_14400

theorem v4s3_chain_14400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 14400 200 (by omega) v4s3_step_14400 v4s3_chain_14600

theorem v4s3_chunk_14200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (14200 + t)) = true := by decide

theorem v4s3_step_14200 : forall j : Nat, 14200 <= j -> j < 14400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 14200 200 v4s3_chunk_14200

theorem v4s3_chain_14200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 14200 200 (by omega) v4s3_step_14200 v4s3_chain_14400

theorem v4s3_chunk_14000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (14000 + t)) = true := by decide

theorem v4s3_step_14000 : forall j : Nat, 14000 <= j -> j < 14200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 14000 200 v4s3_chunk_14000

theorem v4s3_chain_14000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 14000 200 (by omega) v4s3_step_14000 v4s3_chain_14200

theorem v4s3_chunk_13800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (13800 + t)) = true := by decide

theorem v4s3_step_13800 : forall j : Nat, 13800 <= j -> j < 14000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 13800 200 v4s3_chunk_13800

theorem v4s3_chain_13800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 13800 200 (by omega) v4s3_step_13800 v4s3_chain_14000

theorem v4s3_chunk_13600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (13600 + t)) = true := by decide

theorem v4s3_step_13600 : forall j : Nat, 13600 <= j -> j < 13800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 13600 200 v4s3_chunk_13600

theorem v4s3_chain_13600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 13600 200 (by omega) v4s3_step_13600 v4s3_chain_13800

theorem v4s3_chunk_13400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (13400 + t)) = true := by decide

theorem v4s3_step_13400 : forall j : Nat, 13400 <= j -> j < 13600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 13400 200 v4s3_chunk_13400

theorem v4s3_chain_13400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 13400 200 (by omega) v4s3_step_13400 v4s3_chain_13600

theorem v4s3_chunk_13200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (13200 + t)) = true := by decide

theorem v4s3_step_13200 : forall j : Nat, 13200 <= j -> j < 13400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 13200 200 v4s3_chunk_13200

theorem v4s3_chain_13200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 13200 200 (by omega) v4s3_step_13200 v4s3_chain_13400

theorem v4s3_chunk_13000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (13000 + t)) = true := by decide

theorem v4s3_step_13000 : forall j : Nat, 13000 <= j -> j < 13200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 13000 200 v4s3_chunk_13000

theorem v4s3_chain_13000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 13000 200 (by omega) v4s3_step_13000 v4s3_chain_13200

theorem v4s3_chunk_12800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (12800 + t)) = true := by decide

theorem v4s3_step_12800 : forall j : Nat, 12800 <= j -> j < 13000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 12800 200 v4s3_chunk_12800

theorem v4s3_chain_12800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 12800 200 (by omega) v4s3_step_12800 v4s3_chain_13000

theorem v4s3_chunk_12600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (12600 + t)) = true := by decide

theorem v4s3_step_12600 : forall j : Nat, 12600 <= j -> j < 12800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 12600 200 v4s3_chunk_12600

theorem v4s3_chain_12600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 12600 200 (by omega) v4s3_step_12600 v4s3_chain_12800

theorem v4s3_chunk_12400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (12400 + t)) = true := by decide

theorem v4s3_step_12400 : forall j : Nat, 12400 <= j -> j < 12600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 12400 200 v4s3_chunk_12400

theorem v4s3_chain_12400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 12400 200 (by omega) v4s3_step_12400 v4s3_chain_12600

theorem v4s3_chunk_12200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (12200 + t)) = true := by decide

theorem v4s3_step_12200 : forall j : Nat, 12200 <= j -> j < 12400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 12200 200 v4s3_chunk_12200

theorem v4s3_chain_12200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 12200 200 (by omega) v4s3_step_12200 v4s3_chain_12400

theorem v4s3_chunk_12000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (12000 + t)) = true := by decide

theorem v4s3_step_12000 : forall j : Nat, 12000 <= j -> j < 12200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 12000 200 v4s3_chunk_12000

theorem v4s3_chain_12000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 12000 200 (by omega) v4s3_step_12000 v4s3_chain_12200

theorem v4s3_chunk_11800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (11800 + t)) = true := by decide

theorem v4s3_step_11800 : forall j : Nat, 11800 <= j -> j < 12000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 11800 200 v4s3_chunk_11800

theorem v4s3_chain_11800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 11800 200 (by omega) v4s3_step_11800 v4s3_chain_12000

theorem v4s3_chunk_11600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (11600 + t)) = true := by decide

theorem v4s3_step_11600 : forall j : Nat, 11600 <= j -> j < 11800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 11600 200 v4s3_chunk_11600

theorem v4s3_chain_11600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 11600 200 (by omega) v4s3_step_11600 v4s3_chain_11800

theorem v4s3_chunk_11400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (11400 + t)) = true := by decide

theorem v4s3_step_11400 : forall j : Nat, 11400 <= j -> j < 11600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 11400 200 v4s3_chunk_11400

theorem v4s3_chain_11400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 11400 200 (by omega) v4s3_step_11400 v4s3_chain_11600

theorem v4s3_chunk_11200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (11200 + t)) = true := by decide

theorem v4s3_step_11200 : forall j : Nat, 11200 <= j -> j < 11400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 11200 200 v4s3_chunk_11200

theorem v4s3_chain_11200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 11200 200 (by omega) v4s3_step_11200 v4s3_chain_11400

theorem v4s3_chunk_11000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (11000 + t)) = true := by decide

theorem v4s3_step_11000 : forall j : Nat, 11000 <= j -> j < 11200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 11000 200 v4s3_chunk_11000

theorem v4s3_chain_11000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 11000 200 (by omega) v4s3_step_11000 v4s3_chain_11200

theorem v4s3_chunk_10800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (10800 + t)) = true := by decide

theorem v4s3_step_10800 : forall j : Nat, 10800 <= j -> j < 11000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 10800 200 v4s3_chunk_10800

theorem v4s3_chain_10800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 10800 200 (by omega) v4s3_step_10800 v4s3_chain_11000

theorem v4s3_chunk_10600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (10600 + t)) = true := by decide

theorem v4s3_step_10600 : forall j : Nat, 10600 <= j -> j < 10800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 10600 200 v4s3_chunk_10600

theorem v4s3_chain_10600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 10600 200 (by omega) v4s3_step_10600 v4s3_chain_10800

theorem v4s3_chunk_10400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (10400 + t)) = true := by decide

theorem v4s3_step_10400 : forall j : Nat, 10400 <= j -> j < 10600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 10400 200 v4s3_chunk_10400

theorem v4s3_chain_10400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 10400 200 (by omega) v4s3_step_10400 v4s3_chain_10600

theorem v4s3_chunk_10200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (10200 + t)) = true := by decide

theorem v4s3_step_10200 : forall j : Nat, 10200 <= j -> j < 10400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 10200 200 v4s3_chunk_10200

theorem v4s3_chain_10200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 10200 200 (by omega) v4s3_step_10200 v4s3_chain_10400

theorem v4s3_chunk_10000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (10000 + t)) = true := by decide

theorem v4s3_step_10000 : forall j : Nat, 10000 <= j -> j < 10200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 10000 200 v4s3_chunk_10000

theorem v4s3_chain_10000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 10000 200 (by omega) v4s3_step_10000 v4s3_chain_10200

theorem v4s3_chunk_9800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (9800 + t)) = true := by decide

theorem v4s3_step_9800 : forall j : Nat, 9800 <= j -> j < 10000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 9800 200 v4s3_chunk_9800

theorem v4s3_chain_9800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 9800 200 (by omega) v4s3_step_9800 v4s3_chain_10000

theorem v4s3_chunk_9600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (9600 + t)) = true := by decide

theorem v4s3_step_9600 : forall j : Nat, 9600 <= j -> j < 9800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 9600 200 v4s3_chunk_9600

theorem v4s3_chain_9600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 9600 200 (by omega) v4s3_step_9600 v4s3_chain_9800

theorem v4s3_chunk_9400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (9400 + t)) = true := by decide

theorem v4s3_step_9400 : forall j : Nat, 9400 <= j -> j < 9600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 9400 200 v4s3_chunk_9400

theorem v4s3_chain_9400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 9400 200 (by omega) v4s3_step_9400 v4s3_chain_9600

theorem v4s3_chunk_9200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (9200 + t)) = true := by decide

theorem v4s3_step_9200 : forall j : Nat, 9200 <= j -> j < 9400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 9200 200 v4s3_chunk_9200

theorem v4s3_chain_9200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 9200 200 (by omega) v4s3_step_9200 v4s3_chain_9400

theorem v4s3_chunk_9000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (9000 + t)) = true := by decide

theorem v4s3_step_9000 : forall j : Nat, 9000 <= j -> j < 9200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 9000 200 v4s3_chunk_9000

theorem v4s3_chain_9000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 9000 200 (by omega) v4s3_step_9000 v4s3_chain_9200

theorem v4s3_chunk_8800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (8800 + t)) = true := by decide

theorem v4s3_step_8800 : forall j : Nat, 8800 <= j -> j < 9000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 8800 200 v4s3_chunk_8800

theorem v4s3_chain_8800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 8800 200 (by omega) v4s3_step_8800 v4s3_chain_9000

theorem v4s3_chunk_8600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (8600 + t)) = true := by decide

theorem v4s3_step_8600 : forall j : Nat, 8600 <= j -> j < 8800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 8600 200 v4s3_chunk_8600

theorem v4s3_chain_8600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 8600 200 (by omega) v4s3_step_8600 v4s3_chain_8800

theorem v4s3_chunk_8400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (8400 + t)) = true := by decide

theorem v4s3_step_8400 : forall j : Nat, 8400 <= j -> j < 8600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 8400 200 v4s3_chunk_8400

theorem v4s3_chain_8400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 8400 200 (by omega) v4s3_step_8400 v4s3_chain_8600

theorem v4s3_chunk_8200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (8200 + t)) = true := by decide

theorem v4s3_step_8200 : forall j : Nat, 8200 <= j -> j < 8400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 8200 200 v4s3_chunk_8200

theorem v4s3_chain_8200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 8200 200 (by omega) v4s3_step_8200 v4s3_chain_8400

theorem v4s3_chunk_8000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (8000 + t)) = true := by decide

theorem v4s3_step_8000 : forall j : Nat, 8000 <= j -> j < 8200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 8000 200 v4s3_chunk_8000

theorem v4s3_chain_8000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 8000 200 (by omega) v4s3_step_8000 v4s3_chain_8200

theorem v4s3_chunk_7800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (7800 + t)) = true := by decide

theorem v4s3_step_7800 : forall j : Nat, 7800 <= j -> j < 8000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 7800 200 v4s3_chunk_7800

theorem v4s3_chain_7800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 7800 200 (by omega) v4s3_step_7800 v4s3_chain_8000

theorem v4s3_chunk_7600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (7600 + t)) = true := by decide

theorem v4s3_step_7600 : forall j : Nat, 7600 <= j -> j < 7800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 7600 200 v4s3_chunk_7600

theorem v4s3_chain_7600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 7600 200 (by omega) v4s3_step_7600 v4s3_chain_7800

theorem v4s3_chunk_7400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (7400 + t)) = true := by decide

theorem v4s3_step_7400 : forall j : Nat, 7400 <= j -> j < 7600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 7400 200 v4s3_chunk_7400

theorem v4s3_chain_7400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 7400 200 (by omega) v4s3_step_7400 v4s3_chain_7600

theorem v4s3_chunk_7200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (7200 + t)) = true := by decide

theorem v4s3_step_7200 : forall j : Nat, 7200 <= j -> j < 7400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 7200 200 v4s3_chunk_7200

theorem v4s3_chain_7200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 7200 200 (by omega) v4s3_step_7200 v4s3_chain_7400

theorem v4s3_chunk_7000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (7000 + t)) = true := by decide

theorem v4s3_step_7000 : forall j : Nat, 7000 <= j -> j < 7200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 7000 200 v4s3_chunk_7000

theorem v4s3_chain_7000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 7000 200 (by omega) v4s3_step_7000 v4s3_chain_7200

theorem v4s3_chunk_6800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (6800 + t)) = true := by decide

theorem v4s3_step_6800 : forall j : Nat, 6800 <= j -> j < 7000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 6800 200 v4s3_chunk_6800

theorem v4s3_chain_6800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 6800 200 (by omega) v4s3_step_6800 v4s3_chain_7000

theorem v4s3_chunk_6600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (6600 + t)) = true := by decide

theorem v4s3_step_6600 : forall j : Nat, 6600 <= j -> j < 6800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 6600 200 v4s3_chunk_6600

theorem v4s3_chain_6600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 6600 200 (by omega) v4s3_step_6600 v4s3_chain_6800

theorem v4s3_chunk_6400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (6400 + t)) = true := by decide

theorem v4s3_step_6400 : forall j : Nat, 6400 <= j -> j < 6600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 6400 200 v4s3_chunk_6400

theorem v4s3_chain_6400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 6400 200 (by omega) v4s3_step_6400 v4s3_chain_6600

theorem v4s3_chunk_6200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (6200 + t)) = true := by decide

theorem v4s3_step_6200 : forall j : Nat, 6200 <= j -> j < 6400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 6200 200 v4s3_chunk_6200

theorem v4s3_chain_6200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 6200 200 (by omega) v4s3_step_6200 v4s3_chain_6400

theorem v4s3_chunk_6000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (6000 + t)) = true := by decide

theorem v4s3_step_6000 : forall j : Nat, 6000 <= j -> j < 6200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 6000 200 v4s3_chunk_6000

theorem v4s3_chain_6000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 6000 200 (by omega) v4s3_step_6000 v4s3_chain_6200

theorem v4s3_chunk_5800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (5800 + t)) = true := by decide

theorem v4s3_step_5800 : forall j : Nat, 5800 <= j -> j < 6000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 5800 200 v4s3_chunk_5800

theorem v4s3_chain_5800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 5800 200 (by omega) v4s3_step_5800 v4s3_chain_6000

theorem v4s3_chunk_5600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (5600 + t)) = true := by decide

theorem v4s3_step_5600 : forall j : Nat, 5600 <= j -> j < 5800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 5600 200 v4s3_chunk_5600

theorem v4s3_chain_5600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 5600 200 (by omega) v4s3_step_5600 v4s3_chain_5800

theorem v4s3_chunk_5400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (5400 + t)) = true := by decide

theorem v4s3_step_5400 : forall j : Nat, 5400 <= j -> j < 5600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 5400 200 v4s3_chunk_5400

theorem v4s3_chain_5400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 5400 200 (by omega) v4s3_step_5400 v4s3_chain_5600

theorem v4s3_chunk_5200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (5200 + t)) = true := by decide

theorem v4s3_step_5200 : forall j : Nat, 5200 <= j -> j < 5400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 5200 200 v4s3_chunk_5200

theorem v4s3_chain_5200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 5200 200 (by omega) v4s3_step_5200 v4s3_chain_5400

theorem v4s3_chunk_5000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (5000 + t)) = true := by decide

theorem v4s3_step_5000 : forall j : Nat, 5000 <= j -> j < 5200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 5000 200 v4s3_chunk_5000

theorem v4s3_chain_5000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 5000 200 (by omega) v4s3_step_5000 v4s3_chain_5200

theorem v4s3_chunk_4800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (4800 + t)) = true := by decide

theorem v4s3_step_4800 : forall j : Nat, 4800 <= j -> j < 5000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 4800 200 v4s3_chunk_4800

theorem v4s3_chain_4800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 4800 200 (by omega) v4s3_step_4800 v4s3_chain_5000

theorem v4s3_chunk_4600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (4600 + t)) = true := by decide

theorem v4s3_step_4600 : forall j : Nat, 4600 <= j -> j < 4800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 4600 200 v4s3_chunk_4600

theorem v4s3_chain_4600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 4600 200 (by omega) v4s3_step_4600 v4s3_chain_4800

theorem v4s3_chunk_4400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (4400 + t)) = true := by decide

theorem v4s3_step_4400 : forall j : Nat, 4400 <= j -> j < 4600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 4400 200 v4s3_chunk_4400

theorem v4s3_chain_4400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 4400 200 (by omega) v4s3_step_4400 v4s3_chain_4600

theorem v4s3_chunk_4200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (4200 + t)) = true := by decide

theorem v4s3_step_4200 : forall j : Nat, 4200 <= j -> j < 4400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 4200 200 v4s3_chunk_4200

theorem v4s3_chain_4200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 4200 200 (by omega) v4s3_step_4200 v4s3_chain_4400

theorem v4s3_chunk_4000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (4000 + t)) = true := by decide

theorem v4s3_step_4000 : forall j : Nat, 4000 <= j -> j < 4200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 4000 200 v4s3_chunk_4000

theorem v4s3_chain_4000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 4000 200 (by omega) v4s3_step_4000 v4s3_chain_4200

theorem v4s3_chunk_3800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (3800 + t)) = true := by decide

theorem v4s3_step_3800 : forall j : Nat, 3800 <= j -> j < 4000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 3800 200 v4s3_chunk_3800

theorem v4s3_chain_3800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 3800 200 (by omega) v4s3_step_3800 v4s3_chain_4000

theorem v4s3_chunk_3600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (3600 + t)) = true := by decide

theorem v4s3_step_3600 : forall j : Nat, 3600 <= j -> j < 3800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 3600 200 v4s3_chunk_3600

theorem v4s3_chain_3600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 3600 200 (by omega) v4s3_step_3600 v4s3_chain_3800

theorem v4s3_chunk_3400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (3400 + t)) = true := by decide

theorem v4s3_step_3400 : forall j : Nat, 3400 <= j -> j < 3600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 3400 200 v4s3_chunk_3400

theorem v4s3_chain_3400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 3400 200 (by omega) v4s3_step_3400 v4s3_chain_3600

theorem v4s3_chunk_3200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (3200 + t)) = true := by decide

theorem v4s3_step_3200 : forall j : Nat, 3200 <= j -> j < 3400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 3200 200 v4s3_chunk_3200

theorem v4s3_chain_3200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 3200 200 (by omega) v4s3_step_3200 v4s3_chain_3400

theorem v4s3_chunk_3000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (3000 + t)) = true := by decide

theorem v4s3_step_3000 : forall j : Nat, 3000 <= j -> j < 3200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 3000 200 v4s3_chunk_3000

theorem v4s3_chain_3000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 3000 200 (by omega) v4s3_step_3000 v4s3_chain_3200

theorem v4s3_chunk_2800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (2800 + t)) = true := by decide

theorem v4s3_step_2800 : forall j : Nat, 2800 <= j -> j < 3000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 2800 200 v4s3_chunk_2800

theorem v4s3_chain_2800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 2800 200 (by omega) v4s3_step_2800 v4s3_chain_3000

theorem v4s3_chunk_2600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (2600 + t)) = true := by decide

theorem v4s3_step_2600 : forall j : Nat, 2600 <= j -> j < 2800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 2600 200 v4s3_chunk_2600

theorem v4s3_chain_2600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 2600 200 (by omega) v4s3_step_2600 v4s3_chain_2800

theorem v4s3_chunk_2400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (2400 + t)) = true := by decide

theorem v4s3_step_2400 : forall j : Nat, 2400 <= j -> j < 2600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 2400 200 v4s3_chunk_2400

theorem v4s3_chain_2400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 2400 200 (by omega) v4s3_step_2400 v4s3_chain_2600

theorem v4s3_chunk_2200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (2200 + t)) = true := by decide

theorem v4s3_step_2200 : forall j : Nat, 2200 <= j -> j < 2400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 2200 200 v4s3_chunk_2200

theorem v4s3_chain_2200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 2200 200 (by omega) v4s3_step_2200 v4s3_chain_2400

theorem v4s3_chunk_2000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (2000 + t)) = true := by decide

theorem v4s3_step_2000 : forall j : Nat, 2000 <= j -> j < 2200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 2000 200 v4s3_chunk_2000

theorem v4s3_chain_2000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 2000 200 (by omega) v4s3_step_2000 v4s3_chain_2200

theorem v4s3_chunk_1800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (1800 + t)) = true := by decide

theorem v4s3_step_1800 : forall j : Nat, 1800 <= j -> j < 2000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 1800 200 v4s3_chunk_1800

theorem v4s3_chain_1800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 1800 200 (by omega) v4s3_step_1800 v4s3_chain_2000

theorem v4s3_chunk_1600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (1600 + t)) = true := by decide

theorem v4s3_step_1600 : forall j : Nat, 1600 <= j -> j < 1800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 1600 200 v4s3_chunk_1600

theorem v4s3_chain_1600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 1600 200 (by omega) v4s3_step_1600 v4s3_chain_1800

theorem v4s3_chunk_1400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (1400 + t)) = true := by decide

theorem v4s3_step_1400 : forall j : Nat, 1400 <= j -> j < 1600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 1400 200 v4s3_chunk_1400

theorem v4s3_chain_1400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 1400 200 (by omega) v4s3_step_1400 v4s3_chain_1600

theorem v4s3_chunk_1200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (1200 + t)) = true := by decide

theorem v4s3_step_1200 : forall j : Nat, 1200 <= j -> j < 1400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 1200 200 v4s3_chunk_1200

theorem v4s3_chain_1200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 1200 200 (by omega) v4s3_step_1200 v4s3_chain_1400

theorem v4s3_chunk_1000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (1000 + t)) = true := by decide

theorem v4s3_step_1000 : forall j : Nat, 1000 <= j -> j < 1200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 1000 200 v4s3_chunk_1000

theorem v4s3_chain_1000 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 1000 200 (by omega) v4s3_step_1000 v4s3_chain_1200

theorem v4s3_chunk_800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (800 + t)) = true := by decide

theorem v4s3_step_800 : forall j : Nat, 800 <= j -> j < 1000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 800 200 v4s3_chunk_800

theorem v4s3_chain_800 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 800 200 (by omega) v4s3_step_800 v4s3_chain_1000

theorem v4s3_chunk_600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (600 + t)) = true := by decide

theorem v4s3_step_600 : forall j : Nat, 600 <= j -> j < 800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 600 200 v4s3_chunk_600

theorem v4s3_chain_600 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 600 200 (by omega) v4s3_step_600 v4s3_chain_800

theorem v4s3_chunk_400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (400 + t)) = true := by decide

theorem v4s3_step_400 : forall j : Nat, 400 <= j -> j < 600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 400 200 v4s3_chunk_400

theorem v4s3_chain_400 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 400 200 (by omega) v4s3_step_400 v4s3_chain_600

theorem v4s3_chunk_200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (200 + t)) = true := by decide

theorem v4s3_step_200 : forall j : Nat, 200 <= j -> j < 400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 200 200 v4s3_chunk_200

theorem v4s3_chain_200 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 200 200 (by omega) v4s3_step_200 v4s3_chain_400

theorem v4s3_chunk_0 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) (0 + t)) = true := by decide

theorem v4s3_step_0 : forall j : Nat, 0 <= j -> j < 200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 0 200 v4s3_chunk_0

theorem v4s3_chain_0 : forall j : Nat, j < 46792 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx 46792 0 200 (by omega) v4s3_step_0 v4s3_chain_200

theorem F6s3_sound_true : F6s3_sound = true := by
  exact all_from_getD_forall (fun j => (List.range 5).all (fun k => evalRich (pairCirc (Fhead6s3 (F6s3idx.getD j (0, 0, 0, 0))) (Frest6s3 (F6s3idx.getD j (0, 0, 0, 0)))) (cert6s2.getD k []) == atB certLab6 k)) default F6s3idx v4s3_chain_0
