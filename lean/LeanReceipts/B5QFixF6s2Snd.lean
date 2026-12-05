import LeanReceipts.Block5qBase
import LeanReceipts.ProbeMach
import LeanReceipts.B5QDataDefsAll


namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000


/-- THE GETD-INTERVAL CHAIN FOR F6s2_sound_true (2716 elements, intervals of 200). -/

theorem v4s2_base : (List.range 0).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) t) = true := rfl

theorem v4s2_chunk_2600 : (List.range 116).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (2600 + t)) = true := by decide

theorem v4s2_step_2600 : forall j : Nat, 2600 <= j -> j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2600 116 v4s2_chunk_2600

theorem v4s2_chain_2600 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 2600 116 (by omega) v4s2_step_2600 v4s2_base

theorem v4s2_chunk_2400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (2400 + t)) = true := by decide

theorem v4s2_step_2400 : forall j : Nat, 2400 <= j -> j < 2600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2400 200 v4s2_chunk_2400

theorem v4s2_chain_2400 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 2400 200 (by omega) v4s2_step_2400 v4s2_chain_2600

theorem v4s2_chunk_2200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (2200 + t)) = true := by decide

theorem v4s2_step_2200 : forall j : Nat, 2200 <= j -> j < 2400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2200 200 v4s2_chunk_2200

theorem v4s2_chain_2200 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 2200 200 (by omega) v4s2_step_2200 v4s2_chain_2400

theorem v4s2_chunk_2000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (2000 + t)) = true := by decide

theorem v4s2_step_2000 : forall j : Nat, 2000 <= j -> j < 2200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2000 200 v4s2_chunk_2000

theorem v4s2_chain_2000 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 2000 200 (by omega) v4s2_step_2000 v4s2_chain_2200

theorem v4s2_chunk_1800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (1800 + t)) = true := by decide

theorem v4s2_step_1800 : forall j : Nat, 1800 <= j -> j < 2000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 1800 200 v4s2_chunk_1800

theorem v4s2_chain_1800 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 1800 200 (by omega) v4s2_step_1800 v4s2_chain_2000

theorem v4s2_chunk_1600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (1600 + t)) = true := by decide

theorem v4s2_step_1600 : forall j : Nat, 1600 <= j -> j < 1800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 1600 200 v4s2_chunk_1600

theorem v4s2_chain_1600 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 1600 200 (by omega) v4s2_step_1600 v4s2_chain_1800

theorem v4s2_chunk_1400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (1400 + t)) = true := by decide

theorem v4s2_step_1400 : forall j : Nat, 1400 <= j -> j < 1600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 1400 200 v4s2_chunk_1400

theorem v4s2_chain_1400 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 1400 200 (by omega) v4s2_step_1400 v4s2_chain_1600

theorem v4s2_chunk_1200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (1200 + t)) = true := by decide

theorem v4s2_step_1200 : forall j : Nat, 1200 <= j -> j < 1400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 1200 200 v4s2_chunk_1200

theorem v4s2_chain_1200 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 1200 200 (by omega) v4s2_step_1200 v4s2_chain_1400

theorem v4s2_chunk_1000 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (1000 + t)) = true := by decide

theorem v4s2_step_1000 : forall j : Nat, 1000 <= j -> j < 1200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 1000 200 v4s2_chunk_1000

theorem v4s2_chain_1000 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 1000 200 (by omega) v4s2_step_1000 v4s2_chain_1200

theorem v4s2_chunk_800 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (800 + t)) = true := by decide

theorem v4s2_step_800 : forall j : Nat, 800 <= j -> j < 1000 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 800 200 v4s2_chunk_800

theorem v4s2_chain_800 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 800 200 (by omega) v4s2_step_800 v4s2_chain_1000

theorem v4s2_chunk_600 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (600 + t)) = true := by decide

theorem v4s2_step_600 : forall j : Nat, 600 <= j -> j < 800 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 600 200 v4s2_chunk_600

theorem v4s2_chain_600 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 600 200 (by omega) v4s2_step_600 v4s2_chain_800

theorem v4s2_chunk_400 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (400 + t)) = true := by decide

theorem v4s2_step_400 : forall j : Nat, 400 <= j -> j < 600 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 400 200 v4s2_chunk_400

theorem v4s2_chain_400 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 400 200 (by omega) v4s2_step_400 v4s2_chain_600

theorem v4s2_chunk_200 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (200 + t)) = true := by decide

theorem v4s2_step_200 : forall j : Nat, 200 <= j -> j < 400 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 200 200 v4s2_chunk_200

theorem v4s2_chain_200 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 200 200 (by omega) v4s2_step_200 v4s2_chain_400

theorem v4s2_chunk_0 : (List.range 200).all (fun t => (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) (0 + t)) = true := by decide

theorem v4s2_step_0 : forall j : Nat, 0 <= j -> j < 200 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact forall_of_range_chunk (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 0 200 v4s2_chunk_0

theorem v4s2_chain_0 : forall j : Nat, j < 2716 -> (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) j = true := by
  exact getD_forall_split (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx 2716 0 200 (by omega) v4s2_step_0 v4s2_chain_200

theorem F6s2_sound_true : F6s2_sound = true := by
  exact all_from_getD_forall (fun j => (List.range 5).all (fun k => evalRich (pairCirc (atG censusClass6 (F6s2idx.getD j (0, 0)).1) (restOf6s2 (atP restIdx6s2 (F6s2idx.getD j (0, 0)).2))) (cert6s2.getD k []) == atB certLab6 k)) default F6s2idx v4s2_chain_0
