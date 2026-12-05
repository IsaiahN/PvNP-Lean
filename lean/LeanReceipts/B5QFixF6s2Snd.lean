import LeanReceipts.B5QDataDefsAll
import LeanReceipts.ProbeMach

/-- B5QFixF6s2Snd: the getD-interval chain family v4b (the bounded chunk
decides, the data-list getD form, the forward forall_trans chaining). -/

namespace B5Q

open B5F B5J B5L Step

set_option maxHeartbeats 100000000
set_option maxRecDepth 100000


/-- THE GETD-INTERVAL CHAIN FOR F6s2_sound_true (2716 elements, intervals of 200). -/

theorem v4s2_base : forall j : Nat, j < 0 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true :=
  fun j hj => absurd hj (Nat.not_lt_zero j)

theorem v4s2_chunk_0 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (0 + t) default)) = true := by decide

theorem v4s2_step_0 : forall j : Nat, 0 <= j -> j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 0 200 v4s2_chunk_0

theorem v4s2_chain_0 : forall j : Nat, j < 200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 0 200 (Nat.le_add_right 0 200) v4s2_base v4s2_step_0

theorem v4s2_chunk_200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (200 + t) default)) = true := by decide

theorem v4s2_step_200 : forall j : Nat, 200 <= j -> j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 200 200 v4s2_chunk_200

theorem v4s2_chain_200 : forall j : Nat, j < 400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 200 400 (Nat.le_add_right 200 200) v4s2_chain_0 v4s2_step_200

theorem v4s2_chunk_400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (400 + t) default)) = true := by decide

theorem v4s2_step_400 : forall j : Nat, 400 <= j -> j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 400 200 v4s2_chunk_400

theorem v4s2_chain_400 : forall j : Nat, j < 600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 400 600 (Nat.le_add_right 400 200) v4s2_chain_200 v4s2_step_400

theorem v4s2_chunk_600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (600 + t) default)) = true := by decide

theorem v4s2_step_600 : forall j : Nat, 600 <= j -> j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 600 200 v4s2_chunk_600

theorem v4s2_chain_600 : forall j : Nat, j < 800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 600 800 (Nat.le_add_right 600 200) v4s2_chain_400 v4s2_step_600

theorem v4s2_chunk_800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (800 + t) default)) = true := by decide

theorem v4s2_step_800 : forall j : Nat, 800 <= j -> j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 800 200 v4s2_chunk_800

theorem v4s2_chain_800 : forall j : Nat, j < 1000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 800 1000 (Nat.le_add_right 800 200) v4s2_chain_600 v4s2_step_800

theorem v4s2_chunk_1000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (1000 + t) default)) = true := by decide

theorem v4s2_step_1000 : forall j : Nat, 1000 <= j -> j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1000 200 v4s2_chunk_1000

theorem v4s2_chain_1000 : forall j : Nat, j < 1200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1000 1200 (Nat.le_add_right 1000 200) v4s2_chain_800 v4s2_step_1000

theorem v4s2_chunk_1200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (1200 + t) default)) = true := by decide

theorem v4s2_step_1200 : forall j : Nat, 1200 <= j -> j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1200 200 v4s2_chunk_1200

theorem v4s2_chain_1200 : forall j : Nat, j < 1400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1200 1400 (Nat.le_add_right 1200 200) v4s2_chain_1000 v4s2_step_1200

theorem v4s2_chunk_1400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (1400 + t) default)) = true := by decide

theorem v4s2_step_1400 : forall j : Nat, 1400 <= j -> j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1400 200 v4s2_chunk_1400

theorem v4s2_chain_1400 : forall j : Nat, j < 1600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1400 1600 (Nat.le_add_right 1400 200) v4s2_chain_1200 v4s2_step_1400

theorem v4s2_chunk_1600 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (1600 + t) default)) = true := by decide

theorem v4s2_step_1600 : forall j : Nat, 1600 <= j -> j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1600 200 v4s2_chunk_1600

theorem v4s2_chain_1600 : forall j : Nat, j < 1800 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1600 1800 (Nat.le_add_right 1600 200) v4s2_chain_1400 v4s2_step_1600

theorem v4s2_chunk_1800 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (1800 + t) default)) = true := by decide

theorem v4s2_step_1800 : forall j : Nat, 1800 <= j -> j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1800 200 v4s2_chunk_1800

theorem v4s2_chain_1800 : forall j : Nat, j < 2000 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 1800 2000 (Nat.le_add_right 1800 200) v4s2_chain_1600 v4s2_step_1800

theorem v4s2_chunk_2000 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (2000 + t) default)) = true := by decide

theorem v4s2_step_2000 : forall j : Nat, 2000 <= j -> j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2000 200 v4s2_chunk_2000

theorem v4s2_chain_2000 : forall j : Nat, j < 2200 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2000 2200 (Nat.le_add_right 2000 200) v4s2_chain_1800 v4s2_step_2000

theorem v4s2_chunk_2200 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (2200 + t) default)) = true := by decide

theorem v4s2_step_2200 : forall j : Nat, 2200 <= j -> j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2200 200 v4s2_chunk_2200

theorem v4s2_chain_2200 : forall j : Nat, j < 2400 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2200 2400 (Nat.le_add_right 2200 200) v4s2_chain_2000 v4s2_step_2200

theorem v4s2_chunk_2400 : (List.range 200).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (2400 + t) default)) = true := by decide

theorem v4s2_step_2400 : forall j : Nat, 2400 <= j -> j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2400 200 v4s2_chunk_2400

theorem v4s2_chain_2400 : forall j : Nat, j < 2600 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2400 2600 (Nat.le_add_right 2400 200) v4s2_chain_2200 v4s2_step_2400

theorem v4s2_chunk_2600 : (List.range 116).all (fun t => (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD (2600 + t) default)) = true := by decide

theorem v4s2_step_2600 : forall j : Nat, 2600 <= j -> j < 2716 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_of_range_chunk (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2600 116 v4s2_chunk_2600

theorem v4s2_chain_2600 : forall j : Nat, j < 2716 -> (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) (Fpairs6s2.getD j default) = true := by
  exact forall_trans (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 2600 2716 (Nat.le_add_right 2600 116) v4s2_chain_2400 v4s2_step_2600

theorem F6s2_sound_true : F6s2_sound = true := by
  unfold F6s2_sound
  exact all_from_getD_forall (fun pr => (List.range 5).all (fun k => evalRich (pairCirc pr.1 pr.2) (cert6s2.getD k []) == atB certLab6 k)) default Fpairs6s2 v4s2_chain_2600

end B5Q
